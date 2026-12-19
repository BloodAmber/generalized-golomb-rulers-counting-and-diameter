"""Rebuild each local module against a pinned, already populated Mathlib checkout."""
import argparse
from collections import deque
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
import graphlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
REV = "c44e0c8ee63ca166450922a373c7409c5d26b00b"
TRUSTED = {"propext", "Classical.choice", "Quot.sound"}


def git(path, *args):
    return subprocess.check_output(["git", "-C", str(path), *args], text=True).strip()


def main():
    # Redirected Windows output can default to GBK. Lean prints types such as ℕ.
    if hasattr(sys.stdout, "reconfigure"):
        sys.stdout.reconfigure(encoding="utf-8")
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("mathlib", type=Path)
    cli.add_argument("modules", nargs="*", help="optional subset, including local dependencies")
    cli.add_argument("-j", "--jobs", type=int, default=1, help="parallel Lean processes")
    args = cli.parse_args()
    if args.jobs < 1:
        cli.error("--jobs must be positive")
    lib = args.mathlib.resolve()
    if git(lib, "rev-parse", "HEAD") != REV or git(lib, "status", "--porcelain", "-uno"):
        sys.exit("Expected unmodified mathlib4 v4.19.0 at " + REV)
    for dep in json.loads((lib / "lake-manifest.json").read_text(encoding="utf-8"))["packages"]:
        d = lib / ".lake" / "packages" / dep["name"]
        if git(d, "rev-parse", "HEAD") != dep["rev"] or git(d, "status", "--porcelain", "-uno"):
            sys.exit("Dependency revision mismatch or tracked edits in " + dep["name"])
    # Get the paths once, then exclude all previously built project modules.
    env = os.environ.copy()
    env.pop("LEAN_PATH", None)
    paths = subprocess.check_output(
        ["lake", "env", sys.executable, "-c",
         "import os,json; print(json.dumps([os.environ['LEAN_PATH'],os.environ['LEAN_SYSROOT']]))"],
        cwd=lib, text=True, env=env)
    lean_path, sysroot = json.loads(paths)
    lean = Path(sysroot) / "bin" / ("lean.exe" if os.name == "nt" else "lean")
    version = subprocess.check_output([lean, "--version"], text=True).strip()
    print(version, flush=True)
    if "4.19.0," not in version:
        sys.exit("Lean 4.19.0 required")
    paths = [str((lib / p).resolve()) for p in lean_path.split(os.pathsep) if p]
    inputs = {".".join(p.relative_to(ROOT).with_suffix("").parts): p
              for p in ROOT.rglob("*.lean") if not p.relative_to(ROOT).parts[0].startswith(".")}
    # A unique basename is still accepted for commands in earlier papers.
    def resolve(name):
        if name in inputs:
            return name
        hits = [k for k, p in inputs.items() if p.stem == name]
        if len(hits) != 1:
            cli.error(f"Unknown or ambiguous module {name!r}. Use a full dotted module name.")
        return hits[0]

    graph = {}

    def include(name):
        if name in graph:
            return
        source = inputs[name].read_text(encoding="utf-8")
        deps = re.findall(r"^import[ \t]+([\w.]+)[ \t]*$", source, re.M)
        graph[name] = [dep for dep in deps if dep in inputs]
        for dep in graph[name]:
            include(dep)

    for name in args.modules or sorted(inputs):
        include(resolve(name))

    order = graphlib.TopologicalSorter(graph)
    order.prepare()
    with tempfile.TemporaryDirectory(prefix=".audit-", dir=ROOT) as out:
        env["LEAN_PATH"] = os.pathsep.join([out, *paths])

        def compile_module(name):
            src = inputs[name].relative_to(ROOT)
            dest = Path(out) / src.with_suffix(".olean")
            dest.parent.mkdir(parents=True, exist_ok=True)
            return subprocess.run([lean, "-o", str(dest), str(src)], cwd=ROOT, env=env,
                                  stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                                  encoding="utf-8", errors="replace")

        # Only schedule a module after every local dependency has passed its audit.
        ready = deque()
        running = {}
        checked = 0
        with ThreadPoolExecutor(max_workers=args.jobs) as pool:
            while order.is_active():
                ready.extend(sorted(order.get_ready()))
                while ready and len(running) < args.jobs:
                    name = ready.popleft()
                    running[pool.submit(compile_module, name)] = name
                done, _ = wait(running, return_when=FIRST_COMPLETED)
                for future in done:
                    name = running.pop(future)
                    proc = future.result()
                    print("Checking", name, flush=True)
                    print(proc.stdout, end="", flush=True)
                    if proc.returncode or "sorryAx" in proc.stdout or "declaration uses 'sorry'" in proc.stdout:
                        sys.exit("Failed " + name)
                    audits = re.findall(r"depends on axioms:\s*\[([^\]]*)\]", proc.stdout)
                    if not audits and "does not depend on any axioms" not in proc.stdout:
                        sys.exit("No exported theorem audit in " + name)
                    for audit in audits:
                        extra = {item.strip() for item in audit.split(",") if item.strip()} - TRUSTED
                        if extra:
                            sys.exit("Unexpected axioms in " + name + ": " + str(extra))
                    checked += 1
                    order.done(name)
    print("Recompiled", checked, "modules. See README for the scope of the checked statements.")


if __name__ == "__main__":
    main()
