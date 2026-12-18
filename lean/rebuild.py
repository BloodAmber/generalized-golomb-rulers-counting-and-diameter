"""Rebuild each local module against a pinned, already populated Mathlib checkout."""
import argparse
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
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("mathlib", type=Path)
    cli.add_argument("modules", nargs="*", help="optional subset, including local dependencies")
    args = cli.parse_args()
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
    inputs = {p.stem: p for p in ROOT.glob("*.lean")}
    checked = set()
    with tempfile.TemporaryDirectory(prefix=".audit-", dir=ROOT) as out:
        env["LEAN_PATH"] = os.pathsep.join([out, *paths])

        def check(name):
            if name in checked:
                return
            source = inputs[name].read_text(encoding="utf-8")
            for dep in re.findall(r"^import\s+([A-Za-z0-9_]+)\s*$", source, re.M):
                if dep in inputs:
                    check(dep)
            print("Checking", name, flush=True)
            proc = subprocess.run([lean, "-o", str(Path(out) / (name + ".olean")), name + ".lean"],
                                  cwd=ROOT, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                                  encoding="utf-8", errors="replace")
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
            checked.add(name)

        for name in args.modules or sorted(inputs):
            check(name)
    print("Recompiled", len(checked), "modules. See README for the scope of the checked statements.")


if __name__ == "__main__":
    main()
