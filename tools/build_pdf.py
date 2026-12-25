"""Build the English collection and Chinese reading guide with Pandoc and Typst."""
from pathlib import Path
from urllib.parse import quote
from datetime import datetime, timezone
import argparse
import hashlib
import re
import subprocess
import typst

EDITION = datetime(2026, 12, 26, tzinfo=timezone.utc)
ROOT = Path(__file__).resolve().parents[1]
REPO = "https://github.com/BloodAmber/generalized-golomb-rulers-counting-and-diameter"
PARTS = {
    "counting": "interval-rulers optimal exact-transfer relative-transfer single-circuit",
    "statistics": "empirical pair-occupancy window-transition",
    "diameter": ("superlinear sharpness sublinear grid-program grid-constant grid-stability "
                 "grid-zero grid-mixture grid-first-order grid-linear-error grid-second-order"),
}
EN = [ROOT / "paper" / folder / (name + ".md")
      for folder, names in PARTS.items() for name in names.split()]
ZH = [ROOT / "README.zh-CN.md", ROOT / "paper/counting/exact-transfer.zh-CN.md"]


def chapter(path):
    src = path.read_text(encoding="utf-8")
    # Typst exports need absolute hyperlinks, including same-page Markdown fragments.
    def link(match):
        url = match[1]
        if ":" in url:
            return match[0]
        name, sep, anchor = url.partition("#")
        target = (path.parent / name).resolve() if name else path
        if not target.exists() and target not in (ROOT / "pdf/rulers.pdf", ROOT / "pdf/guide-zh.pdf"):
            raise ValueError(f"Broken target in {path}: {url}")
        dest = target.relative_to(ROOT).as_posix()
        kind = "tree" if target.is_dir() else "blob"
        return f"]({REPO}/{kind}/main/{dest}{sep}{quote(anchor)})"

    src = re.sub(r"\]\(([^ )]+)\)", link, src)
    proc = subprocess.run(["pandoc", "-f", "markdown-raw_tex-auto_identifiers-smart",
                           "-t", "typst", "--wrap=none", "--fail-if-warnings"],
                          input=src.encode(), stdout=subprocess.PIPE, check=True)
    body = proc.stdout.decode().replace("\r", "")
    # Keep superscripts separate from comparison operators in Pandoc 3.9 output.
    body = re.sub(r"(\^[a-zA-Z])((?:lt|gt)\.eq)", r"\1 \2", body)
    body = re.sub(r"\bsect\b", "∩", body)
    # Pandoc wraps each boxed expression in an extra math environment.
    expected = src.count("$") - src.count("$$") + 2 * src.count(r"\boxed{")
    if body.count("$") != expected:
        raise ValueError(f"Math delimiter count changed in {path}")
    return body


def build(paths, zh, check):
    name = "guide-zh" if zh else "rulers"
    digest = hashlib.sha256()
    chapters = []
    for i, path in enumerate(paths, 1):
        digest.update(path.relative_to(ROOT).as_posix().encode() + b"\0")
        digest.update(path.read_text(encoding="utf-8").encode() + b"\0")
        group = "中文导读" if zh else path.parent.name.upper()
        chapters.append(f'#pagebreak(weak: true)\n#chapter("{i:02}", "{group}")\n' + chapter(path))
    content = (f'#let zh = {str(zh).lower()}\n#let revision = "{digest.hexdigest()[:12]}"\n'
               + Path(__file__).with_name("layout.typ").read_text(encoding="utf-8")
               + "\n" + "\n".join(chapters))
    data = typst.compile(content.encode(), root=str(ROOT), timestamp=int(EDITION.timestamp()))
    out = ROOT / "pdf" / (name + ".pdf")
    if check:
        if not out.is_file() or out.read_bytes() != data:
            raise SystemExit(f"{out.name} differs from this build. Check the inputs, fonts and tool versions.")
    else:
        out.parent.mkdir(exist_ok=True)
        out.write_bytes(data)
    print(out.name, len(paths), "chapters", digest.hexdigest()[:12])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="compare both PDFs without writing")
    args = parser.parse_args()
    if len(EN) != len(set(EN)) or set(EN + ZH[1:]) != set((ROOT / "paper").rglob("*.md")):
        raise ValueError("Update PARTS and ZH to match the current papers")
    build(EN, False, args.check)
    build(ZH, True, args.check)
