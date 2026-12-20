"""Build the research PDFs in build/ without modifying the archived manuscripts."""
import argparse
import os
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory
import fitz

ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT / "build"
PROJECTS = {
    "c5": ["research/c5/comparison", "research/c5/direct", "research/c5/explicit"],
    "c6": ["research/c6/adjacent", "research/c6/extension", "research/c6/pooling", "research/c6/flow"],
    "partial-matchings": ["research/partial-matchings", "research/partial-matchings/zero-selection"],
    "rounding": ["research/rounding"],
    "scope": ["research/scope"],
    "literature": ["literature"],
}


def decorate(source, target):
    """Apply the running rules to manuscripts whose headers are already typeset."""
    doc = fitz.open(source)
    ink, faint = (0, .49, .45), (.72, .81, .84)
    pitch = 10 if len(doc) >= 12 else 18
    for i, page in enumerate(doc):
        w, h = page.rect.width, page.rect.height
        for y in (50, h - 48):
            page.draw_line((65, y), (w-65, y), color=faint, width=.55)
        page.draw_line((65, 50), (116, 50), color=ink, width=1.3)
        for j in range(len(doc)):
            a = w - 80 - pitch * (len(doc)-j)
            page.draw_line((a, h-35), (a+pitch-3, h-35),
                           color=ink if i == j else faint, width=1)
    doc.save(target, garbage=4, deflate=True)
    doc.close()


def run(folder):
    src = ROOT / folder
    dest = OUT / folder
    dest.mkdir(parents=True, exist_ok=True)
    with TemporaryDirectory(dir=OUT) as tmp:
        d = Path(tmp)
        for pattern in ("*.tex", "titles.json", "publish.py"):
            for entry in src.glob(pattern):
                shutil.copyfile(entry, d / entry.name)
        for tex in sorted(d.glob("*.tex")):
            print("Compiling", folder, tex.name, flush=True)
            for _ in range(2):
                proc = subprocess.run(["xelatex", "-no-shell-escape", "-halt-on-error",
                                       "-interaction=nonstopmode", tex.name],
                                      cwd=d, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                                      env=dict(os.environ, XDG_CACHE_HOME=str(OUT / "cache")))
                if proc.returncode:
                    print(proc.stdout.decode(errors="replace")[-2200:])
                    proc.check_returncode()
            log = tex.with_suffix(".log").read_text(errors="replace")
            for line in log.splitlines():
                if "Missing character:" in line or "Overfull" in line:
                    print(line)
        if (d / "publish.py").exists():
            subprocess.run([sys.executable, "-B", "publish.py"], cwd=d, check=True)
        elif folder != "literature":
            (target,) = src.glob("*.pdf")
            (source,) = d.glob("*.pdf")
            decorate(source, d / target.name)
        for expected in src.glob("*.pdf"):
            result = d / expected.name
            with fitz.open(expected) as old, fitz.open(result) as new:
                if len(new) != len(old) or any(not page.get_text().strip() for page in new):
                    raise ValueError(f"Review the layout of {result.name}")
            shutil.copyfile(result, dest / result.name)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--project", choices=PROJECTS)
    args = parser.parse_args()
    for name, folders in PROJECTS.items():
        if not args.project or name == args.project:
            for item in folders:
                run(item)
