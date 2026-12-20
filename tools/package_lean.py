"""Build or verify the standalone C24 Lean source archive, using Python 3.11+."""
import argparse
from pathlib import Path
import tomllib
from zipfile import ZIP_DEFLATED, ZipFile, ZipInfo

ROOT = Path(__file__).resolve().parents[1]
ARCHIVE = ROOT / "research/c24/minc24-lean.zip"
PREFIX = "minc24-lean/"
CONFIG = ("lean-toolchain", "lakefile.toml", "lake-manifest.json", ".gitignore")


def files():
    project = tomllib.loads((ROOT / "lakefile.toml").read_text(encoding="utf-8"))
    lib, = project["lean_lib"]
    src = ROOT / lib["srcDir"]
    sources = sorted(src.glob("*.lean"))
    if sorted(lib["roots"]) != [p.stem for p in sources] or not sources:
        raise ValueError("The Lake roots and Lean source files disagree")
    # Only package the build inputs. Exclude .lake, caches and local checkout data.
    for name in CONFIG:
        yield name, (ROOT / name).read_bytes()
    for path in sources:
        yield path.relative_to(ROOT).as_posix(), path.read_bytes()
    yield "README.md", (ROOT / "tools/lean-archive.md").read_bytes()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="Verify contents without writing")
    args = parser.parse_args()
    expected = {PREFIX + path: data for path, data in files()}
    if not args.check:
        with ZipFile(ARCHIVE, "w") as out:
            for name, contents in expected.items():
                entry = ZipInfo(name, (1980, 1, 1, 0, 0, 0))
                entry.create_system = 3
                entry.external_attr = 0o100644 << 16
                out.writestr(entry, contents, compress_type=ZIP_DEFLATED, compresslevel=9)
    with ZipFile(ARCHIVE) as archive:
        if sorted(archive.namelist()) != sorted(expected):
            raise ValueError("The archive file list is out of date")
        for name, contents in expected.items():
            if archive.read(name) != contents:
                raise ValueError(f"Outdated archive entry: {name}")
    count = sum(name.endswith(".lean") for name in expected)
    print(f"Verified {ARCHIVE.name} with {count} Lean sources and {len(expected)-count} supporting files.")


if __name__ == "__main__":
    main()
