"""Run research checks with the current Python interpreter, without network use."""
import argparse
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1] / "research"

# Heavy enumeration, the polynomial certificates and the SymPy jobs are opt-in.
CHECKS = {
    "c24": ["quantitative/spot_checks.py", "cubic/check.py"],
    "c5": ["comparison/check.py", "direct/check.py", "explicit/check_bounds.py",
           "explicit/check_examples.py"],
    "c6": ["adjacent/identities.py", "extension/check_dense.py",
           "extension/check_examples.py", "pooling/check.py", "pooling/check_identities.py",
           "pooling/assignment.py", "pooling/filling.py", "flow/verify.py",
           "extension/check_integral.py"],
    "partial-matchings": ["numerical.py", "sparse-tests.py", "check_swap.py"],
    "rounding": ["small.py", "cycles.py"],
    "scope": ["checks.py"],
}
SLOW = {"cubic/check.py", "flow/verify.py", "direct/check.py", "extension/check_integral.py",
        "small.py", "cycles.py", "check_swap.py"}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--project", choices=CHECKS, help="Limit checks to one project.")
    parser.add_argument("--all", action="store_true",
                        help="Include enumerations, symbolic checks and all 24 integral certificates.")
    args = parser.parse_args()
    if not __debug__:
        parser.error("Assertions need to be enabled. Remove -O and PYTHONOPTIMIZE.")
    count = 0
    for key, scripts in CHECKS.items():
        if args.project is not None and args.project != key:
            continue
        for script in scripts:
            if not args.all and script in SLOW:
                continue
            file = ROOT / key / script
            cmd = [sys.executable, "-B", file.name]
            if file.name == "check_integral.py":
                cmd.append("extended")
            print(f"\n--- {key}/{script} ---", flush=True)
            subprocess.run(cmd, cwd=file.parent, check=True)
            count += 1
    print(f"\nCompleted {count} scripts. Finite computations only.")


if __name__ == "__main__":
    main()
