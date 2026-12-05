"""Rebuild every catalog collection and run the ledger and index checks."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from verify import EXAMPLES, summarize, verify_system


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    parser.add_argument("--timeout", type=int, default=1800, help="seconds per prover build")
    args = parser.parse_args()
    args.output.mkdir(parents=True, exist_ok=True)
    directory = Path(tempfile.mkdtemp(prefix="run-", dir=args.output.resolve()))
    directory.chmod(0o755)  # Reports from a root-run container must be readable on the host.
    print(f"New verification ledger in {directory}", flush=True)
    os.chdir(directory)
    total = 0
    for suite, item in EXAMPLES.items():
        reports = {}
        for system in ("lean4", "coq", "isabelle", "hol_light"):
            if system not in item["systems"]:
                raise ValueError(f"{suite} has no {system} proof source")
            print(f"Building {suite} with {system}", flush=True)
            report = verify_system(system, example=suite, output=suite, timeout=args.timeout)
            if report["status"] != "verified":
                print(report.get("reason", report["status"]), file=sys.stderr, flush=True)
                return 1
            reports[system] = report
            total += 1
        summary = summarize(reports)
        summary["example"] = suite
        (Path(suite) / "summary.json").write_text(json.dumps(summary, indent=2) + "\n")

    subprocess.run([sys.executable, "library/theorem_index.py", "--check"], cwd=ROOT, check=True)
    subprocess.run([sys.executable, "-m", "unittest", "discover", "-s", "tests"], cwd=ROOT,
                   env={**os.environ, "FIBONACCI_FRESH_LEDGER": str(directory)}, check=True)
    # The final inventory is written only after the builds and both ledger checks pass.
    files = [p for suite in EXAMPLES for p in Path(suite).iterdir()]
    inventory = {
        "verified_builds": total,
        "theorem_index_checked": True,
        "regression_tests_passed": True,
        "inputs_sha256": {
            name: hashlib.sha256((ROOT / name).read_bytes()).hexdigest()
            for name in ("verify.py", "library/catalog.json", "Lean/lake-manifest.json")
        },
        "files_sha256": {
            str(path): hashlib.sha256(path.read_bytes()).hexdigest() for path in sorted(files)
        },
    }
    (directory / "inventory.json").write_text(json.dumps(inventory, indent=2) + "\n")
    print(f"Passed all {total} prover builds, source index and regression tests.", flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
