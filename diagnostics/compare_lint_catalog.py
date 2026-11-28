#!/usr/bin/env python3
"""Compare the current linter with a compact catalogue on a fixed local checkout.

Pass repository-relative Lean submission paths. Both passes use tools/lint.py
and the same statements, reductions and policy. The compact catalogue lives
in a temporary directory for this replay only. Exit 1 on a decision mismatch.
"""
import argparse
from collections import Counter
import gzip
import json
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory
from time import perf_counter


ROOT = Path(__file__).resolve().parent.parent


def compact_catalog(data, destination):
    # lint.py uses the ID column alone from extra2 and extra3. Preserve primary
    # catalogue records, extra.json metadata and their original precedence.
    shutil.copyfile(data / "catalog.json", destination / "catalog.json")
    if (data / "extra.json").exists():
        shutil.copyfile(data / "extra.json", destination / "extra.json")
    ids = set()
    if (data / "extra2.json").exists():
        with (data / "extra2.json").open() as source:
            ids.update(row[0] for row in json.load(source)["rows"])
    if (data / "extra3.json.gz").exists():
        with gzip.open(data / "extra3.json.gz", "rt", encoding="utf-8") as source:
            ids.update(f"mo-{row[0]}" for row in json.load(source)["rows"])
    with (destination / "extra2.json").open("w") as target:
        json.dump({"rows": [[pid] for pid in sorted(ids)]}, target, separators=(",", ":"))


def lint(path, catalogue):
    start = perf_counter()
    run = subprocess.run(
        [sys.executable, "-I", str(ROOT / "tools/lint.py"), path, str(catalogue)],
        cwd=ROOT, capture_output=True, text=True,
    )
    elapsed = perf_counter() - start
    try:
        decision = json.loads(run.stdout)
        if type(decision["ok"]) is not bool or run.returncode != int(not decision["ok"]):
            raise ValueError("unexpected decision or exit code")
    except (ValueError, TypeError, KeyError) as error:
        raise ValueError(f"{path}: invalid linter result for {catalogue}: {run.stderr or error}") from error
    return (run.returncode, decision), elapsed


def compare(paths):
    source = ROOT / "data"
    elapsed = Counter()
    matched = Counter()
    mismatches = []
    with TemporaryDirectory(prefix="lint-catalog-") as directory:
        candidate = Path(directory)
        start = perf_counter()
        compact_catalog(source, candidate)
        build_seconds = perf_counter() - start
        catalogues = [("reference", source), ("compact", candidate)]
        for index, path in enumerate(paths):
            decisions = {}
            for name, data in (catalogues if index % 2 == 0 else reversed(catalogues)):
                decisions[name], seconds = lint(path, data / "catalog.json")
                elapsed[name] += seconds
            if decisions["reference"] == decisions["compact"]:
                matched["accepted_by_lint" if decisions["reference"][1]["ok"] else "rejected_by_lint"] += 1
            else:
                mismatches.append({"path": path, **decisions})
    return {
        "cases": len(paths), "matched": dict(matched), "mismatches": mismatches,
        "compact_build_seconds": round(build_seconds, 3),
        "lint_seconds": {name: round(seconds, 3) for name, seconds in elapsed.items()},
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("paths", nargs="+", help="submission paths relative to the repository root")
    args = parser.parse_args()
    try:
        result = compare(args.paths)
    except (ValueError, OSError) as error:
        parser.exit(1, f"Lint comparison failed: {error}\n")
    print(json.dumps(result, indent=2))
    return int(bool(result["mismatches"]))


if __name__ == "__main__":
    sys.exit(main())
