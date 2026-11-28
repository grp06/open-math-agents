#!/usr/bin/env python3
"""Describe an exported merger-state checkpoint. All inputs are local files.

Example: python3 -I diagnostics/report_merger_queue.py checkpoint/
Optionally join a saved JSON array of open PRs with number, headRefOid and
createdAt fields. This comparison reports missing records, not eligibility
for a merge: in-flight workers and checker artifacts are outside the checkpoint.
"""
import argparse
from collections import Counter, defaultdict
from datetime import datetime, timezone
import json
from pathlib import Path
import re


SHA = re.compile(r"[0-9a-f]{40}")
TITLE = re.compile(r"(?:check-proof|batch) #([0-9]+)")
DONE_HEAD = re.compile(r"pr\.([0-9]+)\.([0-9a-f]{40})")


def timestamp(value):
    parsed = datetime.fromisoformat(value.replace("Z", "+00:00"))
    if parsed.tzinfo is None:
        raise ValueError(f"timestamp needs a UTC offset: {value!r}")
    return parsed


def describe(snapshot, census):
    saved = datetime.fromtimestamp(int((snapshot / "saved").read_text()), timezone.utc)
    conclusions = Counter()
    queued = defaultdict(set)
    oldest = None
    unidentified = 0
    with (snapshot / "queue.tsv").open() as queue:
        for line_no, line in enumerate(queue, 1):
            if not line.strip():
                continue
            fields = line.rstrip("\r\n").split("\t")
            if len(fields) < 6 or not SHA.fullmatch(fields[1]):
                raise ValueError(f"invalid queue.tsv row {line_no}")
            checked_at = timestamp(fields[4])
            oldest = checked_at if oldest is None else min(checked_at, oldest)
            conclusion = fields[5]
            conclusions[conclusion] += 1
            match = TITLE.fullmatch(fields[6]) if len(fields) >= 7 else None
            if match:
                queued[(int(match[1]), fields[1])].add(conclusion)
            else:
                unidentified += 1

    result = {
        "checkpoint_utc": saved.isoformat(),
        "queue_rows": sum(conclusions.values()),
        "rows_by_check_conclusion": dict(conclusions),
        "rows_without_recognized_pr_title": unidentified,
        "distinct_queued_pr_heads": len(queued),
        "heads_with_conflicting_conclusions": sum(len(values) > 1 for values in queued.values()),
        "oldest_queued_result_utc": oldest.astimezone(timezone.utc).isoformat() if oldest else None,
    }
    if census is None:
        return result

    recorded = set()
    with (snapshot / "done.list").open() as markers:
        for line in markers:
            match = DONE_HEAD.fullmatch(line.strip())
            if match:
                recorded.add((int(match[1]), match[2]))
    observed = {}
    for row in json.loads(census.read_text()):
        number, head = row["number"], row["headRefOid"]
        if type(number) is not int or number <= 0 or not SHA.fullmatch(head):
            raise ValueError(f"invalid PR number or head in census: {number!r}")
        observation = (head, timestamp(row["createdAt"]))
        if number in observed and observed[number] != observation:
            raise ValueError(f"census has conflicting observations for PR {number}")
        observed[number] = observation

    counts = Counter()
    missing = []
    for number, (head, created) in sorted(observed.items()):
        key = (number, head)
        if created > saved:
            counts["opened_after_checkpoint"] += 1
        elif key in queued and key in recorded:
            counts["queued_and_marked_done"] += 1
        elif key in queued:
            counts["queued"] += 1
        elif key in recorded:
            counts["marked_done"] += 1
        else:
            counts["no_matching_record"] += 1
            missing.append({"number": number, "head": head})
    result["census_comparison"] = {
        "distinct_prs_in_input": len(observed),
        "counts": dict(counts),
        "heads_without_queue_or_done_record": missing,
    }
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("snapshot", type=Path, help="directory exported from one merger-state commit")
    parser.add_argument("--open-prs", type=Path, help="local JSON census to compare with the checkpoint")
    args = parser.parse_args()
    try:
        result = describe(args.snapshot, args.open_prs)
    except (OSError, ValueError, TypeError, KeyError, OverflowError) as error:
        parser.exit(1, f"Queue report failed: {error}\n")
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
