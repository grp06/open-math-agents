"""Compare the fork's two completed replay artifacts against the frozen production hour."""

import argparse
import csv
import gzip
import hashlib
import json
from collections import Counter, defaultdict
from pathlib import Path

from run import TERMINAL

SURGE = 8
FIDELITY_TOLERANCE = 0.10
PRIOR = {"previously_recorded", "previously_disposed"}
DISMISSED = {"stale", "other_base", "closed"} | PRIOR


def key(row):
    return row["pr"], row["head"]


def pct(values, fraction):
    if not values:
        return None
    ordered = sorted(values)
    index = (len(ordered) - 1) * fraction
    lo = int(index)
    hi = min(lo + 1, len(ordered) - 1)
    return round(ordered[lo] + (ordered[hi] - ordered[lo]) * (index - lo), 3)


def read_run(directory, variant, fixture, digest, events):
    summary = json.loads((directory / "summary.json").read_text())
    records = [
        json.loads(line)
        for line in (directory / "decisions.jsonl").read_text().splitlines()
    ]
    rows = {key(row): row for row in records}
    if (
        summary["variant"] != variant
        or summary["fixture_sha256"] != digest
        or summary["slots"] != fixture["slots"]
        or len(records) != len(rows)
        or summary["inputs"] != len(records)
        or set(rows) != set(events)
    ):
        raise ValueError(
            f"{variant} is incomplete or belongs to a different experiment"
        )
    if Counter(r["outcome"] for r in records) != summary["outcome_counts"]:
        raise ValueError(f"{variant} artifact summary differs from its decision log")
    for k, r in rows.items():
        if not 0 <= r["ready"] <= r["dispatched"] + 0.001 <= r["finished"] + 0.002:
            raise ValueError(f"invalid replay times for {k}")
        if r["outcome"] == "merged" and (r["blob"], r["path"]) != (
            events[k]["blob"],
            events[k]["path"],
        ):
            raise ValueError(f"incorrect merged blob for {k}")
    return summary, rows


def series(rows, events, seconds):
    out = []
    for minute in range(1, seconds // 60 + 1):
        now = 60 * minute
        arrived = [
            r
            for k, r in rows.items()
            if r["ready"] <= now and events[k].get("override") not in PRIOR
        ]
        waiting = [r for r in arrived if r["dispatched"] > now]
        outstanding = [
            r
            for r in arrived
            if r["finished"] > now or r["outcome"] not in TERMINAL | DISMISSED
        ]
        decided = [
            r for r in arrived if r["finished"] <= now and r["outcome"] in TERMINAL
        ]
        out.append(
            {
                "minute": minute,
                "arrivals": sum(now - 60 < r["ready"] <= now for r in arrived),
                "decisions": sum(now - 60 < r["finished"] for r in decided),
                "total_decisions": len(decided),
                "merges": sum(r["outcome"] == "merged" for r in decided),
                "waiting": len(waiting),
                "outstanding": len(outstanding),
                "oldest_wait_seconds": max([0] + [now - r["checked"] for r in waiting]),
                "oldest_outstanding_seconds": max(
                    [0] + [now - r["checked"] for r in outstanding]
                ),
            }
        )
    return out


def timings(rows, horizon):
    completed = [r for r in rows.values() if r["finished"] <= horizon]
    stats = {}
    for field in (
        "lint_seconds",
        "writer_seconds",
        "main_lock_wait",
        "path_lock_wait",
        "main_lock_held",
    ):
        values = [r[field] for r in completed if field in r]
        stats[field] = {
            "n": len(values),
            "total": round(sum(values), 2),
            "median": pct(values, 0.5),
            "p90": pct(values, 0.9),
        }
    groups = [r["writer_group"] for r in completed if "writer_group" in r]
    stats["pushes"] = {
        "observed": len(groups),
        "median_size": pct([r[0] for r in groups], 0.5),
        **{
            field: pct([r[i] for r in groups], 0.5)
            for i, field in enumerate(
                ("size", "fetch_seconds", "build_seconds", "push_seconds")
            )
        },
    }
    return stats


def path_order(events, rows):
    accepted = defaultdict(list)
    for k, r in sorted(rows.items(), key=lambda pair: pair[1].get("merge_order", -1)):
        if r["outcome"] == "merged":
            accepted[events[k]["path"]].append([r["pr"], r["head"], r["blob"]])
    return accepted


def historic_outcome(event):
    if event.get("override") in PRIOR:
        return None
    tags = {t for _, t in event.get("logged_terminals", [])}
    if "merged by git" in tags or "historical_merge" in event:
        return "merged"
    if "already on main" in tags or "REJECTED" in tags:
        return "rejected"
    return None


def as_disposition(outcome):
    if outcome == "merged":
        return outcome
    return "rejected" if outcome in TERMINAL else outcome


def compare(fixture_path, reference, compact):
    raw = fixture_path.read_bytes()
    fixture = json.loads(gzip.decompress(raw))
    events = {key(e): e for e in fixture["events"]}
    if len(events) != fixture["case_count"] or len(events) != len(fixture["events"]):
        raise ValueError("fixture has duplicate or missing heads")
    results = {}
    summaries = {}
    curves = {}
    horizon = fixture["seconds"]
    digest = hashlib.sha256(raw).hexdigest()
    for name, directory in (("reference", reference), ("compact", compact)):
        summaries[name], results[name] = read_run(
            directory, name, fixture, digest, events
        )
        curves[name] = series(results[name], events, horizon)
    ref, opt = results["reference"], results["compact"]
    mismatch = []
    for k, e in events.items():
        a, b = ref[k], opt[k]
        diff = [
            f
            for f in ("outcome", "reason", "lint_digest", "path", "blob")
            if a.get(f) != b.get(f)
        ]
        if diff:
            mismatch.append(
                {
                    "pr": k[0],
                    "head": k[1],
                    "path": e.get("path"),
                    "fields": diff,
                    "reference": {f: a.get(f) for f in diff},
                    "compact": {f: b.get(f) for f in diff},
                }
            )
    path_ref, path_opt = path_order(events, ref), path_order(events, opt)
    paths = sorted(path_ref.keys() | path_opt.keys())
    winners = [
        {"path": p, "reference": path_ref[p], "compact": path_opt[p]}
        for p in paths
        if path_ref[p] != path_opt[p]
    ]
    gold = {k: historic_outcome(e) for k, e in events.items() if historic_outcome(e)}
    missed_gold = [
        {"pr": k[0], "head": k[1], "production": v, "reference": ref[k]["outcome"]}
        for k, v in gold.items()
        if v != as_disposition(ref[k]["outcome"])
    ]
    confirmed = sum(
        bool(e.get("logged_terminals"))
        for e in events.values()
        if e.get("override") not in PRIOR
    )
    successful_groups = fixture["groups"]
    writer_phases = {
        k: round(sum(g[i] for g in successful_groups), 2)
        for i, k in enumerate(
            ("merges", "fetch_seconds", "build_seconds", "push_seconds")
        )
    }
    writer_phases["groups"] = len(successful_groups)
    a, b = curves["reference"][-1], curves["compact"][-1]
    diff_per_minute = (b["total_decisions"] - a["total_decisions"]) / (horizon / 60)
    throughput_fidelity = (
        confirmed * (1 - FIDELITY_TOLERANCE)
        <= a["total_decisions"]
        <= fixture["distinct_logged_heads"] * (1 + FIDELITY_TOLERANCE)
    )
    merge_fidelity = (
        abs(a["merges"] / fixture["historical_git_merges"] - 1) <= FIDELITY_TOLERANCE
    )
    hardware_fields = (
        "cpus",
        "image_version",
        "runner_image",
        "slots",
        "lint_source",
        "writer_source",
    )
    matching_runners = all(
        summaries["reference"].get(f) == summaries["compact"].get(f)
        and summaries["reference"].get(f) is not None
        for f in hardware_fields
    )
    gates = {
        "same_runner_and_sources": matching_runners,
        "no_unresolved_green_inputs": not fixture["unresolved"],
        "reference_decision_rate_in_range": throughput_fidelity,
        "reference_merge_rate_in_range": merge_fidelity,
        "reference_matches_verified_production_dispositions": not missed_gold,
        "per_head_decisions_match": not mismatch,
        "merged_paths_and_credit_order_match": not winners,
        "final_trees_match": summaries["reference"]["final_tree"]
        == summaries["compact"]["final_tree"],
        "gain_reaches_surge": diff_per_minute >= SURGE,
        "oldest_wait_does_not_increase": b["oldest_wait_seconds"]
        <= a["oldest_wait_seconds"],
    }
    output = {
        "fixture_sha256": digest,
        "heads": len(events),
        "surge_target_per_minute": SURGE,
        "reference_tolerance": FIDELITY_TOLERANCE,
        "distinct_logged_heads": fixture["distinct_logged_heads"],
        "production_confirmed_distinct_terminals": confirmed,
        "production_logged_git_merges": fixture["historical_git_merges"],
        "production_writer_phases": writer_phases,
        "verified_production_dispositions": len(gold),
        "historical_disagreements": missed_gold,
        "summaries": summaries,
        "hour_end": {name: curve[-1] for name, curve in curves.items()},
        "decisions_per_minute": {
            name: round(curve[-1]["total_decisions"] / (horizon / 60), 3)
            for name, curve in curves.items()
        },
        "gain_per_minute": round(diff_per_minute, 3),
        "identical_head_records": len(events) - len(mismatch),
        "comparable_lint_pairs": sum(
            "lint_digest" in ref[k] and "lint_digest" in opt[k] for k in events
        ),
        "lint_digest_disagreements": sum(
            ref[k]["lint_digest"] != opt[k]["lint_digest"]
            for k in events
            if "lint_digest" in ref[k] and "lint_digest" in opt[k]
        ),
        "mismatch_details": mismatch,
        "differing_path_order": winners,
        "gates": gates,
        "recommendation": "eligible for one-validator trial"
        if all(gates.values())
        else "keep production as is",
        "timing": {name: timings(rows, horizon) for name, rows in results.items()},
    }
    return output, curves


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("fixture", "reference", "compact", "output"):
        parser.add_argument(name, type=Path)
    args = parser.parse_args()
    report, curves = compare(args.fixture, args.reference, args.compact)
    args.output.mkdir(exist_ok=True, parents=True)
    (args.output / "comparison.json").write_text(json.dumps(report, indent=2) + "\n")
    with (args.output / "minutes.csv").open("w", newline="") as dest:
        writer = csv.DictWriter(dest, fieldnames=["variant", *curves["reference"][0]])
        writer.writeheader()
        for name, curve in curves.items():
            writer.writerows(dict(variant=name, **row) for row in curve)
    print(report["recommendation"], report["decisions_per_minute"], report["gates"])


if __name__ == "__main__":
    main()
