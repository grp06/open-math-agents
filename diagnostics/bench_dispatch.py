"""Run a fixed checkpoint cohort through the production dispatch block and replay writer."""

from collections import Counter
import gzip
import json
import os
import shutil
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
import threading
import time

SOURCE = Path(__file__).resolve().parents[1]
KIT = SOURCE
sys.path.insert(0, str(KIT / "diagnostics/replay"))
from run import Replay, TERMINAL, git, hydrate


def worker(root, slot, run_id, number, head):
    event = json.loads((root / "inputs" / f"{number}.{head}").read_text())
    config = json.loads((root / "config.json").read_text())
    start = time.monotonic()
    marker = root / "done" / f"pr.{number}.{head}"
    row = dict(pr=number, head=head, check=run_id, started=start - config["start"])
    if marker.exists():
        row["outcome"] = "previously_recorded"
    else:
        # In production, verdict_one.sh runs only after its worker checks this marker.
        # Delegate to the very same pinned linter and local Git writer used by hour replay.
        replay = object.__new__(Replay)
        replay.root = root
        replay.trusted = root / "trusted"
        replay.mirror = root / "mirror.git"
        replay.catalogue = replay.trusted / "data/catalog.json"
        replay.env = config["env"]
        replay.speed = 1
        replay.started = config["start"]
        replay.refs = {number: (event["checked"], head)}
        replay.ref_prs = Counter()
        replay.lock = threading.Lock()
        row.update(replay.process(event, slot))
        if row["outcome"] in TERMINAL:
            marker.touch()
    row["finished"] = time.monotonic() - config["start"]
    (root / "output" / (run_id + ".json")).write_text(json.dumps(row) + "\n")


def benchmark(flag, dest):
    cohort = os.environ.get("COHORT", "cohort")
    if cohort not in {"cohort", "distributed", "contested", "single", "mixed"}:
        raise ValueError("unknown comparison cohort")
    fixture = json.loads(
        gzip.decompress((SOURCE / f"diagnostics/dispatch-{cohort}.json.gz").read_bytes())
    )
    dest.mkdir(parents=True, exist_ok=True)
    with TemporaryDirectory(prefix="dispatch-cohort-") as scratch:
        root = Path(scratch)
        for name in ("done", "inputs", "output"):
            (root / name).mkdir()
        (root / "base").symlink_to(SOURCE)
        for e in fixture["events"]:
            (root / "inputs" / f"{e['pr']}.{e['head']}").write_text(json.dumps(e))
        (root / "queue.tsv").write_text("\n".join(fixture["queue"]) + "\n")
        mirror = hydrate(KIT, fixture, root)
        slots = int(os.environ["TRIAL_SLOTS"])
        replay = Replay(fixture, root, mirror, "reference", slots, 1)
        for name in ("lint.py", "git_merge.sh", "group_commits.py"):
            shutil.copy2(SOURCE / "tools" / name, replay.trusted / "tools" / name)
        if os.environ["GROUP_BUILD"] == "1":
            control = SOURCE / ".github/merger-group-build"
            control.write_text("use 48 " + str(int(time.time()) + 3600) + "\n")
        (SOURCE / ".github/merger-gather").write_text(os.environ["GATHER_SECONDS"] + "\n")
        replay.env["GITHUB_WORKSPACE"] = str(root)
        for slot in range(slots):
            shutil.copy2(SOURCE / "tools/group_commits.py", root / f"work_{slot+1}/base/tools/group_commits.py")
        if flag:
            replay.env["REPLAY_LINT_IDS"] = str(root / "catalog-ids")
        start = time.monotonic()
        (root / "config.json").write_text(json.dumps(dict(start=start, env=replay.env)))
        subprocess.run(
            ["bash", SOURCE / "diagnostics/bench_dispatch.sh", str(flag)],
            cwd=root,
            check=True,
        )
        rows = [json.loads(f.read_text()) for f in (root / "output").glob("*.json")]
        expected = {s.split("\t")[0] for s in fixture["queue"]}
        if {r["check"] for r in rows} != expected:
            raise ValueError("one or more checker results missing from the final queue")
        merges = {r["commit"]: r for r in rows if r["outcome"] == "merged"}
        chain = (
            git(
                mirror,
                "log",
                "--first-parent",
                "--format=%H %P",
                fixture["base"] + "..refs/heads/main",
            )
            .decode()
            .splitlines()
        )
        if len(merges) != len(chain):
            raise ValueError("unexpected mirror history")
        for order, line in enumerate(reversed(chain)):
            commit, _, submitted = line.split()
            if merges[commit]["head"] != submitted:
                raise ValueError("wrong merge parent")
            merges[commit]["merge_order"] = order
        summary = dict(
            slots=slots,
            flag=flag,
            runtime=max(r["finished"] for r in rows),
            tree=git(mirror, "rev-parse", "main^{tree}").decode().strip(),
            counts=dict(Counter(r["outcome"] for r in rows)),
            heads=len(fixture["events"]),
            rows=len(rows),
            lints=sum("lint_digest" in r for r in rows),
            writer_calls=sum("writer_seconds" in r for r in rows),
            image=os.getenv("ImageVersion"),
            cpus=len(os.sched_getaffinity(0)),
        )
        (dest / "summary.json").write_text(json.dumps(summary, indent=2) + "\n")
        (dest / "results.json").write_text(json.dumps(rows) + "\n")
        print(summary, flush=True)


if __name__ == "__main__":
    if sys.argv[1] == "worker":
        worker(
            Path(sys.argv[2]),
            int(sys.argv[3]),
            sys.argv[4],
            int(sys.argv[5]),
            sys.argv[6],
        )
    else:
        benchmark(int(sys.argv[1]), Path(sys.argv[2]).resolve())
