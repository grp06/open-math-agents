"""Measure pushes of verified historical merge chains to fresh local Git receivers."""
import base64
import json
import os
from pathlib import Path
import random
import shutil
import struct
import subprocess
import sys
import tempfile
import time

source = Path.cwd()
groups = json.loads((source / "diagnostics/negotiation-groups.json").read_text())["groups"]
upstream = "https://github.com/lefttosolve2/open-math-agents.git"
variants = {
    "ordinary": "consecutive",
    "skipping": "skipping",
    "guarded": None,
}

def choose_algorithm(sender, tip, parent_tips, scratch):
    """Predict whether skipping covers strictly more parents with native Git."""
    scratch.mkdir()
    git(scratch, "init", "-q", "--bare")
    # Only the remote's known parent commits participate in this local
    # depth-one simulation. The new merge commits are private to the sender.
    data = "\n".join(parent_tips) + "\n"
    packed = subprocess.check_output(["git", "-C", sender, "pack-objects", "--stdout"],
                                     input=data.encode(), timeout=10)
    subprocess.run(["git", "-C", scratch, "index-pack", "--stdin"], input=packed,
                   stdout=subprocess.DEVNULL, check=True, timeout=10)
    (scratch / "shallow").write_text(data)
    refs = "".join(f"update refs/heads/parent-{n} {head}\n" for n, head in enumerate(parent_tips))
    subprocess.run(["git", "-C", scratch, "update-ref", "--stdin"], input=refs,
                   text=True, capture_output=True, check=True, timeout=10)
    common = {}
    for algorithm in ("consecutive", "skipping"):
        response = git(sender, "-c", "fetch.negotiationAlgorithm=" + algorithm, "fetch",
                       "--negotiate-only", "--negotiation-tip=" + tip, scratch.as_uri())
        # main is independently advertised by the receiving branch. Check
        # only the other parents that may be hidden during the real push.
        common[algorithm] = set(response.splitlines()) & set(parent_tips[1:])
    chosen = "skipping" if common["skipping"] > common["consecutive"] else "consecutive"
    return chosen, {k: len(v) for k,v in common.items()}

def git(repo, *args, env=None):
    return subprocess.check_output(["git", "-C", repo, *args], text=True, env=env, timeout=120).strip()

def copy_objects(src, dst):
    def copy_file(file, target):
        if Path(file).suffix in (".pack", ".idx") and Path(file).parent.name == "pack":
            os.link(file, target)
            return target
        return shutil.copy2(file, target)
    shutil.copytree(src, dst, copy_function=copy_file)

with tempfile.TemporaryDirectory() as tmp:
    root = Path(tmp)
    capture = root / "receive"
    capture.write_text('#!/usr/bin/env bash\nset -o pipefail\ntee "$WRITER_WIRE" | git receive-pack "$@"\n')
    capture.chmod(0o755)
    report = []
    for pos, group in enumerate(groups[:int(os.environ.get("GROUP_LIMIT", len(groups)))]):
        work = root / ("group-" + str(pos))
        work.mkdir()
        base = work / "base"
        base.mkdir()
        git(base, "init", "-q", "-b", "fixture-start")
        git(base, "config", "gc.auto", "0")
        git(base, "config", "maintenance.auto", "false")
        members = group["members"]
        inputs = [("refs/heads/main", group["before"])] + [(f"refs/pull/{r['pr']}/head", r["head"]) for r in members]
        git(base, "fetch", "-q", "--no-tags", "--depth=1", upstream, *[f"+{sha}:{ref}" for ref, sha in inputs])
        initial = work / "initial.git"
        copy_objects(base / ".git", initial)
        git(initial, "config", "core.bare", "true")
        git(initial, "config", "receive.hideRefs", "refs/pull/")
        (base / "tools").mkdir()
        shutil.copy(source / "tools/prooflen.py", base / "tools")
        spool = work / "req"
        spool.mkdir()
        for i, row in enumerate(members):
            title = base64.b64encode(f"Historical review (#{row['pr']})".encode()).decode()
            (spool / str(i)).write_text("\t".join([str(row["pr"]),row["head"],row["path"],row["mode"],"1",title,"-"]) + "\n")
        receipts = subprocess.check_output(
            [sys.executable, "-I", source / "tools/group_commits.py", group["before"], spool, *map(str, range(len(members)))],
            cwd=work, text=True, timeout=120
        ).splitlines()
        parent = group["before"]
        for row, receipt in zip(members, receipts, strict=True):
            _, result, commit = receipt.split("\t")
            assert result == "OK"
            assert git(base, "show", "-s", "--format=%T %P", commit).split() == [row["tree"], parent, row["head"]]
            assert git(base, "rev-parse", commit + ":" + row["path"]) == row["blob"]
            parent = commit
        tip = parent
        for repeat in range(2):
            order = list(variants)
            random.Random(pos * 11 + repeat).shuffle(order)
            for variant in order:
                receiver, sender = work / "receiver.git", work / "sender"
                copy_objects(initial, receiver)
                copy_objects(base, sender)
                git(sender, "remote", "add", "measure", receiver.as_uri())
                git(sender, "config", "remote.measure.receivepack", str(capture))
                assert git(receiver, "rev-parse", "main") == group["before"]
                wire = work / "wire"
                start = time.monotonic()
                chosen = variants[variant]
                common = {}
                if chosen is None:
                    chosen, common = choose_algorithm(sender, tip, [group["before"], *[r["head"] for r in members]], work / f"probe-{repeat}")
                probe_s = time.monotonic() - start
                git(sender, "-c", "fetch.negotiationAlgorithm="+chosen, "-c", "push.negotiate=true", "push", "-q", "measure",
                    tip + ":refs/heads/main", env={**os.environ, "WRITER_WIRE": str(wire)})
                elapsed = time.monotonic() - start
                assert git(receiver, "rev-parse", "main") == tip
                body = wire.read_bytes()
                off = body.index(b"PACK")
                version, objects = struct.unpack(">II", body[off+4:off+12])
                assert version in (2,3) and objects >= len(members)
                report.append(dict(group=group["after"],size=len(members),variant=variant,repeat=repeat,
                                   seconds=round(elapsed,3),bytes=len(body), objects=objects, chosen=chosen, commons=common, probe_seconds=round(probe_s,3), holdout=pos>=5))
                shutil.rmtree(receiver)
                shutil.rmtree(sender)
        print("Verified", len(members), "members on all three local receivers", flush=True)
        shutil.rmtree(work)
    Path(os.environ.get("WRITER_REPORT", "writer-negotiation.json")).write_text(json.dumps(report,indent=2)+"\n")
