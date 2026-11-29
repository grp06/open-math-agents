"""Compare rotating and persistent writer repositories against the same historical groups."""
import base64
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import time

source = Path.cwd()
fixture = json.loads((source / "diagnostics/writer-groups.json").read_text())
remote = "https://github.com/lefttosolve2/open-math-agents.git"


def git(repo, *args, data=None):
    return subprocess.check_output(["git", "-C", repo, *args], input=data).strip()


def clone_seed(seed, destination):
    def copy(path, target):
        if Path(path).is_relative_to(seed / ".git/objects"):
            os.link(path, target)
            return target
        return shutil.copy2(path, target)
    shutil.copytree(seed, destination, copy_function=copy)


def replay(writer, group, mode, work):
    base = work / "base"
    base.unlink(missing_ok=True)
    base.symlink_to(writer)
    members = group["members"]
    # The normal leader has already fetched one of the incoming heads for its verdict.
    if mode == "rotating":
        git(writer, "fetch", "-q", "--no-tags", "--depth=1", "origin", members[0]["head"])
    start = time.monotonic()
    heads = [row["head"] for row in members[int(mode == "rotating"):]]
    git(writer, "fetch", "-q", "--no-tags", "--depth=1", "origin",
        "+" + group["before"] + ":refs/oma/main", *heads)
    fetched = time.monotonic()
    spool = work / "requests"
    spool.mkdir(exist_ok=True)
    names = []
    for index, row in enumerate(members):
        name = str(index)
        names.append(name)
        title = base64.b64encode(f"review (#{row['pr']})".encode()).decode()
        fields = [str(row["pr"]), row["head"], row["path"], row["mode"], "1", title, "-"]
        (spool / name).write_text("\t".join(fields) + "\n")
    result = subprocess.check_output(["python3", "-I", str(source / "tools/group_commits.py"),
                                      group["before"], spool, *names], cwd=work, text=True)
    built = time.monotonic()
    prior = group["before"]
    for row, receipt in zip(members, result.splitlines(), strict=True):
        _, status, commit = receipt.split("\t")
        assert status == "OK"
        tree, parent, head = git(writer, "show", "-s", "--format=%T %P", commit).decode().split()
        assert [tree, parent, head] == [row["tree"], prior, row["head"]]
        prior = commit
        # Seed the actual, previously verified object so the next fetch negotiates
        # against the same history that GitHub had after the historical push.
        raw = base64.b64decode(row["commit_object"], validate=True)
        oid = git(writer, "hash-object", "-w", "-t", "commit", "--stdin", data=raw)
        assert oid.decode() == row["oid"]
    git(writer, "update-ref", "refs/oma/main", group["after"])
    return {"fetch": round(fetched-start, 3), "build": round(built-fetched, 3)}


with tempfile.TemporaryDirectory() as tmp:
    root = Path(tmp)
    seed = root / "seed"
    seed.mkdir()
    git(seed, "init", "-q")
    # actions/checkout disables automatic GC in the production clone.
    git(seed, "config", "gc.auto", "0")
    git(seed, "config", "maintenance.auto", "false")
    git(seed, "remote", "add", "origin", remote)
    git(seed, "remote", "set-url", "--push", "origin", "/dev/null")
    git(seed, "fetch", "-q", "--no-tags", "--depth=1", "origin", fixture["seed"])
    git(seed, "update-ref", "refs/oma/main", fixture["seed"])
    (seed / "tools").mkdir()
    shutil.copy2(source / "tools/prooflen.py", seed / "tools")
    work = root / "work"
    work.mkdir()
    report = []
    for index, group in enumerate(fixture["groups"]):
        results = {}
        methods = ["rotating", "persistent"]
        if index % 2:
            methods.reverse()
        for mode in methods:
            writer = root / (f"worker-{index % 4}" if mode == "rotating" else "writer")
            if not writer.exists():
                clone_seed(seed, writer)
            results[mode] = replay(writer, group, mode, work)
        record = {"group": group["after"], "members": len(group["members"]), "timing": results}
        print(record, flush=True)
        report.append(record)
    Path("writer-reuse.json").write_text(json.dumps(report, indent=2) + "\n")
