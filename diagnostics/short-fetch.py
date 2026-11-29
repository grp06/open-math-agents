"""Compare the writer's local-head fetches with one fetch of the same remote refs."""
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import time

fixture = json.loads(Path("diagnostics/small-groups.json").read_text())
remote = "https://github.com/lefttosolve2/open-math-agents.git"


def git(folder, *args):
    return subprocess.check_output(["git", "-C", folder, *args]).strip()


def copy_repo(src, dst):
    def copy(source, target):
        # Only immutable Git objects may be shared between the isolated trials.
        if Path(source).is_relative_to(src / "objects"):
            os.link(source, target)
            return target
        return shutil.copy2(source, target)
    shutil.copytree(src, dst, copy_function=copy)


report = []
with tempfile.TemporaryDirectory() as directory:
    root = Path(directory)
    seed = root / "seed"
    seed.mkdir()
    git(seed, "init", "-q", "--bare")
    git(seed, "remote", "add", "origin", remote)
    git(seed, "fetch", "-q", "--no-tags", "--depth=1", "origin", fixture["seed"])
    git(seed, "update-ref", "refs/heads/base", fixture["seed"])
    for index, group in enumerate(fixture["groups"]):
        sources = []
        refs = []
        for row in group["members"]:
            ref = f"refs/pull/{row['pr']}/head"
            src = root / str(row["pr"])
            copy_repo(seed, src)
            git(src, "fetch", "-q", "--no-tags", "--depth=1", "origin", ref)
            assert git(src, "rev-parse", "FETCH_HEAD").decode() == row["head"]
            private = f"refs/oma/req/{row['pr']}"
            git(src, "update-ref", private, row["head"])
            sources.append((src, private))
            refs.append(ref)
        times = {}
        for mode in (("local", "together") if index % 3 != 1 else ("together", "local")):
            dst = root / mode
            copy_repo(seed, dst)
            start = time.monotonic()
            if mode == "local":
                for src, private in sources:
                    git(dst, "fetch", "-q", "--no-tags", "--depth=1", src.as_uri(), private)
            git(dst, "fetch", "-q", "--no-tags", "--depth=1", "origin",
                "+" + group["before"] + ":refs/oma/main", *(refs if mode == "together" else []))
            times[mode] = round(time.monotonic()-start, 3)
            assert git(dst, "rev-parse", "refs/oma/main").decode() == group["before"]
            for row in group["members"]:
                assert git(dst, "rev-parse", row["head"] + ":" + row["path"]).decode() == row["blob"]
                blob = subprocess.check_output(["git", "-C", dst, "cat-file", "blob", row["blob"]])
                assert hashlib.sha1(f"blob {len(blob)}\0".encode()+blob).hexdigest() == row["blob"]
            shutil.rmtree(dst)
        for src, _ in sources:
            shutil.rmtree(src)
        entry = dict(before=group["before"], count=len(refs), seconds=times)
        report.append(entry)
        print(entry, flush=True)
Path("short-fetch.json").write_text(json.dumps(report,indent=2)+"\n")
