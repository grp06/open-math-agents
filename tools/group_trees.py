"""Prepare possible one-file Git trees for a merge group. The writer decides which requests can merge."""
from pathlib import Path
import re
import subprocess
import sys
import uuid


def git(*args, data=None):
    return subprocess.check_output(["git", "-C", "base", *args], input=data)


def prepare(main, spool, requests):
    paths = []
    heads = []
    modes = []
    for request in requests:
        _, head, path, mode, *_ = (spool / request).read_bytes().rstrip(b"\n").split(b"\t")
        if not re.fullmatch(rb"[0-9a-f]{40}", head) or not re.fullmatch(rb"(proofs|reductions|statements)/[A-Za-z0-9_.'-]+\.lean", path):
            raise ValueError("unrecognized request")
        heads.append(head)
        paths.append(path)
        modes.append(mode)
    if len(set(paths)) != len(paths):
        return
    queries = b"".join(head + b":" + path + b"\n" for head, path in zip(heads, paths))
    objects = git("cat-file", "--batch-check=%(objectname) %(objecttype)", data=queries).splitlines()
    existing = {row.split(b"\t")[1] for row in git("ls-tree", main, "--", *paths).splitlines()}
    plan = []
    for i, (path, mode, obj) in enumerate(zip(paths, modes, objects, strict=True)):
        if obj.endswith(b" blob") and (mode == b"replace" or path not in existing):
            plan.append((i, path, obj.split()[0]))
    if not plan:
        return

    # fast-import keeps the directory trees in memory across updates. Asking for the
    # root after each edit materializes that intermediate tree. The scratch ref is
    # reset before the import finishes; every actual commit still goes through the writer.
    ref = b"refs/oma/tree-build-" + uuid.uuid4().hex.encode()
    commands = [b"feature done", b"commit " + ref, b"committer oma <oma@localhost> 1 +0000",
                b"data 0", b"", b"from " + main.encode()]
    for _, path, blob in plan:
        commands.extend([b"M 100644 " + blob + b" " + path, b'ls ""'])
    commands.extend([b"", b"reset " + ref, b"", b"done", b""])
    roots = git("fast-import", "--quiet", data=b"\n".join(commands)).splitlines()
    trees = []
    for row in roots:
        match = re.fullmatch(rb"040000 tree ([0-9a-f]{40})\t", row)
        if not match:
            raise ValueError("unexpected root tree")
        trees.append(match[1])
    if len(trees) != len(plan):
        raise ValueError("incomplete tree group")
    # Only propose trees. The writer verifies each proposal against its actual
    # chain tip and the exact submitted blob before allowing it into a commit.
    results = [b""] * len(requests)
    for (i, _, _), tree in zip(plan, trees, strict=True):
        results[i] = tree
    sys.stdout.buffer.write(b"\n".join(results) + b"\n")


if __name__ == "__main__":
    prepare(sys.argv[1], Path(sys.argv[2]), sys.argv[3:])
