"""Reuse file routing derived from immutable merge commits in trusted shard artifacts."""

from pathlib import Path
import re
import sys
import zlib


OID = re.compile(rb"[0-9a-f]{40}")
FILE = re.compile(rb"(?:proofs|reductions|statements)/[A-Za-z0-9_.'-]+\.lean")


def routes(source, publishing, shard, shards):
    paths = {}
    for line in source:
        # The worker can be appending to meta.tsv while its artifact is made.
        if not line.endswith(b"\n"):
            continue
        fields = line[:-1].split(b"\t")
        if publishing:
            if len(fields) != 6 or fields[3] != b"1" or fields[5] != b"1":
                continue
            merge, head, path = fields[0], fields[1], fields[4]
        else:
            if len(fields) != 3:
                continue
            merge, head, path = fields
        if not (OID.fullmatch(merge) and OID.fullmatch(head) and FILE.fullmatch(path)):
            continue
        pair = merge, head
        if paths.setdefault(pair, path) != path:
            paths[pair] = None
    for (merge, head), path in paths.items():
        if path is None:
            continue
        owner = zlib.crc32(path) % shards
        if publishing and owner == shard:
            yield b"\t".join((merge, head, path)) + b"\n"
        elif not publishing and owner != shard:
            yield b"\t".join((merge, head)) + b"\n"


if __name__ == "__main__":
    mode, source, target, shard, shards = sys.argv[1:]
    if mode not in ("publish", "load") or not 0 <= int(shard) < int(shards):
        sys.exit(2)
    target = Path(target)
    temporary = target.with_suffix(".tmp")
    with open(source, "rb") as records, temporary.open("wb") as out:
        out.writelines(routes(records, mode == "publish", int(shard), int(shards)))
    temporary.replace(target)
