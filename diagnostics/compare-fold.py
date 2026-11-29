"""Replay the production queue fold, checking both the queue and any durable effects."""
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import time

source = Path.cwd()
pin = "3b27f6465006d5c076859ccaeb3af4e9e7a3499e"
loop = (source / "tools/merger_loop.sh").read_text()
a = loop.index("  if [ $(( NOW - LAST_MERGE ))")
b = loop.index("  # every free slot", a)
legacy = loop[a:b]
read_loop = legacy.index("    while IFS=")
read_end = legacy.index("    # one check-proof", read_loop)
lines = legacy[read_loop:read_end]
stream = lines.replace(" >> next.tsv\n","\n").replace("done < all.tsv","done < all.tsv > next.tsv")
assert lines != stream and " >> next.tsv" not in stream
rank = '    if [[ ! -s pending.txt ]] && python3 -I "$RANK" > next.fast; then\n      mv next.fast next.tsv\n    else\n' + stream + '    fi\n'
def command(body):
    return 'set -uo pipefail\nROOT=$PWD; SPOOL=$ROOT/spool; NOW=100; LAST_MERGE=0; QI=0\nmapfile -t QL < queue.tsv\ncp incoming spool/c.in\n' + body + "\nprintf '%s\\n' \"${QL[@]}\" > result.tsv\n"
methods = {k:command(legacy if body is None else legacy[:read_loop]+body+legacy[read_end:])
           for k,body in (("ordinary",None),("stream",stream),("rank",rank))}
def sha(data): return hashlib.sha256(data).hexdigest()
with tempfile.TemporaryDirectory() as d:
    root=Path(d)
    git=["git","-C",str(root)]
    subprocess.run(git+["init","-q","--bare"],check=True)
    subprocess.run(git+["fetch","-q","--depth=1","--no-tags","https://github.com/lefttosolve2/open-math-agents.git",pin],check=True)
    rows=subprocess.check_output(git+["show",pin+":queue.tsv"]).splitlines()
    receipts=set(subprocess.check_output(git+["show",pin+":done.list"]).decode().splitlines())
    assert all(re.fullmatch(r'[A-Za-z0-9_.-]+',key) for key in receipts)
    work=root/"work";work.mkdir();done=work/"done";done.mkdir();(work/"spool").mkdir()
    for name in receipts:(done/name).touch()
    for k,v in methods.items():(work/(k+".sh")).write_text(v)
    env=dict(os.environ,RANK=str(source/"diagnostics/queue-rank.py"),LC_ALL="C")
    results=[]
    for size, special in ((len(rows),False),(100000,False),(len(rows),True)):
        queue=rows.copy()
        for i in range(len(queue),size):
            n=str(1500000+i).encode();h=hashlib.sha1(n).hexdigest().encode()
            queue.append(b'\t'.join([n,h,b'1',b'url',b'when',b'success' if i%7 else b'failure',b'check-proof #'+n,b'']))
        more=queue[:600]+[b'\t'.join([b'999999003',b'b'*40,b'1',b'url',b'when',b'success',b'check-proof #999999001',b'']),b'\t'.join([b'999999002',b'a'*40,b'1',b'url',b'when',b'failure',b'check-proof #999999001',b''])]
        if special:
            more += [b'\t'.join([b'999999004',b'c'*40,b'1',b'url',b'when',b'action_required',b'legacy title',b'']),b'\t'.join([b'999999005',b'd'*40,b'1',b'url',b'when',b'',b'',b''])]
        (work/"pending.txt").write_bytes(b'e'*40+b'\n' if special else b'')
        (work/"incoming").write_bytes(b'\n'.join(more)+b'\n')
        (work/"queue.tsv").write_bytes(b'\n'.join(queue)+b'\n')
        signature=None;times={}
        for method in ["ordinary","stream","rank","rank","stream","ordinary"]:
            (work/"watch.txt").write_bytes(b'')
            start=time.monotonic()
            subprocess.run(["bash",method+".sh"],cwd=work,env=env,check=True,stdout=subprocess.DEVNULL)
            elapsed=time.monotonic()-start
            markers={p.name for p in done.iterdir()}
            value=(sha((work/"result.tsv").read_bytes()),sha((work/"watch.txt").read_bytes()),sorted(markers-receipts))
            assert not receipts-markers
            if signature is None:signature=value
            assert value==signature,(method,value,signature)
            for name in markers-receipts:(done/name).unlink()
            times.setdefault(method,[]).append(round(elapsed,3))
        r=dict(rows=size,special=special,seconds=times,queue_sha=signature[0],new_receipts=len(signature[2]));print(r,flush=True);results.append(r)
    Path("queue-fold.json").write_text(json.dumps({"checkpoint":pin,"cohorts":results},indent=2)+"\n")
