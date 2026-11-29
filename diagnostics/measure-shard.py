"""Drive the trusted shard worker on one runner with pinned historical submissions."""
from pathlib import Path
import json
import os
import shutil
import subprocess
import time

ws = Path(os.environ["WS"])
bc = Path(os.environ["BC"])
fixture = Path.cwd() / "fixture"
assert os.environ["GITHUB_REPOSITORY"] == "grp06/open-math-agents"
rows = json.loads((fixture/"diagnostics/lane-fixtures.json").read_text())
base = "f886cdbbef1686b14e98ec7d76639e8f3dc86d2a"
bc.mkdir(parents=True, exist_ok=True)

def git(*args, repo=ws, env=None, data=None):
    return subprocess.check_output(["git","-C",repo,*args],env=env,input=data).decode().strip()

assert git("rev-parse","HEAD")==base
remote = bc/"remote.git"
subprocess.run(["git","init","--bare","-q",remote],check=True)
# A local upload-pack must be able to serve every requested object, including
# the old proofs that are absent from the sparse checker working tree.
git("fetch","-q","--depth=1","--no-tags",
    "https://github.com/lefttosolve2/open-math-agents.git",base,*[r["head"] for r in rows],repo=remote)
git("config","user.name","fixture",repo=remote)
git("config","user.email","fixture@localhost",repo=remote)
git("config","uploadpack.allowFilter","true",repo=remote)

def tree(parent, changes):
    idx = {**os.environ,"GIT_INDEX_FILE":str(bc/"test-index")}
    git("read-tree",parent,env=idx,repo=remote)
    for mode,blob,path in changes:
        git("update-index","--add","--cacheinfo",f"{mode},{blob},{path}",env=idx,repo=remote)
    return git("write-tree",env=idx,repo=remote)

script = fixture/"tools/batch_check.sh"
candidate=git("hash-object","-w",script,repo=remote)
expiry=int(time.time())+1500
control=git("hash-object","-w","--stdin",data=f"{os.environ['GITHUB_RUN_ID']} 0 {expiry}\n".encode(),repo=remote)
main=git("commit-tree",tree(base,[("100755",candidate,"tools/batch_check.sh"),
    ("100644",control,".github/batch-extra-lane")]),"-p",base,"-m","Configure isolated replay",repo=remote)
git("update-ref","refs/heads/main",main,repo=remote)
# A second PR at the same path exercises the normal single-owner selection rule.
rows.append({**rows[0],"pr":rows[0]["pr"]+100000})
for r in rows:
    assert git("rev-parse",r['head']+":"+r['path'],repo=remote) == r['blob']
    git("cat-file","blob",r['blob'],repo=remote)
    merged=git("commit-tree",tree(main,[("100644",r['blob'],r['path'])]),"-p",main,"-p",r['head'],"-m",f"Fixture merge {r['pr']}",repo=remote)
    for ref,oid in [("head",r['head']),("merge",merged)]:
        git("update-ref",f"refs/pull/{r['pr']}/{ref}",oid,repo=remote)
git("remote","set-url","origin",remote.as_uri())
git("remote","set-url","--push","origin","/dev/null")
shutil.copyfile(script,bc/"batch_check.sh")
env={**os.environ,"SHARD":"0","SHARDS":"1","LANES":"2","CHECK_MEM":"6G","BATCH_DEADLINE":str(expiry)}
start=time.monotonic()
with open(bc/"worker.log","w") as log:
    worker=subprocess.Popen(["bash",bc/"batch_check.sh","worker"],env=env,stdout=log,stderr=subprocess.STDOUT)
    try:
        while time.monotonic()-start<1000 and worker.poll() is None:
            answers=bc/"done.tsv"
            if answers.exists() and len(answers.read_text().splitlines())>=len(rows): break
            if time.monotonic()-start > 90 and not (bc/"meta.tsv").stat().st_size:
                break
            time.sleep(2)
        (bc/"stop").touch()
        worker.wait(timeout=100)
    finally:
        if worker.poll() is None: worker.terminate()
results=[json.loads(line) for line in (bc/"verdicts.jsonl").read_text().splitlines()]
if len(results) != len(rows):
    for name in ("refs.txt","open.txt","new.txt","fetched.txt","new_m.txt","new_parents.txt","new_times.txt","new_diffs.txt","meta.tsv"):
        path = bc/name
        print(name, path.read_text()[:1500] if path.exists() else "missing", flush=True)
assert worker.returncode==0 and len(results)==len(rows), results
assert {(x['pr'],x['head']) for x in results}=={(x['pr'],x['head']) for x in rows}
assert all(x['verdict']=='accepted' for x in results),results
order=[x['pr'] for x in results]
assert order.index(rows[0]['pr'])<order.index(rows[-1]['pr'])
count=(bc/"worker.log").read_text().count("starting extra lane at 2G")
assert count>0,count
(bc/"summary.json").write_text(json.dumps(dict(extra_checks=count,elapsed=time.monotonic()-start,results=results),indent=2))
print("Verified",len(results),"exact heads and same-file filing order;",count,"extra lane admissions")
