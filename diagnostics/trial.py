"""Check fork-only synthetic artifacts and real GitHub job-level exclusion."""
from datetime import datetime, timezone
from pathlib import Path
import hashlib
import io
import json
import os
import subprocess
import time
import zipfile
import zlib

tmp = Path(os.environ["RUNNER_TEMP"])
root = Path(os.environ["GITHUB_WORKSPACE"])
work = tmp/"work"
work.mkdir()
inputs = json.loads((root/"fixture/diagnostics/input.json").read_text())
mode = inputs["mode"]
repo = os.environ["GITHUB_REPOSITORY"]
run_id = int(os.environ["GITHUB_RUN_ID"])
assert repo == "grp06/open-math-agents" and mode in ("primary","successor","missing")
calls = []
report = {"mode":mode,"run":run_id,"started":time.time(),"calls":calls}
report_file = tmp/"trial-report.json"
report_file.write_text(json.dumps(report))
source = (root/"harness/tools/batch_check.sh").read_text().split('case "$CMD" in')[0]
env = {**os.environ,"WS":str(root/"harness"),"BC":str(work),"SHARD":"8","SHARDS":"64","BATCH_CENSUS":str(work)}
env.pop("GH_TOKEN", None)
def sh(body):
    return subprocess.check_output(["bash","-c",source+"\n"+body],env=env,text=True)
def api(path, *, raw=False):
    calls.append(path)
    response = subprocess.check_output(["gh","api",f"repos/{repo}/actions/"+path],timeout=20)
    return response if raw else json.loads(response)
def save(publish):
    report["finished"] = time.time()
    report["publish"] = publish
    report_file.write_text(json.dumps(report,indent=2)+"\n")
    with open(os.environ["GITHUB_OUTPUT"],"a") as out:
        out.write("publish="+("yes" if publish else "no")+"\n")
def sha(n,v):
    return hashlib.sha1(f"fixture-{n}-{v}".encode()).hexdigest()
def fake(pr, gen, when):
    return dict(pr=pr,head=sha(pr,gen),merge=sha(pr,100+gen),verdict=("rejected" if pr%3==0 else "accepted"),
                reason="Synthetic fork fixture",problem=f"fixture-{pr}",kind="open",polarity="proof",t=when)
def identity(row):
    return row["pr"],row["head"]
def primary_rows(t):
    return [fake(pr,0,t) for pr in range(1001,1050)]
def store_rows(rows, marks):
    with (work/"verdicts.jsonl").open("w") as out:
        for row in rows:out.write(json.dumps(row,separators=(",",":"))+"\n")
    with (work/"done.tsv").open("w") as out:
        for pr,h,t in sorted(marks):out.write(f"{pr}\t{h}\t{t}\n")
    (work/"rej.tsv").touch()
    (work/"meta.tsv").touch()
def publish(rows, marks):
    store_rows(rows, marks)
    sh("publish_now")
    posted = [json.loads(l) for l in (work/"pub/verdicts.jsonl").read_text().splitlines()]
    assert [identity(r) for r in posted] == [identity(r) for r in rows]
    seen = {tuple(r.split("\t")[:2]) for r in (work/"pub/done.tsv").read_text().splitlines()}
    assert seen == {(str(n),h) for n,h,t in marks}
    report.update(revisions=len(posted),receipt_count=len(seen),revisions_sha=hashlib.sha256((work/"pub/verdicts.jsonl").read_bytes()).hexdigest())
    save(True)
if mode=="primary":
    rows=primary_rows(int(time.time()))
    # Give the two successors time to enter the native GitHub concurrency queue.
    time.sleep(55)
    publish(rows,{(r["pr"],r["head"],r["t"]) for r in rows})
    raise SystemExit(0)

predecessor = inputs["predecessor"]
run = api(f"runs/{predecessor}")
assert run["path"]==".github/workflows/shard-handoff-fixture.yml" and run["event"]=="push" and run["head_branch"]=="benchmark/shard-handoff-window"
assert run["head_sha"]==inputs["predecessor_sha"] and run["repository"]["full_name"]==repo and run["head_repository"]["full_name"]==repo
assert run["run_attempt"]==1 and run["id"]==predecessor
jobs = api(f"runs/{predecessor}/jobs?per_page=100")["jobs"]
owner, = [j for j in jobs if j["name"]=="Fixture shard 8"]
assert owner["status"]=="completed" and owner["conclusion"]=="success"
report.update(predecessor=predecessor,owner_completed=owner["completed_at"],predecessor_workflow_status=run["status"],
              peer_status=[j["status"] for j in jobs if j["name"]=="Unrelated fixture shard"])
arts = api(f"runs/{predecessor}/artifacts?per_page=100")["artifacts"]
wanted = "absent-fixture" if mode=="missing" else "bv-8"
found = [a for a in arts if a["workflow_run"]["id"]==predecessor and a["name"]==wanted and not a["expired"]]
if not found:
    assert mode=="missing"
    report["reason"]="The predecessor artifact was unavailable"
    save(False)
    raise SystemExit(0)
a,=found
blob = api(f"artifacts/{a['id']}/zip",raw=True)
assert a["digest"]=="sha256:"+hashlib.sha256(blob).hexdigest()
report["predecessor_artifact"]=a["id"]
with zipfile.ZipFile(io.BytesIO(blob)) as archive:
    for f in ("verdicts.jsonl","done.tsv"):
        assert archive.getinfo(f).file_size<1024*1024
    rows = [json.loads(l) for l in archive.read("verdicts.jsonl").splitlines()]
    marks = {(int(n),h,int(t)) for n,h,t in (l.split("\t") for l in archive.read("done.tsv").decode().splitlines())}
assert {identity(r) for r in rows}=={identity(r) for r in primary_rows(0)}
assert {(n,h) for n,h,t in marks}=={identity(r) for r in rows}
store_rows(rows, marks)
files = [f"proofs/synthetic-{i}.lean" for i in range(2000) if zlib.crc32(f"proofs/synthetic-{i}.lean".encode())%64==8][:2]
assert len(files)==2
# A revision of #1001 still gets its place before a newer PR for the same file.
# While it is running that file is unavailable to another lane. #1002 is already answered.
t=int(time.time())
candidates=[(1001,1,files[0]),(1002,0,files[1]),(2001,0,files[0]),(2002,0,files[1])]
(work/"open.txt").write_text("".join(f"{n} {sha(n,g)} {sha(n,100+g)}\n" for n,g,f in candidates))
(work/"meta.tsv").write_text("".join(f"{sha(n,100+g)}\t{sha(n,g)}\t{t}\t1\t{f}\t1\n" for n,g,f in candidates))
picks=sh('declare -A LANE_ITEM=(); first=$(pick 2); echo "$first"; LANE_ITEM[1]="$first"; pick 2').splitlines()
assert [int(r.split()[0]) for r in picks]==[1001,2002],picks
# The actual open listing retains every original PR, including its superseded historical head in done.tsv.
with (work/"open.txt").open("a") as out:
    for r in rows:
        if r["pr"] not in (1001,1002):out.write(f"{r['pr']} {r['head']} {r['merge']}\n")
new=[fake(1001,1,t),fake(2002,0,t)]
report.update(selected_while_file_busy=[1001,2002],preserved_old_heads=len(rows))
publish(rows+new,marks|{(r["pr"],r["head"],r["t"]) for r in new})
