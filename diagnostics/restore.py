"""Read the finished producer's pinned artifact and its original census on the fork."""
import hashlib
import io
import json
import os
import subprocess
import zipfile
from pathlib import Path

upstream = 'lefttosolve2/open-math-agents'
run_id = 46245847602
def api(endpoint):
    return subprocess.check_output(['gh', 'api', f'repos/{upstream}/actions/{endpoint}'], timeout=40)

run = json.loads(api(f'runs/{run_id}'))
assert (run['repository']['full_name'],run['head_repository']['full_name'],run['head_branch'],run['path'],run['event'],run['run_attempt']) == (upstream,upstream,'main','.github/workflows/batch-check.yml','push',1)
assert run['head_sha']=='a5a975da5d24f44ed5f732f9ef3269c397e57442'
jobs = json.loads(api(f'runs/{run_id}/jobs?per_page=100'))
assert len(jobs['jobs']) == jobs['total_count']
owner, = [j for j in jobs['jobs'] if j['name']=='check (15)']
assert owner['conclusion']=='success'
bc=Path(os.environ['BC'])
bc.mkdir(exist_ok=True,parents=True)
for aid,name,digest,files in [
    (15308893124,'bv-15','e9e2f653c895fcd447ca9c300fc4c21411487ea64580def108b1770f2d72bd54',('verdicts.jsonl','done.tsv')),
    (15306999283,'bcensus','6b8675dcb82d2255c681eebba8653d06dae252f06ae97a849f472426a3f31db0',('reviewed.tsv','recheck.tsv','rej.tsv','green-queue.tsv'))
]:
    info=json.loads(api(f'artifacts/{aid}'))
    assert info['name']==name and not info['expired'] and info['workflow_run']['id']==run_id
    assert info['workflow_run']['head_sha']==run['head_sha'] and info['digest']=='sha256:'+digest
    data=api(f'artifacts/{aid}/zip')
    assert hashlib.sha256(data).hexdigest()==digest
    with zipfile.ZipFile(io.BytesIO(data)) as source:
        for filename in files:
            assert source.namelist().count(filename)==1 and source.getinfo(filename).file_size < 40_000_000
            (bc/filename).write_bytes(source.read(filename))
for filename in ('done.tsv','verdicts.jsonl'):
    (bc/('previous-'+filename)).write_bytes((bc/filename).read_bytes())
