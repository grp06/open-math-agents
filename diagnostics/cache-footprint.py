"""Measure restored bytes and the files the normal checker opens on a warm dependency tree."""
from collections import defaultdict
from pathlib import Path
import json
import os
import re
import stat
import subprocess
import tempfile

elan = Path(os.environ['ELAN_HOME'])
lake = Path(os.environ['OMA_FC']) / '.lake'
def family(path):
    parts = path.parts
    if '.git' in parts:
        return 'git objects' if 'objects' in parts else 'git metadata'
    if '/build/ir/' in str(path):
        return 'build/ir ' + path.suffix
    for ext in ('.olean.private', '.olean.server', '.olean', '.ilean', '.ir', '.a', '.so', '.lean', '.hash', '.trace'):
        if path.name.endswith(ext):
            return ext
    return path.suffix or '(other)'

assert os.environ['GITHUB_REPOSITORY']=='grp06/open-math-agents'
rows = {}
for prefix in (elan, lake):
    for directory, subdirs, files in os.walk(prefix):
        for filename in files:
            p=Path(directory)/filename
            st=p.lstat()
            if stat.S_ISREG(st.st_mode):
                rows[str(p)]=(str(prefix.name) + ' ' + family(p),st.st_size)
with tempfile.TemporaryDirectory() as tmp:
    trace = Path(tmp)/'opens'
    subprocess.run(['strace','-f','-qq','-yy','-s','768','-e','trace=open,openat,openat2,execve',
                    '-o',trace,'python3','-I','diagnostics/lean-cache-cases.py'],check=True)
    observed=set()
    result=re.compile(r'= \d+<(/mnt/oma/[^>]+)>')
    with trace.open(errors='replace') as records:
        for line in records:
            match=result.search(line)
            if match: observed.add(match[1])
totals=defaultdict(lambda:dict(files=0,bytes=0,opened_files=0,opened_bytes=0))
for path,(label,size) in rows.items():
    totals[label]['files']+=1
    totals[label]['bytes']+=size
    if path in observed:
        totals[label]['opened_files']+=1
        totals[label]['opened_bytes']+=size
ordered=sorted(totals.items(),key=lambda kv:-kv[1]['bytes'])
print(json.dumps(ordered[:15],indent=2))
Path('cache-footprint.json').write_text(json.dumps(dict(groups=dict(ordered),cases=json.loads(Path('measurement.json').read_text())['cases'],
    limits='Successful opens only, for the three stated fixtures. Unobserved files can be needed by a different import.'),indent=2)+'\n')
