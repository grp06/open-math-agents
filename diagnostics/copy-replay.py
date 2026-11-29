"""Compare physical slot refreshes, trusted lint, writer trees and credit calculations."""
import json, os, re, shutil, stat, subprocess, sys, time
from pathlib import Path
root = Path(os.environ['GITHUB_WORKSPACE'])
base = root/'base'
fixture = json.loads((base/'diagnostics/copy-members.json').read_text())
def git(repo,*args):
    return subprocess.check_output(['git','-C',repo,*args]).strip()
def copy(slot):
    t=time.monotonic()
    subprocess.run(['bash','-ec','source "$ROOT/base/tools/merger_workers.sh"; copy_review_checkout "$1"','bench',str(slot)],env=dict(os.environ,ROOT=str(root)),check=True)
    return round(time.monotonic()-t,2)
refs=[fixture['first']]+[r['head'] for r in fixture['items']]
git(base,'fetch','-q','--no-tags','--depth=1','--filter=blob:none','https://github.com/lefttosolve2/open-math-agents.git',*refs)
# Fetch objects needed for writing before comparing local timings.
for r in fixture['items']:
    assert git(base,'rev-parse',r['head']+':'+r['path']).decode()==r['blob']
    git(base,'cat-file','blob',r['blob'])
# Give both candidates full working trees. Seed only immutable pack data in
# the trial, then use the ordinary production checkout synchronization.
policy=base/'.github/merger-sparse-slots'
assert not policy.exists() or time.time() >= int(policy.read_text().split()[2])
dur={'normal':[],'shared-packs':[]};warm={};sizes={};standalone={}
for slot in (2,1,1,2):
    dst=root/f'base_{slot}'; name='shared-packs' if slot==1 else 'normal'
    if dst.exists():shutil.rmtree(dst)
    start=time.monotonic()
    if slot==1:
        packs=dst/'.git/objects/pack';packs.mkdir(parents=True)
        for pack in (base/'.git/objects/pack').glob('pack-*.pack'):
            if re.fullmatch(r'pack-[a-f0-9]{40}\.pack',pack.name) and stat.S_ISREG(pack.lstat().st_mode):
                os.link(pack,packs/pack.name)
    copy(slot);dur[name].append(round(time.monotonic()-start,3))
    warm[name]=copy(slot)
    # GNU du counts a shared inode only once across both operands.
    usage=subprocess.check_output(['du','-sm',base,dst],text=True).splitlines()
    sizes[name]=int(usage[1].split()[0]);standalone[name]=int(subprocess.check_output(['du','-sm',dst]).split()[0])
    assert git(dst,'write-tree')==git(base,'rev-parse','HEAD^{tree}')
    for path in ('tools/check.sh','.git/index','.git/config','.git/shallow','data/catalog.json'):
        assert (base/path).stat().st_ino != (dst/path).stat().st_ino, path
    # No regular file outside a hashed pack may share an inode with the source.
    if slot==1:
        shared=[]
        for path in dst.rglob('*'):
            if not path.is_file() or path.is_symlink():continue
            rel=path.relative_to(dst);original=base/rel
            if original.is_file() and original.stat().st_ino==path.stat().st_ino:
                assert re.fullmatch(r'\.git/objects/pack/pack-[a-f0-9]{40}\.pack',str(rel)),rel
                shared.append(str(rel))
        assert shared
results=[]
for slot in (2,1):
    dst=root/f'base_{slot}';w=root/f'work_{slot}';w.mkdir();(w/'base').symlink_to(dst)
    assert git(dst,'write-tree')==git(base,'rev-parse','HEAD^{tree}')
    assert not git(dst,'status','--porcelain','--untracked-files=no')
    assert (dst/'proofs').is_dir()
    q=w/'req';q.mkdir()
    sig=[];names=[]
    for r in fixture['items']:
        n=str(r['pr']);f=dst/r['path'];f.parent.mkdir(exist_ok=True)
        f.write_bytes(subprocess.check_output(['git','-C',dst,'cat-file','blob',r['blob']]))
        assert git(dst,'hash-object',str(f)).decode()==r['blob']
        lint=subprocess.run(['python3','-I','tools/lint.py',r['path'],'data/catalog.json','--id-cache',str(root/'ids')],cwd=dst,capture_output=True)
        assert lint.returncode==0,(n,lint.stdout)
        (w/'pr.json').write_text(json.dumps(dict(number=r['pr'],user=dict(login=r['handle']),merged_at=r['merged_at'],merge_commit_sha=r['merge'])))
        st='added' if r['mode']=='new' else 'modified'
        (w/'files.json').write_text(json.dumps([dict(filename=r['path'],status=st)]))
        subprocess.run([sys.executable,'-I','base/tools/ledger_entry.py','pr.json','files.json'],cwd=w,env=dict(os.environ,LEDGER_FILE=str(w/'ledger')),check=True)
        credit=json.loads((w/'ledger').read_text().splitlines()[-1])
        assert credit['pr']==r['pr'] and credit['handle']==r['handle'] and credit['path']==r['path']
        sig.append([json.loads(lint.stdout),credit]);names.append(n)
        (q/n).write_text('\t'.join([n,r['head'],r['path'],r['mode'],'1',r['title'],'-'])+'\n')
    lines=subprocess.check_output([sys.executable,'-I','base/tools/group_commits.py',fixture['first'],str(q),*names],cwd=w).decode().splitlines()
    assert len(lines)==len(names)
    prior=fixture['first']
    for l,r in zip(lines,fixture['items'],strict=True):
        n,status,c=l.split('\t');assert n==str(r['pr']) and status=='OK'
        assert git(dst,'show','-s','--format=%P',c).decode().split()==[prior,r['head']]
        assert git(dst,'rev-parse',c+'^{tree}').decode()==r['tree']
        prior=c
    results.append(sig)
assert results[0]==results[1]
# Each checkout retains its own pack links after the original directory moves.
base.rename(root/'source-hidden')
for slot in (1,2):
    dst=root/f'base_{slot}'
    for row in fixture['items']:
        assert git(dst,'--no-lazy-fetch','cat-file','-t',row['blob']) == b'blob'
        assert git(dst,'rev-parse',row['head']+':'+row['path']).decode()==row['blob']
(root/'source-hidden').rename(base)
report=dict(cold_copy_seconds=dur,warm_copy_seconds=warm,incremental_mb=sizes,standalone_mb=standalone,shared_packs=len(shared),verified_merges=len(results[0]),paths=sorted({r['path'].split('/')[0] for r in fixture['items']}))
print(json.dumps(report,indent=2))
(root/'measurements.json').write_text(json.dumps(report,indent=2)+'\n')
