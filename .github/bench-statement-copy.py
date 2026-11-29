"""Compare two private checkout layouts on the same Git objects and timing boundaries."""
import collections,hashlib,json,os,random,shutil,statistics,subprocess as sp,tempfile,time
from pathlib import Path
root=Path.cwd()
def cmd(*args,cwd=None,env=None):return sp.check_output(args,cwd=cwd,env=env,stderr=sp.PIPE,timeout=120)
def git(repo,*args):return cmd('git','-C',repo,*args)
def ms():return time.monotonic()
def timed(f):
 start=ms(); ret=f();return ret,round(ms()-start,4)
pin=git(root,'rev-parse','HEAD').decode().strip()
src=(root/'tools/merger_workers.sh').read_text();sparse=src.replace('--exclude=\'/proofs/\'', "--exclude='/proofs/' --exclude='/statements/'").replace("'/*' '!/proofs/'", "'/*' '!/proofs/' '!/statements/'")
assert sparse!=src and sparse.count("--exclude='/statements/'")==1 and sparse.count("'!/statements/'")==1
files=json.loads((root/'.github/bench-statement-cases.json').read_text())
rng=random.Random(8);rng.shuffle(files);cases=files[:36]+['proofs/oeis-does-not-exist.lean','tools/absent.lean']
out=dict(pin=pin,copy=[],lint=[],inputs=[],runner=os.environ.get('ImageVersion'))
with tempfile.TemporaryDirectory(dir=os.environ['RUNNER_TEMP']) as td:
 d=Path(td);(d/'base').symlink_to(root,target_is_directory=True)
 (root/'.github/merger-sparse-slots').write_text('use 32 4102444800\n')
 for arm,code in [('ordinary',src),('candidate',sparse)]:
  (d/(arm+'.sh')).write_text(code)
 def copy(arm,slot):
  cmd('bash','-eu','-c','source "$1"; copy_review_checkout "$2"','bash',str(d/(arm+'.sh')),str(slot),env=dict(os.environ,ROOT=str(d)))
 for it in range(6):
  arms=['ordinary','candidate'] if it%2==0 else ['candidate','ordinary']
  # Each slot has its own working files, Git index, refs, and result directory.
  for arm in arms:
   slot=1 if arm=='ordinary' else 2;target=d/f'base_{slot}'
   if it==3:shutil.rmtree(target)
   start=ms();copy(arm,slot);elapsed=round(ms()-start,4)
   assert git(target,'rev-parse','HEAD').decode().strip()==pin
   assert 'prepared sparse checkout for slot '+str(slot) in (d/'merger_out.txt').read_text()
   assert not (target/'proofs').exists()
   assert (target/'statements').is_dir()==(arm=='ordinary')
   out['copy'].append(dict(it=it,arm=arm,seconds=elapsed,kind='cold' if it in (0,3) else 'warm'))
 normal=d/'base_1';small=d/'base_2'
 code=(normal/'tools/lint.py').read_text()
 change='''statement_names = set(json.loads(Path(os.environ["REPLAY_STATEMENTS"]).read_bytes()))


def has_statement(rel):
    return Path(rel).name in statement_names


'''
 patch=code.replace('def describe_target(tid):',change+'def describe_target(tid):').replace('if not os.path.exists(statement_file):','if not has_statement(statement_file):')
 assert patch.count('if not has_statement(statement_file):')==1
 (small/'tools/lint.py').write_text(patch)
 def names():
  data=git(small,'ls-tree','-z',pin+':statements')
  result=[]
  for row in data.split(b'\0')[:-1]:
   meta,name=row.split(b'\t',1);mode,kind,oid=meta.split()
   assert mode in (b'100644',b'100755') and kind==b'blob'
   result.append(name.decode())
  (d/'names.json').write_text(json.dumps(result));return len(result)
 for it,path in enumerate(cases):
  outputs={};credits={}
  arms=['ordinary','candidate'] if it%2==0 else ['candidate','ordinary']
  for a in arms:
   b=normal if a=='ordinary' else small
   def prepare():
    folders=['reductions','data'] if a=='candidate' else ['statements','reductions','data']
    git(b,'checkout','-q',pin,'--',*folders)
    git(b,'checkout','-q',pin,'--','content/proposals')
    if a=='candidate':out['statement_count']=names()
    if (root/path).is_file():
     target=b/path;target.parent.mkdir(parents=True,exist_ok=True);target.write_bytes(git(b,'show',pin+':'+path))
   _,prep=timed(prepare);out['inputs'].append(dict(path=path,arm=a,seconds=prep))
   env=dict(os.environ,REPLAY_STATEMENTS=str(d/'names.json'))
   t=ms();p=sp.run(['python3','-I','tools/lint.py',path,'data/catalog.json','--id-cache',str(d/('ids-'+a))],cwd=b,env=env,capture_output=True,timeout=15)
   assert p.returncode in (0,1) and not p.stderr,(a,path,p.stderr[:200]); outputs[a]=(p.returncode,p.stdout)
   out['lint'].append(dict(path=path,arm=a,seconds=round(ms()-t,4),accepted=p.returncode==0))
   if not p.returncode:
    wd=d/('receipt-'+a);wd.mkdir(exist_ok=True)
    if not (wd/'base').exists():(wd/'base').symlink_to(b,target_is_directory=True)
    (wd/'pr.json').write_text(json.dumps(dict(number=1,user=dict(login='fixture'),body='',merged_at='2026-11-29T00:00:00Z')))
    (wd/'files.json').write_text(json.dumps([dict(filename=path,status='added')]))
    dest=wd/'result';dest.unlink(missing_ok=True)
    cmd('python3','-I',str(b/'tools/ledger_entry.py'),'pr.json','files.json',cwd=wd,env=dict(env,LEDGER_FILE=str(dest)))
    credits[a]=dest.read_bytes()
  assert outputs['ordinary']==outputs['candidate'] and credits.get('ordinary')==credits.get('candidate'),path
 out['compared']=len(cases);out['byte_differences']=0
 for field in ('copy','inputs','lint'):
  for arm in ('ordinary','candidate'):
   vals=[v['seconds'] for v in out[field] if v['arm']==arm]
   print(field,arm,'total',round(sum(vals),3),'median',round(statistics.median(vals),3))
 Path(os.environ['RUNNER_TEMP'],'statement-cost.json').write_text(json.dumps(out,indent=2)+'\n')
