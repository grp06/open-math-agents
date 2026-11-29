import collections,json,os,time
from pathlib import Path
p=Path(os.environ['BC'])
def read(file):return [json.loads(x) for x in file.read_text().splitlines()]
def key(r):return (r['pr'],r['head'],r['merge'],r['t'],r['verdict'],r.get('reason'))
now=time.time()
eligible=[key(r) for r in read(p/'previous-verdicts.jsonl') if now-r['t']<=10800]
pub=collections.Counter(key(r) for r in read(p/'pub/verdicts.jsonl'))
assert not (collections.Counter(eligible)-pub)
old_marks={tuple(line.split()[:2]) for line in (p/'previous-done.tsv').read_text().splitlines()}
marks={tuple(line.split()[:2]) for line in (p/'pub/done.tsv').read_text().splitlines()}
assert old_marks<=marks
observed={}
for r in json.loads((Path(os.environ['GITHUB_WORKSPACE'])/'fixture/diagnostics/candidates.json').read_text()):
    observed[r['pr'],r['head'],r['merge']]=r['observed_verdict']
decisions=read(Path(os.environ['RESULTS']))
assert len(decisions)==6 and len({r['pr'] for r in decisions})==6
report={'eligible_previous_rows':len(eligible),'previous_receipts':len(old_marks),'published_receipts':len(marks),'selected':[]}
for r in decisions:
    assert pub[key(r)] and (str(r['pr']),r['head']) in marks
    later=observed[r['pr'],r['head'],r['merge']]
    report['selected'].append(dict(pr=r['pr'],head=r['head'],replay=r['verdict'],later_production=later,elapsed=r['end']-r['start']))
report['matching_production']=sum(r['replay']==r['later_production'] for r in report['selected'])
(Path(os.environ['RESULTS']).with_name('report.json')).write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps(report))
