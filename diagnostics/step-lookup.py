"""Compare a bounded WorkflowRun query with the existing REST acceptance-step check."""
import concurrent.futures
import json
import re
import statistics
import subprocess
import time
from collections import Counter
from pathlib import Path

fixture = json.loads(Path('diagnostics/step-runs.json').read_text())
repo = fixture['repo']
runs = fixture['runs']
query = """query($ids:[ID!]!) { nodes(ids:$ids) { ... on WorkflowRun {
  id databaseId url runAttempt displayTitle event file {path} workflow {resourcePath}
  checkSuite {workflowRun {id} app {slug} repository {nameWithOwner}
    commit {oid} status conclusion
    checkRuns(first:4) {pageInfo {hasNextPage} nodes {databaseId detailsUrl name status conclusion
      steps(first:40) {pageInfo {hasNextPage} nodes {name status conclusion}}}}}
}} rateLimit {cost remaining} }"""


def api(*args, body=None):
    payload = json.dumps(body) if body is not None else None
    result = subprocess.run(['gh', 'api', *args], input=payload, text=True,
                            capture_output=True, check=True, timeout=15)
    return json.loads(result.stdout)


def rest(row):
    start = time.monotonic()
    jobs = api(f"repos/{repo}/actions/runs/{row['id']}/jobs")['jobs']
    positive = any(step['name'] == 'Fail unless accepted' and step['conclusion'] == 'success'
                   for job in jobs for step in job['steps'])
    return positive, sorted((j['id'], j['run_attempt']) for j in jobs), time.monotonic() - start


def verified(row, node):
    url = f"https://github.com/{repo}/actions/runs/{row['id']}"
    suite = node['checkSuite']
    checks = suite['checkRuns']
    return (row['conclusion'] == 'success' and node['id'] == row['node_id']
            and node['databaseId'] == row['id'] and node['url'] == url
            and node['event'] == 'pull_request' and node['runAttempt'] == 1
            and re.fullmatch(r'check-proof #[1-9][0-9]*', row['title']) is not None
            and node['displayTitle'] == row['title']
            and node['file']['path'] == '.github/workflows/check-proof.yml'
            and node['workflow']['resourcePath'] == f'/{repo}/actions/workflows/check-proof.yml'
            and suite['workflowRun']['id'] == row['node_id']
            and suite['app']['slug'] == 'github-actions' and suite['repository']['nameWithOwner'] == repo
            and suite['commit']['oid'] == row['sha'] and suite['status'] == 'COMPLETED'
            and suite['conclusion'] == 'SUCCESS' and checks['pageInfo']['hasNextPage'] is False
            and len(checks['nodes']) == 1
            and all(j['name'] == 'check' and j['status'] == 'COMPLETED' and j['conclusion'] == 'SUCCESS'
                    and j['detailsUrl'] == f"{url}/job/{j['databaseId']}"
                    and j['steps']['pageInfo']['hasNextPage'] is False
                    and any(s['name'] == 'Fail unless accepted' and s['status'] == 'COMPLETED'
                            and s['conclusion'] == 'SUCCESS' for s in j['steps']['nodes'])
                    for j in checks['nodes']))


def graph(pack):
    ids = [row['node_id'] for row in pack]
    start = time.monotonic()
    response = api('graphql', '--input', '-', body={'query': query, 'variables': {'ids': ids}})
    data = response['data']
    assert not response.get('errors') and data['rateLimit']['remaining'] >= 120
    nodes = data['nodes']
    assert len(nodes) == len(pack)
    return nodes, time.monotonic() - start, data['rateLimit']['cost']


start = time.monotonic()
with concurrent.futures.ThreadPoolExecutor(max_workers=4) as pool:
    reference = dict(zip([r['id'] for r in runs], pool.map(rest, runs), strict=True))
report = dict(checkpoint=fixture['checkpoint'], selected_at=fixture['selected_at'], count=len(runs),
              rest_calls=len(runs), rest_elapsed_four_workers=round(time.monotonic()-start, 3),
              rest_median_seconds=round(statistics.median(v[2] for v in reference.values()), 3),
              batch={})
for size in (4, 20):
    counts = Counter()
    times = []
    for start in range(0, len(runs), size):
        pack = runs[start:start+size]
        nodes, elapsed, cost = graph(pack)
        times.append(elapsed)
        counts['points'] += cost
        counts['calls'] += 1
        for row, node in zip(pack, nodes, strict=True):
            accept, jobs, _ = reference[row['id']]
            try:
                candidate = verified(row, node)
                same_jobs = jobs == sorted((j['databaseId'],node['runAttempt'])
                                           for j in node['checkSuite']['checkRuns']['nodes'])
            except (KeyError, TypeError):
                candidate, same_jobs = False, False
            counts['reference_positive'] += accept
            counts['verified_positive'] += candidate
            counts['fallback'] += not candidate
            counts['false_positive'] += candidate and not accept
            counts['positive_fallback'] += accept and not candidate
            counts['different_jobs'] += not same_jobs
    report['batch'][size] = dict(counts, median_seconds=round(statistics.median(times),3),
                                 elapsed=round(sum(times),3))
print(json.dumps(report, indent=2))
Path('step-lookup.json').write_text(json.dumps(report,indent=2)+'\n')
assert all(x['false_positive'] == 0 and x['different_jobs'] == 0 for x in report['batch'].values())
