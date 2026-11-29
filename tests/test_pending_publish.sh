#!/usr/bin/env bash
# Exercise the live publisher without GitHub, OIDC or a network write.
set -euo pipefail
repo=$(cd "$(dirname "$0")/.." && pwd)
ROOT=$(mktemp -d); trap 'rm -rf -- "$ROOT"' EXIT
REPO=sample/test; export ROOT REPO
mkdir -p "$ROOT/work" "$ROOT/base/tools" "$ROOT/done"; cd "$ROOT/work"
cp "$repo/tools/pending_states.py" "$ROOT/base/tools/"
sed -n '/^list_pending_pulls()/,/^}/p; /^publish_pending()/,/^}/p' "$repo/tools/merger_loop.sh" > publish.sh
source publish.sh
iso() { echo '2020-01-01T00:00:00Z'; }
gh() {
  case "$2" in
    graphql)
      local first=1
      [[ " $* " != *" after=p100 "* ]] || first=0
      if (( first )); then
        head -100 "$ROOT/open"
      elif [[ ${FAIL_PAGE:-0} == 1 ]]; then return 1
      elif [[ ${FLAKY_PAGE:-0} == 1 && ! -e "$ROOT/retried" ]]; then
        touch "$ROOT/retried"; echo 'HTTP 503' >&2; return 1
      else tail -n +101 "$ROOT/open"; fi > "$ROOT/page"
      jq -s --argjson first "$first" --argjson remaining "${GRAPH_BUDGET:-1000}" '{
        data:{rateLimit:{remaining:$remaining}, repository:{pullRequests:{
          pageInfo:{hasNextPage:($first == 1),endCursor:"p100"},
          nodes:map({number,title,headRefOid:.head,createdAt:.created_at,author:{login:.by,__typename:"User"},
            labels:{nodes:[],pageInfo:{hasNextPage:.review}}})
        }}}}' "$ROOT/page" ;;
    */pulls/103) echo true ;;
    *'status=queued'*) echo 123 ;;
    *) return 1 ;;
  esac
}
curl() { cp pending_post.json "$ROOT/posted"; echo '{"ok":true}'; }
awk 'BEGIN {for (i=1;i<=103;i++) printf "{\"number\":%d,\"title\":\"proof: p-%d\",\"created_at\":\"2021-01-01\",\"by\":\"submitter\",\"review\":%s}\n",i,i,(i==103?"true":"false")}' > "$ROOT/open"
{ seq 10000 45000; echo 1; echo 2; echo 3; } > "$ROOT/rejected.txt"
printf '11\tx\t1\turl\ttime\tsuccess\tcheck-proof #1\n' > "$ROOT/prev_inprog.tsv"
printf 'b2\tx\t3\turl\ttime\tsuccess\tbatch #2\n' > "$ROOT/queue.tsv"
printf '{"pr":3,"reason":"fix this"}\n' > "$ROOT/reasons.jsonl"
touch "$ROOT/verdicts.log"
sleep() { :; }
FLAKY_PAGE=1 publish_pending
[[ -e "$ROOT/retried" ]]
jq -e '(.items|length) == 100 and (.prs|length) == 103 and
       .prs[0].st == "checking" and .prs[1].st == "verdict" and
       .prs[2].reason == "fix this" and .prs[102].st == "review" and
       .items[0].id == "p-4" and .queue.queued == 123' "$ROOT/posted" >/dev/null
# A new revision has its own checking, queue and desk status. Rows carried
# over from an old index keep their previous behavior until refreshed.
sha=$(printf '%040d' 123)
older=$(printf '%040d' 456)
jq -c --arg h "$sha" 'if .number <= 3 then .head=$h else . end' "$ROOT/open" > "$ROOT/revised"
mv "$ROOT/revised" "$ROOT/open"
touch "$ROOT/done/pr.1.$older" "$ROOT/done/pr.2.$older" "$ROOT/done/pr.3.$older" "$ROOT/done/pr.3.$sha"
printf '10\t%s\t1\turl\ttime\tsuccess\tcheck-proof #1\n' "$older" > "$ROOT/prev_inprog.tsv"
printf '12\t%s\t1\turl\ttime\tsuccess\tcheck-proof #2\n' "$sha" > "$ROOT/queue.tsv"
publish_pending
jq -e '(.items|map(.pr)|index(1)) != null and (.items|map(.pr)|index(2)) != null and
       (.items|map(.pr)|index(3)) == null and (.prs[0]|has("st")|not) and
       .prs[1].st == "verdict" and .prs[2].st == "rejected"' "$ROOT/posted" >/dev/null
rm "$ROOT/posted"
FAIL_PAGE=1; if publish_pending; then exit 1; fi
[[ ! -e "$ROOT/posted" ]]
FAIL_PAGE=0
if GRAPH_BUDGET=100 publish_pending; then exit 1; fi
[[ ! -e "$ROOT/posted" ]]
touch "$ROOT/budget_low"
if publish_pending; then exit 1; fi
[[ ! -e "$ROOT/posted" ]]
echo 'Complete paginated reports, status precedence, large rejection sets and failed reads passed.'
