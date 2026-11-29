#!/usr/bin/env bash
set -euo pipefail
cd "$WS"
pin=$(git rev-parse HEAD)
[[ $pin == 235e7cabb1d7ea0d1836533ea1ee9458e2f9de14 ]]
input="$GITHUB_WORKSPACE/fixture/diagnostics/candidates.json"
jq -r '.[] | [.pr,.head,.merge] | @tsv' "$input" > "$BC/open.txt"
mapfile -t specs < <(awk '{print "+" $3 ":refs/oma/m/" $1}' "$BC/open.txt")
git fetch -q --no-tags --depth=2 --filter=blob:none origin "${specs[@]}"
while read -r pr h m; do
  [[ $(git rev-parse "$m^2") == "$h" && $(git rev-parse "refs/oma/m/$pr") == "$m" ]]
done < "$BC/open.txt"
# The historical main tree and all candidate merge objects are pinned before replay.
sed '/^case "\$CMD" in/,$d' tools/batch_check.sh > "$RUNNER_TEMP/batch-functions.sh"
source "$RUNNER_TEMP/batch-functions.sh"
declare -A LANE_ITEM=()
touch "$BC/meta.tsv"
describe
[[ $(wc -l < "$BC/meta.tsv") -eq $(jq length "$input") ]]
: > "$RESULTS"
for counter in 0 1 2 3 4 5; do
  picked=$(pick "$counter")
  if [[ -z $picked ]]; then break; fi
  read -r pr h m <<< "$picked"
  jq -e --argjson p "$pr" --arg h "$h" --arg m "$m" 'any(.[]; .pr==$p and .head==$h and .merge==$m)' "$input" >/dev/null
  w="$BC/work-$pr"
  start=$(date +%s)
  if ! prepare "$w" "$pr" "$m"; then
    if ! sandbox "$w" require-cap; then echo "Required sandbox capacity unavailable" >&2; exit 1; fi
  fi
  # Fail closed on capacity or environment faults. Never turn a fault into a diagnosis.
  jq -e '.verdict=="rejected" or .verdict=="accepted"' "$w/verdict.json" >/dev/null
  record "$w" "$pr" "$m" "$h"
  [[ $RECORDED == 1 && $(git rev-parse HEAD) == "$pin" ]]
  jq -c --argjson start "$start" --argjson end "$(date +%s)" '.+{start:$start,end:$end}' < <(tail -1 "$BC/verdicts.jsonl") >> "$RESULTS"
done
# The input here is a sample. Only a complete open list can prune historical markers.
mv "$BC/open.txt" "$BC/sampled-open.txt"
publish_now
python3 -I "$GITHUB_WORKSPACE/fixture/diagnostics/verify.py"
