#!/usr/bin/env bash
# Drive the batch census and shard selector with one lost receipt and one delivered verdict.
set -euo pipefail
repo=$(cd "$(dirname "$0")/.." && pwd)
scratch=$(mktemp -d)
trap 'rm -rf "$scratch"' EXIT
export FIXTURE=$scratch REPO=fixture/repo MAX_SHARDS=0
export SHARD=0 SHARDS=1 WS=$repo BC="$scratch/state" OUT="$scratch/state"
mkdir -p "$scratch/bin" "$scratch/prior"
export PATH="$scratch/bin:$PATH"
lost=$(printf '%040d' 1)
reviewed=$(printf '%040d' 2)
queued=$(printf '%040d' 3)
old=$(( $(date +%s) - 86400 ))
now=$(date +%s)
printf '1\t%s\t%s\n2\t%s\t%s\n3\t%s\t%s\n' "$lost" "$old" "$reviewed" "$old" "$queued" "$old" > "$scratch/prior/done.tsv"
date -u +%FT%TZ > "$scratch/prior/cursor"
touch "$scratch/prior/rej.tsv" "$scratch/prior/verdicts.jsonl"
(cd "$scratch/prior" && zip -q "$scratch/prior.zip" done.tsv rej.tsv verdicts.jsonl cursor)
printf 'b1-%s.3\nb2-%s.3\nb3-%s.3\npr.2.%s\n' "${lost:0:12}" "${reviewed:0:12}" "${queued:0:12}" "$reviewed" > "$scratch/markers"
printf '99\t%s\t1\trun\tdate\tsuccess\tcheck-proof #3\n' "$queued" > "$scratch/queue"
cat > "$scratch/bin/gh" <<'MOCK'
#!/bin/sh
case "$*" in
  *'artifacts?name=bcensus'*) printf '1\t42\n' ;;
  *'actions/runs/42 '*) echo 42 ;;
  *'artifacts/1/zip') cat "$FIXTURE/prior.zip" ;;
  *'branches/merger-state '*) printf '%040d\t%s\n' 1 "$SAVED" ;;
  *'contents/done.list?'*) cat "$FIXTURE/markers" ;;
  *'contents/queue.tsv?'*) [ "${NO_QUEUE:-0}" = 0 ] && cat "$FIXTURE/queue" ;;
  *'check-proof.yml/runs?'*|*'search/issues?'*) exit 0 ;;
  *) echo "unexpected API request $*" >&2; exit 1 ;;
esac
MOCK
chmod +x "$scratch/bin/gh"
export SAVED
SAVED=$(date -u -d "@$((now - 3600))" +%FT%TZ)
bash "$repo/tools/batch_census.sh"
[[ ! -s "$BC/recheck.tsv" ]]
SAVED=$(date -u -d "@$now" +%FT%TZ)
NO_QUEUE=1 bash "$repo/tools/batch_census.sh"
[[ ! -s "$BC/recheck.tsv" ]]
bash "$repo/tools/batch_census.sh"
[[ $(cat "$BC/recheck.tsv") = "$(printf '1\t%s\t%s' "$lost" "$old")" ]]
[[ $(cat "$BC/reviewed.tsv") = "$(printf '2\t%s' "$reviewed")" ]]

printf '1\t%s\tm1\n2\t%s\tm2\n' "$lost" "$reviewed" > "$BC/open.txt"
printf 'm1\t%s\t1\t1\tstatements/a.lean\t1\nm2\t%s\t2\t1\tstatements/b.lean\t1\n' "$lost" "$reviewed" > "$BC/meta.tsv"
sed '/^case "$CMD" in/,$d' "$repo/tools/batch_check.sh" > "$scratch/shard.sh"
source "$scratch/shard.sh"
declare -A LANE_ITEM=()
[[ $(pick 2) = "1 $lost m1" ]]
mkdir "$BC/result"
echo '{"verdict":"rejected","reason":"fixture rejection"}' > "$BC/result/verdict.json"
record "$BC/result" 1 m1 "$lost"
jq -e --arg head "$lost" '.pr == 1 and .head == $head and .rechecked and .verdict == "rejected"' "$BC/verdicts.jsonl" >/dev/null
[[ -z $(pick 2) ]]
echo 'Only the lost decision was checked again, and the new receipt drained it.'

# The discovery step fetches only unseen, eligible merge refs. A different
# revision of the same PR and an undelivered batch receipt still need review.
(
  mkdir -p "$scratch/offline"
  printf '#!/bin/sh\nexit 0\n' > "$scratch/offline/git"
  chmod +x "$scratch/offline/git"; export PATH="$scratch/offline:$PATH"
  : > "$BC/meta.tsv"
  printf '1 %s m1\n2 %s m2\n2 %s m3\n3 %s m4\n4 %s m5\n' \
    "$lost" "$reviewed" "$lost" "$queued" "$lost" > "$BC/open.txt"
  printf '3\t%s\twhen\n' "$queued" > "$BC/rej.tsv"
  printf 'm5\t%s\t1\t1\tstatements/seen.lean\t1\n' "$lost" > "$BC/meta.tsv"
  describe
  printf '1 %s m1\n2 %s m3\n' "$lost" "$lost" > "$BC/expected"
  cmp "$BC/expected" "$BC/new.txt"
  mv "$BC/reviewed.tsv" "$BC/saved-reviewed"
  describe
  printf '1 %s m1\n2 %s m2\n2 %s m3\n' "$lost" "$reviewed" "$lost" > "$BC/expected"
  cmp "$BC/expected" "$BC/new.txt"
)
