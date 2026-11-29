#!/usr/bin/env bash
# Exercise the merger's actual scan function with a bounded fake Actions API.
set -euo pipefail
ROOT=$(mktemp -d); trap 'rm -rf "$ROOT"' EXIT
repo=$(cd "$(dirname "$0")/.." && pwd)
source "$repo/tools/scan_checks.sh"
iso() { echo "$1"; }
REPO=owner/name
JQ_RUN='[.id, .head_sha, .run_attempt, .html_url, .updated_at, (.conclusion // ""), .display_title] | @tsv'
gh() {
  local query=$2 filter=$4
  echo "$query" >> "$ROOT/calls"
  [[ "$query" =~ created=([0-9]+)\.\.([0-9]+) ]]
  local lo=${BASH_REMATCH[1]} hi=${BASH_REMATCH[2]} page=1
  if [[ "$query" =~ page=([0-9]+)$ ]]; then page=${BASH_REMATCH[1]}; fi
  if [[ ${FAIL_PAGE:-0} == "$page" ]]; then return 1; fi
  jq -nr --argjson lo "$lo" --argjson hi "$hi" --argjson page "$page" \
    '{total_count: ($hi-$lo+1), workflow_runs: [range($lo+100*($page-1); ([$lo+100*$page, $hi+1] | min)) |
      {id: ., head_sha: "head", run_attempt: 1, html_url: "link", updated_at: "when",
       conclusion: (if .%7==0 then "cancelled" else "success" end), display_title: "check-proof #1"}]} | '"$filter"
}
scan_window 1 1400 > "$ROOT/out"
awk -F '\t' '{if (NF!=7 || $1%7==0 || seen[$1]++) exit 1} END{if(NR!=1200)exit 1}' "$ROOT/out"
[[ $(wc -l < "$ROOT/calls") -eq 15 ]]
: > "$ROOT/calls"; scan_window 1 1000 > "$ROOT/out"
[[ $(wc -l < "$ROOT/calls") -eq 10 ]]
if FAIL_PAGE=2 scan_window 1 300 > "$ROOT/out"; then exit 1; fi
[[ $(wc -l < "$ROOT/out") -eq 86 ]]
touch "$ROOT/budget_low"; : > "$ROOT/calls"
if scan_window 1 50; then exit 1; fi
[[ ! -s "$ROOT/calls" ]]
echo 'Recovered every non-cancelled run across page and time boundaries; observed API errors and the budget pause.'
