#!/usr/bin/env bash
set -euo pipefail
ROOT="$GITHUB_WORKSPACE"; export ROOT
source "$ROOT/control/workers.sh"
source "$ROOT/control/sync.sh"
declare -A SYNCED=() SYNCED_AT=() SYNC_RETRY=() SYNC_PIDS=() SYNC_REVS=()
COLD_SYNC=""; SLOTS=4; SZ=$(du -sm "$ROOT/base" | cut -f1); NEW_CHECKOUT=0
TOOLS_REV=$(git -C "$ROOT/base" rev-parse 'HEAD:tools')
declare -A observed=()
start=$(date +%s%N); end=$(( SECONDS + 120 )); highest=0
while (( ${#observed[@]} < 4 && SECONDS < end )); do
  NOW=$(date +%s); finish_slot_sync
  for i in 1 2 3 4; do
    if ready_review_slot "$i" && [[ -z ${observed[$i]:-} ]]; then
      observed[$i]=$(date +%s%N)
      printf '%s %s\n' "$i" "$(( (observed[$i] - start) / 1000000 ))" >> "$ROOT/timing.txt"
    fi
    if (( ${#SYNC_PIDS[@]} > highest )); then highest=${#SYNC_PIDS[@]}; fi
  done
  (( ${#observed[@]} >= 4 )) || sleep 1
done
finish_slot_sync wait
[[ ${#observed[@]} = 4 && $highest = "$COPY_WORKERS" ]]
