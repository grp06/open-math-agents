#!/usr/bin/env bash
# Worker setup, external checks and credits are supplied by the frozen cohort.
# The middle of the loop below is extracted verbatim from the candidate.
set -uo pipefail
ROOT=$PWD; SLOTS=$TRIAL_SLOTS; START=0; QI=0; LAST_QSAVE=0; declare -A SPID=()
selector="$ROOT/base/tools/merger_loop.sh"
sed -n '/^  # every free slot takes/,/^  sleep 1/{ /^  sleep 1/!p; }' "$selector" > dispatch
grep -q 'verdict "\$ID"' dispatch || exit 1
source "$ROOT/base/tools/merger_order.sh"; source "$ROOT/base/tools/merger_pick.sh"
ORDER_DIR=$(mktemp -d "$ROOT/merger-order.XXXXXXXX"); ORDER_ROWS="$ROOT/review-rows"
mkdir -p "$ORDER_ROWS" "$ROOT/spool"
ORDER_SEQ=0; ORDER_BROKEN=0; LAST_ORDER_RETRY=0
declare -A SLOT_HEADS=() SLOT_TICKET=() SLOT_ROW=() SLOT_FAST=()
if [[ "$TRIAL_MODE" = use ]]; then
  echo "use $(( $(date +%s) + 3600 ))" > "$ROOT/base/.github/merger-review-order"
fi
mapfile -t QL < queue.tsv
sync_slot() { :; }
verdict() {
  python3 -B "$ROOT/base/diagnostics/bench_dispatch.py" worker "$ROOT" "$(( $6 - 1 ))" "$1" "${8##*#}" "$2" || touch worker_failed
}
while (( QI < ${#QL[@]} )); do
  NOW=$(date +%s)
  source dispatch
  if [[ -e worker_failed ]]; then wait; exit 1; fi
  sleep 1
done
wait
[[ ! -e worker_failed ]]
