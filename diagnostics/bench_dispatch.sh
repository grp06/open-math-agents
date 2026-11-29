#!/usr/bin/env bash
# Worker setup, external checks and credits are supplied by the frozen cohort.
# The middle of the loop below is extracted verbatim from the candidate.
set -uo pipefail
ROOT=$PWD; SLOTS=32; START=0; QI=0; LAST_QSAVE=0; declare -A SPID=()
export OMA_SERIALIZE_GREEN_HEADS=$1
selector="$ROOT/base/tools/merger_loop.sh"
sed -n '/^SERIAL_GREEN=0$/,/^fi$/p' "$selector" > startup
sed -n '/^  # every free slot takes/,/^  sleep 1/{ /^  sleep 1/!p; }' "$selector" > dispatch
grep -q 'verdict "\$ID"' dispatch || exit 1
source startup; [[ $SERIAL_GREEN == "$1" ]] || exit 1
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
