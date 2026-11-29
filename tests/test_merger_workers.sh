#!/usr/bin/env bash
# Exercise the production budget and admission paths without GitHub or a writer.
set -euo pipefail
repo=$(cd "$(dirname "$0")/.." && pwd)
ROOT=$(mktemp -d); export ROOT
trap 'touch "$ROOT/finish"; wait; rm -rf "$ROOT"' EXIT
mkdir -p "$ROOT/base/.github" "$ROOT/done" "$ROOT/review-rows"
cd "$ROOT"
touch queue.tsv verdicts.log
source "$repo/tools/merger_workers.sh"
source "$repo/tools/merger_order.sh"
source "$repo/tools/merger_pick.sh"
sed -n '/^budget() {/,/^}/p' "$repo/tools/merger_loop.sh" > budget.sh
source budget.sh
sed -n '/^  # every free slot takes/,/^  sleep 1/{ /^  sleep 1/!p; }' "$repo/tools/merger_loop.sh" > admit.sh
grep -q 'can_admit_review_slot' admit.sh
control="$ROOT/base/.github/merger-workers"
SLOTS=2; MAXS=12; SZ=100; NOW=$(date +%s); expiry=$(( NOW + 300 ))
review_worker_target "$NOW"
[[ "$TARGET_SLOTS" = 2 ]]
for config in 'use 49' 'use 00' 'use 12 extra' 'other 12'; do
  echo "$config $expiry" > "$control"; review_worker_target "$NOW"; [[ "$TARGET_SLOTS" = 2 ]]
done
echo "use 40 $expiry" > "$control"
review_worker_target "$NOW"; [[ "$TARGET_SLOTS" = 12 ]]
review_worker_target "$expiry"; [[ "$TARGET_SLOTS" = 2 ]]

# A comparable sample can grant extra capacity. Unknown, low and excessively
# different readings cannot grant it, even when the control file is valid.
OMA_TOKEN_FILE=none
gh() {
  [[ "${MOCK_DOWN:-0}" = 0 ]] || return 1
  if [[ "${!#}" = .resources.core.limit ]]; then echo 15000; else echo "$rem_value $reset_value 9000 $reset_value"; fi
}
nap() { :; }
rem_value=13995; reset_value=$(( NOW + 3600 ))
sample() {
  PREV_T=$(( $(date +%s) - 15 )); PREV_RESET=$reset_value; PREV_REM=$1; unset BURN_AVG
  budget
}
echo 2 > busy
sample 14000; [[ $(cat slots_cap) = 12 ]]
MOCK_DOWN=1; sample 14000; [[ $(cat slots_cap) = 2 ]]; MOCK_DOWN=0
sample 14994; [[ $(cat slots_cap) = 2 ]]
rem_value=650; sample 850; [[ $(cat slots_cap) = 2 ]]
rem_value=13995; sample 14000; [[ $(cat slots_cap) = 12 ]]
review_worker_target "$NOW"; RUNNING_REVIEWS=2
echo "$(( NOW - 1 ))" > extra_slots_until
if can_admit_review_slot 3; then exit 1; fi
echo "$expiry" > extra_slots_until
if can_admit_review_slot 3; then exit 1; fi
OMA_ORDER_MODE=use; ORDER_END=$(( NOW - 1 ))
if can_admit_review_slot 3; then exit 1; fi
ORDER_END=$expiry; can_admit_review_slot 3
NEW_CHECKOUT=0
df() { printf 'heading\nvolume 1 2 %s 4 /\n' "$FREE"; }
FREE=3100
if can_prepare_review_slot 3; then exit 1; fi
FREE=5000; can_prepare_review_slot 3
if can_prepare_review_slot 4; then exit 1; fi
unset -f df

# Run the actual dispatch loop with ordinary workers held open on a local signal.
declare -A SPID=() SLOT_TICKET=() SLOT_HEADS=() SLOT_ROW=() SLOT_FAST=()
ORDER_DIR="$ROOT/order"; mkdir -p "$ORDER_DIR"
echo "use $expiry" > "$ROOT/base/.github/merger-review-order"
ORDER_SEQ=0; ORDER_ROWS="$ROOT/review-rows"; ORDER_BROKEN=0; LAST_ORDER_RETRY=$NOW
QI=0; LAST_QSAVE=$NOW; START=0; QL=()
for (( n=1; n<=25; n++ )); do
  printf -v row '%s\t%040d\t1\turl\t2026-01-01T00:00:00Z\tsuccess\tcheck-proof #%s\t' "$n" "$n" "$n"
  QL+=("$row")
done
sync_slot() { [[ ${SYNC_FAIL:-0} = 0 ]] && mkdir -p "$ROOT/base_$1"; }
verdict() { while [[ ! -e "$ROOT/finish" ]]; do sleep .05; done; }
step() { NOW=$(date +%s); source ./admit.sh || return $?; }
touch budget_low; step; [[ "$QI" = 0 ]]; rm budget_low
SYNC_FAIL=1; step; [[ "$QI" = 0 && ! -e done/1.1 ]]; SYNC_FAIL=0
step; [[ "$QI" = 3 && "$BUSY" = 3 ]]
step; [[ "$QI" = 4 && "$BUSY" = 4 ]]
# No admissions while high slots drain after an expiry, even if low slots are vacant.
echo "use 40 $(( NOW - 1 ))" > "$control"
kill "${SPID[1]}" "${SPID[2]}"
wait "${SPID[1]}" || true; wait "${SPID[2]}" || true
step; [[ "$QI" = 4 && "$BUSY" = 2 ]]
touch finish; wait
step; [[ "$QI" = 6 ]]
echo 'Timed worker capacity, disk limit, budget pause, expiry, and checkout retry passed.'
