#!/usr/bin/env bash
# Focused regression checks using the production selector and checkpoint representation.
set -eu -o pipefail
source "$(dirname "$0")/../tools/merger_pick.sh"
SLOTS=3
SHA_A=aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
SHA_B=bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb
row() { printf '%s\t%s\t1\turl\t2026-11-28\t%s\t%s\t%s' "$1" "$2" "$3" "$4" "${5:-}"; }
check=$(row 1101 "$SHA_A" success 'check-proof #10')
batch=$(row b10-aaaaaaaaaaaa "$SHA_A" success 'batch #10' batch)
revised=$(row 1102 "$SHA_B" success 'check-proof #10')
other=$(row 1111 "$SHA_A" success 'check-proof #11')
bad=$(row 1103 "$SHA_A" failure 'check-proof #10')
retry=$(row 1104 "$SHA_A" success 'check-proof #10' remerge)
legacy=$(row 1105 "$SHA_A" success 'legacy title')
wrong_batch=$(row b10-bbbbbbbbbbbb "$SHA_A" success 'batch #10' batch)
unknown=$(row 1107 "$SHA_A" success 'check-proof #10' unknown)

expect() {
  pick_merger_row || { echo 'no eligible row' >&2; exit 1; }
  [[ ${QL[QI]} == "$1" && $PICKED_HEAD == "$2" ]] || { echo "wrong dispatch: ${QL[QI]}" >&2; exit 1; }
  QI=$((QI+1))
}
checkpoint() { printf '%s\n' "${QL[@]:$QI}"; }

# Two checkers for the same revision, then a newer revision and another PR with the same SHA.
QL=("$check" "$batch" "$revised" "$other"); QI=0; SLOT_HEADS=("")
expect "$check" "10.$SHA_A"; SLOT_HEADS[1]=$PICKED_HEAD
expect "$revised" "10.$SHA_B"; SLOT_HEADS[2]=$PICKED_HEAD
expect "$other" "11.$SHA_A"
[[ $(checkpoint) == "$batch" ]]
if pick_merger_row; then exit 1; fi
[[ $(checkpoint) == "$batch" ]]
# A failed worker makes its backup eligible through the original verdict path.
unset 'SLOT_HEADS[1]'
expect "$batch" "10.$SHA_A"

# A handover leaves both deferred rows in filing order with all metadata intact.
QL=("$batch" "$other" "$revised"); QI=0; SLOT_HEADS=("" "10.$SHA_A" "11.$SHA_A")
expect "$revised" "10.$SHA_B"
saved=$(checkpoint)
[[ $saved == "$(printf '%s\n' "$batch" "$other")" ]]
QL=(); while IFS= read -r line; do QL+=("$line"); done <<< "$saved"
QI=0; SLOT_HEADS=("")
expect "$batch" "10.$SHA_A"; expect "$other" "11.$SHA_A"

# Failures, explicit retries, legacy or malformed metadata keep their original dispatch order.
QL=("$batch" "$bad" "$retry" "$legacy" "$wrong_batch" "$unknown"); QI=0; SLOT_HEADS=("" "10.$SHA_A")
for item in "$bad" "$retry" "$legacy" "$wrong_batch" "$unknown"; do expect "$item" ""; done
[[ $(checkpoint) == "$batch" ]]
echo 'Passed merger queue selection, fallback and checkpoint checks.'
