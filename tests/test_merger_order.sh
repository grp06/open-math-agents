#!/usr/bin/env bash
# An unknown predecessor holds both candidates. Once it publishes its path, an
# unrelated writer can proceed. If it dies the kernel releases the lease.
set -eu -o pipefail
root=$(cd "$(dirname "$0")/.." && pwd)
source "$root/tools/merger_order.sh"
ORDER_DIR=$(mktemp -d); ORDER_SEQ=0
trap 'rm -rf "$ORDER_DIR"' EXIT
reserve_merger_turn
first=$OMA_ORDER_TICKET
verdict() { read -r _ < "$ORDER_DIR/release"; }
mkfifo "$ORDER_DIR/release"
ordered_verdict & owner=$!
exec {ORDER_FD}>&-
reserve_merger_turn
second=$OMA_ORDER_TICKET
wait_for_turn() { python3 -I "$root/tools/wait_merger_turn.py" "$second" "$1"; }
wait_for_turn proofs/other.lean & independent=$!
wait_for_turn proofs/one.lean & competing=$!
sleep 0.3
kill -0 "$independent"; kill -0 "$competing"
printf 'proofs/one.lean\n' > "$first.path.tmp"; mv "$first.path.tmp" "$first.path"
await_exit() {
  for _ in {1..60}; do if ! kill -0 "$1" 2>/dev/null; then wait "$1"; return; fi; sleep 0.1; done
  return 1
}
await_exit "$independent"
kill -0 "$competing"
kill -KILL "$owner"; wait "$owner" 2>/dev/null || true
await_exit "$competing"
exec {ORDER_FD}>&-
echo 'Verified path discovery, unrelated progress, and recovery after a killed worker.'
