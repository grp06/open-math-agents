#!/usr/bin/env bash
# Exercise the production worker loop, including simultaneous unsuccessful checks.
set -euo pipefail
repo=$(cd "$(dirname "$0")/.." && pwd)
scratch=$(mktemp -d)
trap 'rm -rf "$scratch"' EXIT
export WS="$scratch/main" BC="$scratch/batch" CHECK_MEM=6G SHARD=7 LANES=2
export GITHUB_RUN_ID=123 GITHUB_RUN_ATTEMPT=1
mkdir -p "$WS/.github"
source <(sed '/^case "\$CMD" in/,$d' "$repo/tools/batch_check.sh")
git -C "$WS" init -q
printf '123 7 4102444800\n' > "$WS/.github/batch-extra-lane"
git -C "$WS" add .
git -C "$WS" -c user.name=test -c user.email=test@localhost commit -qm trial
read_extra_lane; [[ $EXTRA_UNTIL == 4102444800 ]]
for mismatch in 'GITHUB_RUN_ID=124' 'SHARD=8' 'GITHUB_RUN_ATTEMPT=2' 'LANES=3' 'CHECK_MEM=8G'; do
  ( export "$mismatch"; read_extra_lane; [[ $EXTRA_UNTIL == 0 ]] )
done
# Bound the resource probes without relying on the machine running this test.
awk() {
  if [[ ${2:-} == /proc/meminfo ]]; then command awk "$1" "$BC/memory"; else command awk "$@"; fi
}
df() { printf 'Filesystem 1024-blocks Used Available Capacity Mounted\nroot 9999999 100 %s 1%% /\n' "$disk_kib"; }
now=$(date +%s); LAST_MAIN=$now; disk_kib=5000000
printf 'MemTotal: 16000000 kB\nMemAvailable: 5000000 kB\n' > "$BC/memory"
declare -A LANE_PID=()
touch "$BC/cap.ok"
extra_lane_ready "$now"
blocked() { if extra_lane_ready "$1"; then echo "unexpected extra lane grant" >&2; return 1; fi; }
blocked "$(( now + 151 ))"
blocked "$EXTRA_UNTIL"
touch "$BC/cap.no"; blocked "$now"; rm "$BC/cap.no"
LANE_PID[1]=1; blocked "$now"; unset 'LANE_PID[1]'
disk_kib=1000; blocked "$now"; disk_kib=5000000
printf 'MemTotal: 16000000 kB\nMemAvailable: 1000 kB\n' > "$BC/memory"
blocked "$now"
printf 'MemTotal: 16000000 kB\nMemAvailable: 5000000 kB\n' > "$BC/memory"

git() { case "$3" in show) command git "$@" ;; fetch|checkout|ls-remote) return 0 ;; *) return 1 ;; esac; }
describe() { :; }
sleep() { command sleep 0.03; }
pick() { if (( $1 < 3 )); then printf '%d head%d merge%d\n' "$((1+$1))" "$1" "$1"; fi; }
prepare() { mkdir -p "$1"; echo "$2" > "$1/pr"; return 1; }
sandbox() {
  local pr; pr=$(cat "$1/pr")
  if [[ $1 == "$BC/w0" ]]; then
    [[ $CHECK_MEM == 6G && -z ${2:-} && $(busy) == 0 ]] || return 1
    printf '{"verdict":"accepted"}\n' > "$1/verdict.json"
    echo "$pr" >> "$BC/solo"
  else
    if [[ $1 == "$BC/w3" ]]; then
      [[ $CHECK_MEM == 2G && ${2:-} == require-cap ]] || return 1
    else
      [[ $CHECK_MEM == 6G ]] || return 1
    fi
    touch "$1/memory-capped" "$BC/started-$pr"
    for _ in {1..100}; do [[ -e "$BC/started-3" ]] && break; command sleep 0.03; done
    # The reason is outside the ordinary list of contention errors.
    printf '{"verdict":"rejected","reason":"simulated result"}\n' > "$1/verdict.json"
  fi
}
record() {
  jq -e '.verdict == "accepted"' "$1/verdict.json" >/dev/null || return 1
  echo "$2" >> "$BC/recorded"
  if [[ $(wc -l < "$BC/recorded") -eq 3 ]]; then touch "$BC/stop"; fi
}
BATCH_DEADLINE=$(( now + 15 ))
worker
printf '1\n2\n3\n' > "$BC/expected"
for result in solo recorded; do sort "$BC/$result" | cmp - "$BC/expected"; done
echo "All three simultaneous results were retried alone and recorded exactly once."

(
  export SHARDS=64 BC="$scratch/statement-batch"
  mkdir -p "$BC"
  read_statement_setup; [[ $STATEMENT_UNTIL == 0 ]]
  printf '123 7 4102444800\n' > "$WS/.github/batch-statement-setup"
  command git -C "$WS" add .github/batch-statement-setup
  command git -C "$WS" -c user.name=test -c user.email=test@localhost commit -qm 'Statement setup trial'
  read_statement_setup; [[ $STATEMENT_UNTIL == 4102444800 ]]
  for mismatch in 'GITHUB_RUN_ID=124' 'SHARD=8' 'GITHUB_RUN_ATTEMPT=2' 'SHARDS=32'; do
    ( export "$mismatch"; read_statement_setup; [[ $STATEMENT_UNTIL == 0 ]] )
  done
  touch "$BC/done.tsv"
  read_extra_lane() { EXTRA_UNTIL=0; }
  pick() { if (( $1 < 4 )); then printf '%d head%d merge%d\n' "$((1+$1))" "$1" "$1"; fi; }
  prepare() {
    rm -rf "$1"; mkdir "$1"
    echo "$2" > "$1/pr"
    case $2 in 1|2) echo statements/x.lean ;; 3) echo proofs/x.lean ;; 4) echo reductions/x.R1.lean ;; esac > "$1/file"
    return 1
  }
  sandbox() {
    local pr; pr=$(< "$1/pr")
    if [[ -f "$1/mathlib-statement" ]]; then
      echo "$pr" >> "$BC/trial"
      if [[ $pr == 2 ]]; then
        echo '{"verdict":"rejected","reason":"test rejection"}' > "$1/verdict.json"
        return 0
      fi
    elif [[ $1 == "$BC/w0" ]]; then
      echo "$pr" >> "$BC/ordinary-retries"
    fi
    echo '{"verdict":"accepted"}' > "$1/verdict.json"
  }
  record() {
    jq -e '.verdict == "accepted"' "$1/verdict.json" >/dev/null || return 1
    echo "$2" >> "$BC/recorded"
    if [[ $(wc -l < "$BC/recorded") -eq 4 ]]; then touch "$BC/stop"; fi
  }
  BATCH_DEADLINE=$(( $(date +%s) + 15 ))
  worker
  printf '1\n2\n' | diff - <(sort "$BC/trial")
  [[ $(cat "$BC/ordinary-retries") == 2 ]]
  printf '1\n2\n3\n4\n' | diff - <(sort "$BC/recorded")
)
