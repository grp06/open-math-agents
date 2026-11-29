#!/usr/bin/env bash
# Run the candidate's actual dispatch and checkpoint block in a private temp dir.
# Simulated verdicts hold a worker until the test releases it; no remote or credentials.
set -eu -o pipefail
repo=$PWD
scratch=$(mktemp -d)
trap 'rm -rf "$scratch"' EXIT
sed -n '/^  # every free slot takes/,/^  sleep 1/{ /^  sleep 1/!p; }' tools/merger_loop.sh > "$scratch/dispatch"
grep -q 'verdict "\$ID"' "$scratch/dispatch"
grep -q 'mv queue.tmp queue.tsv' "$scratch/dispatch"
sed -n '/^SERIAL_GREEN=0$/,/^fi$/p' tools/merger_loop.sh > "$scratch/startup"
grep -q 'source .*merger_pick' "$scratch/startup"

scenario() (
  local flag=$1 first_result=$2
  mkdir "$scratch/$flag-$first_result"; cd "$scratch/$flag-$first_result"
  ROOT=$PWD
  mkdir done; ln -s "$repo" base
  OMA_SERIALIZE_GREEN_HEADS=$flag
  source "$scratch/startup"
  [[ $SERIAL_GREEN == "$flag" ]]
  SLOTS=2; START=0; NOW=100; LAST_QSAVE=0; QI=0; declare -A SPID=()
  A=aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
  B=bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb
  make_row() { printf '%s\t%s\t1\tu\t2026-11-28\tsuccess\t%s\t%s' "$1" "$2" "$3" "${4:-}"; }
  leader=$(make_row 100 "$A" 'check-proof #10')
  backup=$(make_row b10-aaaaaaaaaaaa "$A" 'batch #10' batch)
  other=$(make_row 101 "$B" 'check-proof #11')
  QL=("$leader" "$backup" "$other")
  sync_slot() { :; }
  verdict() {
    local run=$1 sha=$2
    if [[ -e done/pr.$sha ]]; then touch skipped.$run; return 0; fi
    touch started.$run
    for _ in {1..1000}; do [[ -f release.$run ]] && break; sleep 0.01; done
    [[ -f release.$run ]] || exit 1
    if [[ $run == 100 && $first_result == failed ]]; then return 0; fi
    touch "done/pr.$sha" "new.$run"
  }
  await_file() {
    for _ in {1..300}; do [[ -e $1 ]] && return 0; sleep 0.01; done
    echo "missing $1" >&2; exit 1
  }
  settled() {
    local pid
    for pid in "${SPID[@]}"; do
      [[ -n $pid ]] || continue
      for _ in {1..1000}; do kill -0 "$pid" 2>/dev/null || break; sleep 0.01; done
      if kill -0 "$pid" 2>/dev/null; then echo "worker still active" >&2; return 1; fi
    done
  }
  step() { NOW=$((NOW+31)); source "$scratch/dispatch"; }
  touch budget_low
  step
  [[ $QI == 0 && $(wc -l < queue.tsv) == 3 ]]
  rm budget_low
  echo 1 > slots_cap
  step; await_file started.100
  [[ ! -e started.101 && ! -e done/b10-aaaaaaaaaaaa.1 ]]
  echo 2 > slots_cap
  step
  if [[ $flag == 1 ]]; then
    await_file started.101
    [[ ! -e done/b10-aaaaaaaaaaaa.1 && $(cat queue.tsv) == "$backup" ]]
  else
    await_file started.b10-aaaaaaaaaaaa
    [[ ! -e started.101 && $(cat queue.tsv) == "$other" ]]
  fi
  touch release.100 release.101 release.b10-aaaaaaaaaaaa
  settled
  step; settled
  step; settled
  [[ $QI == 3 && ! -s queue.tsv && -e new.101 ]]
  if [[ $flag == 1 && $first_result == ok ]]; then
    [[ -e skipped.b10-aaaaaaaaaaaa && ! -e started.b10-aaaaaaaaaaaa ]]
  else
    [[ -e new.b10-aaaaaaaaaaaa ]]
  fi
  echo "dispatch=$flag first=$first_result passed"
)
scenario 0 ok
scenario 1 ok
scenario 1 failed
