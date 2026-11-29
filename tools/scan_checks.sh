# Read-only recovery of completed check-proof runs for the trusted dispatcher.
scan_window() {
  # GitHub will paginate only the first 1,000 matches for a filtered Actions query.
  # Reuse the first page for usual traffic; split busy windows before emitting rows.
  local lo=$1 hi=$2 mid query first count page
  [ ! -e "$ROOT/budget_low" ] || return 1
  query="repos/$REPO/actions/workflows/check-proof.yml/runs?status=completed&per_page=100&created=$(iso "$lo")..$(iso "$hi")"
  first=$(gh api "$query" --jq "(.total_count | tostring), (.workflow_runs[] | select(.conclusion != \"cancelled\") | $JQ_RUN)") || return 1
  count=${first%%$'\n'*}
  [[ $count =~ ^[0-9]+$ ]] || return 1
  if (( count > 1000 )); then
    if (( lo == hi )); then
      echo "merger: cannot fully list $count checks created in one second ($(iso "$lo"))" >&2
      return 1
    fi
    mid=$((lo + (hi - lo) / 2))
    scan_window "$lo" "$mid" && scan_window "$((mid + 1))" "$hi"
    return
  fi
  [[ "$first" != *$'\n'* ]] || printf '%s\n' "${first#*$'\n'}"
  for ((page=2; (page - 1) * 100 < count; page++)); do
    [ ! -e "$ROOT/budget_low" ] || return 1
    gh api "$query&page=$page" --jq ".workflow_runs[] | select(.conclusion != \"cancelled\") | $JQ_RUN" || return 1
  done
}
scan() {
  local NOW A B FLOOR; NOW=$(date -u +%s); FLOOR=$(( START - INITIAL_BACK ))
  A=$(( NOW - $1 )); [ "$A" -lt "$FLOOR" ] && A=$FLOOR
  for (( ; A < NOW; A += 1800 )); do
    B=$(( A + 1799 )); [ "$B" -ge "$NOW" ] && B=$((NOW - 1))
    scan_window "$A" "$B" || return 1
  done
}
