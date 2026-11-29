# Select one queue row without dispatching a second green check for a busy PR revision.
# QL[QI:] stays checkpointable. Only the selected row advances past the cursor.
pick_merger_row() {
  local pos index row id sha attempt url updated conclusion title mode number active
  local limit=$(( QI + 2 * SLOTS + 1 ))
  for ((pos=QI; pos<${#QL[@]} && pos<limit; pos++)); do
    IFS=$'\t' read -r id sha attempt url updated conclusion title mode <<< "${QL[pos]}"
    PICKED_HEAD=""
    if [[ $conclusion == success && $sha =~ ^[a-f0-9]{40}$ ]]; then
      if [[ -z $mode && $id =~ ^[0-9]+$ && $title =~ ^check-proof\ \#([0-9]+)$ ]]; then
        PICKED_HEAD="${BASH_REMATCH[1]}.$sha"
      elif [[ $mode == batch && $title =~ ^batch\ \#([0-9]+)$ ]]; then
        number=${BASH_REMATCH[1]}
        if [[ $id == "b$number-${sha:0:12}" || $id =~ ^b$number-${sha:0:12}-r[0-9]+$ ]]; then
          PICKED_HEAD="$number.$sha"
        fi
      fi
    fi
    if [[ -n $PICKED_HEAD ]]; then
      for active in "${SLOT_HEADS[@]}"; do
        [[ $active == "$PICKED_HEAD" ]] && continue 2
      done
    fi
    # Move the selected item to the cursor. Deferred items retain their order,
    # their run IDs and their original completion markers (if any).
    row=${QL[pos]}
    for ((index=pos; index>QI; index--)); do QL[index]=${QL[index-1]}; done
    QL[QI]=$row
    return 0
  done
  return 1
}
