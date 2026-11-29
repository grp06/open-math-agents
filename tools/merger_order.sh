# Reserve the queue position before starting the worker. The open descriptor is
# inherited by the worker and closed by the dispatcher just after launch.
reserve_merger_turn() {
  ORDER_SEQ=$((ORDER_SEQ + 1))
  printf -v OMA_ORDER_TICKET '%s/%012d.lock' "$ORDER_DIR" "$ORDER_SEQ"
  exec {ORDER_FD}>"$OMA_ORDER_TICKET" && flock -x "$ORDER_FD"
}
ordered_verdict() {
  export OMA_ORDER_TICKET
  trap 'rm -f -- "$OMA_ORDER_TICKET.path" "$OMA_ORDER_TICKET"' EXIT
  verdict "$@"
}
