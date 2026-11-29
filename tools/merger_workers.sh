# The ordinary capacity comes from the existing runner and disk settings. The
# trusted control file can temporarily request more workers on the same runner.
review_worker_target() {
  TARGET_SLOTS=$SLOTS; TRIAL_END=0
  local mode="" count="" expiry="" extra=""
  local control="$ROOT/base/.github/merger-workers"
  [[ -r "$control" ]] || return 0
  read -r mode count expiry extra < "$control" || return 0
  [[ "$mode" == use && -z "$extra" && "$count" =~ ^[1-9][0-9]$ && "$expiry" =~ ^[1-9][0-9]{9}$ ]] || return 0
  if (( $1 < expiry && count > SLOTS && count <= 48 )); then
    TRIAL_END=$expiry
    TARGET_SLOTS=$(( count < MAXS ? count : MAXS ))
  fi
}

# A lower cap stops new admissions immediately. Older workers in higher-numbered
# slots still hold their leases and finish their verdict, publication and credit.
running_reviews() {
  RUNNING_REVIEWS=0
  local pid
  for pid in "${SPID[@]}"; do
    if [[ -n "$pid" ]] && kill -0 "$pid" 2>/dev/null; then RUNNING_REVIEWS=$(( RUNNING_REVIEWS + 1 )); fi
  done
}

can_admit_review_slot() {
  local slot=$1 cap=$SLOTS grant=0 now
  [[ ! -e "$ROOT/budget_low" ]] && (( slot <= TARGET_SLOTS )) || return 1
  if [[ -s "$ROOT/slots_cap" ]]; then read -r cap < "$ROOT/slots_cap" || return 1; fi
  [[ "$cap" =~ ^[1-9][0-9]*$ ]] && (( RUNNING_REVIEWS < cap && RUNNING_REVIEWS < TARGET_SLOTS )) || return 1
  if (( slot <= SLOTS && RUNNING_REVIEWS < SLOTS )); then return 0; fi
  # Additional concurrency can change the first solver on competing files.
  # The same-path ordering trial must cover each additional admission.
  [[ ${OMA_ORDER_MODE:-off} = use ]] || return 1
  # A stopped poller cannot leave extra slots enabled on an old budget sample.
  [[ -s "$ROOT/extra_slots_until" ]] && read -r grant < "$ROOT/extra_slots_until" || return 1
  now=${EPOCHSECONDS:-$(date -u +%s)}
  [[ "$grant" =~ ^[1-9][0-9]{9}$ ]] && (( now < grant && now < TRIAL_END && now < ORDER_END ))
}

# Allocate at most one new checkout per pass. A long series of full copies in
# the dispatcher would prevent workers that already have a checkout getting work.
can_prepare_review_slot() {
  (( $1 > SLOTS )) && [[ ! -d "$ROOT/base_$1" ]] || return 0
  [[ "$NEW_CHECKOUT" = 0 ]] || return 1
  local free
  free=$(df -Pm "$ROOT" | awk 'NR == 2 {print $4}') || return 1
  [[ "$free" =~ ^[0-9]+$ ]] && (( free >= SZ + 3072 )) || return 1
  NEW_CHECKOUT=1
}
