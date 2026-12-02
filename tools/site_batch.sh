#!/usr/bin/env bash
# Submissions received by the site (phase 2; lib/submitcore.ts, app/api/queue): the batch job takes the next files from
# the site's queue (oldest receipt first, whole submissions), checks each one as it checks a batch's file (the one-file
# rules, the shortest-proof rule, the trusted lint and the Lean check in the sandbox: tools/batch_check.sh commit), keeps
# the same filing order (an earlier open pull request or batch from another author goes first, by when it was opened
# against when the file was received; between receipts, receipt order), and lands the accepted files in ONE commit on
# main ("[site] N files", a Receipt: and a Submitted-by: line for each). Then it tells the site each file's outcome and
# credits each author under the receipt's link (/r/<seq>), the same 48-hour hold applying (a proof of a statement that
# reached main less than 48 hours earlier, by any path, is credited once the statement is 48 hours old and unflagged).
# Claims require the live site and .github/site-batch-enforce-order set to on on main.
#   site_batch.sh           one claim: check, land, report, credit
#   site_batch.sh --sweep   credit still owed (refused, held and now due, or withheld by a review flag)
#   site_batch.sh --audit-filing-order   read one public /api/receipts page on stdin and log would-hold decisions
# Needs: REPO, WS (the batch job's checkout of main, with history; this script moves its HEAD), BC (work dir), GH_TOKEN
# (the push), a GitHub OIDC token (GitHub Actions' id-token, or SITE_OIDC), and for the Lean check OMA_FC and ELAN_HOME
# (as tools/batch_pr.sh). Optional: OMA_SITE (https://lefttosolve.com), SITE_BATCH_MAX (files per claim, 100), LANES
# (2), HOLD_HOURS (48), ORDER_MARGIN (1800 s), CHECK (default tools/batch_check.sh), BATCH_PUSH_GAP/BATCH_PUSH_STAMP.
set -uo pipefail
ROOT=$(cd "$(dirname "$0")/.." && pwd)
source "$ROOT/tools/batch_lib.sh" || { echo "cannot load tools/batch_lib.sh" >&2; exit 1; }
REPO="${REPO:?}"; WS="${WS:?}"; BC="${BC:?}"
SITE="${OMA_SITE:-https://lefttosolve.com}"; LANES="${LANES:-2}"; HOLD_HOURS="${HOLD_HOURS:-48}"
CHECK="${CHECK:-$ROOT/tools/batch_check.sh}"
G=(git -C "$WS")
SUB_RE="^(proofs|reductions|statements)/[A-Za-z0-9_.'-]+\.lean$"
mkdir -p "$BC" || exit 1
log() { echo "$(date -u +%H:%M:%S) $*" >&2; }
die() { log "$1"; exit "${2:-1}"; }

# Input: receipt key, path, handle, filing time (UTC whole seconds), tab-separated.
# A successful listing covers the whole window unless it supplies queue.covered-before (exclusive UTC second).
# The mapper must write both sidecars, even when empty. Each contains one PR number per line.
batch_order() (
  snapshot=$(mktemp -d "$BC/order.XXXXXX") || return 1
  trap 'rm -rf -- "$snapshot"' EXIT
  queue="$snapshot/queue"; map="$snapshot/paths"; cutoff=""
  list_open_batches "$queue" && build_open_paths "$queue" "$map" || return 1
  [[ -r $map && -r $map.missing && -r $map.nohead ]] || return 1
  if [[ -e $queue.covered-before ]]; then
    cutoff=$(cat "$queue.covered-before") && [[ -n $cutoff ]] || return 1
  fi
  LC_ALL=C awk -F'\t' -v cutoff="$cutoff" -v audit="${1:-0}" '
    function second(value) { return value ~ /^[0-9]{4}-[0-9]{2}-[0-9]{2}T[0-9]{2}:[0-9]{2}:[0-9]{2}Z$/ }
    function older(pr) { return author[pr] != tolower($3) && opened[pr] < $4 }
    BEGIN { if (cutoff != "" && !second(cutoff)) exit 1 }
    FILENAME == ARGV[1] {
      n = split($0, row, /[[:space:]]+/)
      pr = row[1]
      if (n != 3 || pr !~ /^[1-9][0-9]*$/ || pr in author || row[2] == "" || !second(row[3])) exit 1
      author[pr] = tolower(row[2]); opened[pr] = row[3]; listed++; next
    }
    FILENAME == ARGV[2] || FILENAME == ARGV[3] {
      pr = $0
      if (!(pr in author) || pr in unread || pr in nohead) exit 1
      if (FILENAME == ARGV[2]) { nohead[pr] = 1; headless++ }
      else { unread[pr] = 1; missing[++misses] = pr }
      next
    }
    FILENAME == ARGV[4] {
      pr = $2
      if ($1 == "" || !(pr in author) || pr in unread || pr in nohead) exit 1
      paths[$1, ++count[$1]] = pr; next
    }
    {
      if (NF != 4 || !second($4) || (cutoff != "" && $4 > cutoff)) { print $1 "\tunavailable"; next }
      blocker = ""
      for (i = 1; i <= count[$2]; i++) {
        pr = paths[$2, i]
        if (older(pr)) { blocker = pr; break }
      }
      if (blocker != "") { print $1 "\tmapped\t" blocker; next }
      for (i = 1; i <= misses; i++) {
        pr = missing[i]
        if (older(pr)) { print $1 "\tmissing\t" pr; break }
      }
    }
    END { if (audit) print "snapshot\t" (listed + 0) "\t" (misses + 0) "\t" (headless + 0) }
  ' "$queue" "$map.nohead" "$map.missing" "$map" -
)

batch_order_reason() {
  case $1 in
    mapped) printf 'an earlier open batch from another author (#%s) has this file: it goes first' "$2" ;;
    missing) printf 'an earlier open batch from another author (#%s) has unread paths (filing order)' "$2" ;;
    unavailable) printf 'open batch coverage is unavailable for this receipt (filing order)' ;;
  esac
}

if [[ ${1:-} == --audit-filing-order ]]; then
  # The public log includes shadow submissions that never entered the queue.
  page=$(jq -er -s '
    if length != 1 or (.[0].receipts | type) != "array" then error("expected one receipt page") else
      .[0].receipts | map(. as $r | (.line | split(" ")) as $f |
        if ($r.seq | type) != "number" or ($r.seq | tostring) != $f[1] or $f[0] != "r1" or ($f | length) != 10
        then error("invalid receipt line") else [$f[1], $f[4], $f[3], $f[2]] | @tsv end) | join("\n")
    end') || die "invalid receipt page for filing-order audit"
  [[ -n $page ]] || { log "filing-order audit: empty receipt page"; exit 0; }
  receipts=""; total=0
  while IFS=$'\t' read -r seq p handle received; do
    [[ $seq =~ ^[1-9][0-9]*$ && $p =~ $SUB_RE && $handle =~ ^[A-Za-z0-9][A-Za-z0-9-]*$ ]] || die "invalid receipt metadata for filing-order audit"
    at=$(date -u -d "$received" +%Y-%m-%dT%H:%M:%SZ 2>/dev/null) || die "invalid receipt filing time for filing-order audit"
    receipts+="$seq"$'\t'"$p"$'\t'"$handle"$'\t'"$at"$'\n'
    total=$(( total + 1 ))
  done <<< "$page"
  "${G[@]}" fetch -q --no-tags origin "+refs/heads/main:refs/batch/main" || die "cannot fetch main for filing-order audit" 4
  decisions=$(printf '%s' "$receipts" | batch_order 1) || die "filing-order audit: open batch coverage unavailable for $total receipts" 4
  mapped=0; missing=0; unavailable=0
  while IFS=$'\t' read -r seq kind pr nohead; do
    case $kind in
      mapped|missing) log "receipt $seq: would hold: $(batch_order_reason "$kind" "$pr")" ;;
      unavailable) log "receipt $seq: $(batch_order_reason "$kind" "")" ;;
    esac
    case $kind in
      mapped) mapped=$(( mapped + 1 )) ;;
      missing) missing=$(( missing + 1 )) ;;
      unavailable) unavailable=$(( unavailable + 1 )) ;;
    esac
    if [[ $seq == snapshot ]]; then log "open batches: $kind listed, $pr headed unread, $nohead no head"; fi
  done <<< "$decisions"
  log "filing-order audit: $total receipts; $mapped mapped holds, $missing unread-head holds, $unavailable coverage unavailable"
  exit 0
fi

# --- the site --------------------------------------------------------------------------------------------------------
live=$(curl -sS -m 20 "$SITE/api/queue" 2>/dev/null | jq -r '.live // false' 2>/dev/null) || live=false
[[ $live == true ]] || { log "the site is not live: nothing to take"; exit 0; }
token() {
  if [[ -n ${SITE_OIDC:-} ]]; then printf '%s' "$SITE_OIDC"; return; fi
  [[ -n ${ACTIONS_ID_TOKEN_REQUEST_URL:-} ]] || return 1
  curl -sS -m 30 -H "Authorization: bearer $ACTIONS_ID_TOKEN_REQUEST_TOKEN" "$ACTIONS_ID_TOKEN_REQUEST_URL&audience=lefttosolve.com" | jq -er '.value'
}
token > /dev/null || die "no OIDC token: the site would refuse the job"
# A fresh token for every call: GitHub's tokens last minutes, and a claim's checks can take an hour.
queue_api() {  # $1: a JSON object (the action and its fields); prints the answer; fails unless HTTP 200
  local body out code t oidc
  for t in 1 2 3; do
    oidc=$(token) || { sleep 5; continue; }
    body=$(jq -c --arg o "$oidc" '. + {oidc: $o}' <<< "$1") || return 1
    out=$(curl -sS -m 60 -o "$BC/api.out" -w '%{http_code}' -H 'Content-Type: application/json' --data-binary "$body" "$SITE/api/queue" 2>/dev/null) && code=$out || code=000
    [[ $code == 200 ]] && { cat "$BC/api.out"; return 0; }
    sleep $(( 5 * t ))
  done
  log "the site's queue answered HTTP $code: $(head -c 200 "$BC/api.out" 2>/dev/null)"; return 1
}
auth=()
[[ -n ${GH_TOKEN:-} ]] && auth=(-c "http.https://github.com/.extraheader=AUTHORIZATION: basic $(printf 'x-access-token:%s' "$GH_TOKEN" | base64 -w0)")
"${G[@]}" fetch -q --no-tags origin "+refs/heads/main:refs/batch/main" || die "cannot fetch main"

# --- credit (both modes) ---------------------------------------------------------------------------------------------
# held_due <landed commit> <path>: 0 and the due epoch when the file's statement (or reduction) reached main less than
# HOLD_HOURS before that commit (its own or earlier, any path); 1 when not held. Scans cached per commit.
held_due() {
  local c=$1 p=$2 f="$BC/added.$1" at pre root cand t due=0
  if [[ ! -f $f ]]; then
    at=$("${G[@]}" log -1 --format=%ct "$c") || return 2
    { "${G[@]}" diff --no-renames --name-only --diff-filter=A "$c^1" "$c" | awk -v t="$at" '{ print $0 "\t" t }' &&
      "${G[@]}" log --no-renames --first-parent --diff-merges=first-parent --diff-filter=A --name-only --format='@%ct' \
        --since="$(date -u -d "@$(( at - HOLD_HOURS * 3600 ))" +%Y-%m-%dT%H:%M:%SZ)" "$c^1" -- statements reductions |
        awk '/^@/ { t = substr($0, 2); next } NF { print $0 "\t" t }'
    } > "$f.tmp" && printf '%s\n' "$at" > "$f.at" && mv -f "$f.tmp" "$f" || { rm -f "$f.tmp"; return 2; }
  fi
  [[ $p == proofs/* || $p == reductions/* ]] || return 1
  at=$(cat "$f.at"); root=$(root_of "$(basename "$p" .lean)"); pre=$(prerequisite_of "$p") || pre=""
  for cand in "$pre" "statements/$root.lean"; do
    [[ -n $cand ]] || continue
    t=$(awk -F'\t' -v p="$cand" '$1 == p { print $2; exit }' "$f")
    if [[ $t =~ ^[0-9]+$ ]] && (( t + HOLD_HOURS * 3600 >= at && t + HOLD_HOURS * 3600 > due )); then due=$(( t + HOLD_HOURS * 3600 )); fi
  done
  (( due > 0 )) || return 1
  printf '%s\n' "$due"
}
# credit_one <seq> <path> <landed commit> <status: added|modified>: prints the credit state (ok | owed | held <due> |
# withheld) after sending the file's credit to the ledger when it is due and unflagged
credit_one() {
  local seq=$1 p=$2 c=$3 st=$4 due rc fr out
  due=$(held_due "$c" "$p"); rc=$?
  if (( rc == 2 )); then echo owed; return; fi   # the history could not be read: tried again by the sweep
  if (( rc == 0 )); then
    if (( $(date -u +%s) < due )); then echo "held $due"; return; fi
    flagged_on refs/batch/main "$(root_of "$(basename "$p" .lean)")"; fr=$?
    if (( fr == 0 )); then echo withheld; return; fi
    if (( fr == 2 )); then echo "held $(( $(date -u +%s) + 7200 ))"; return; fi   # the flags could not be read: later
  fi
  out=$(curl -sS -m 30 -H 'Content-Type: application/json' --data-binary \
    "$(jq -nc --arg o "$(token)" --argjson r "$seq" --arg c "$c" --arg s "$st" '{oidc: $o, receipt: $r, mergeSha: $c, status: $s}')" \
    "$SITE/api/verdict" 2>/dev/null) || out=""
  if jq -e '.ok == true' <<< "$out" > /dev/null 2>&1; then echo ok; else log "receipt $seq ($p): credit not recorded: ${out:0:160}"; echo owed; fi
}
credit_json() {  # stdin: "<seq> <state> [<due epoch>]" lines -> the credit action's results
  jq -Rsc 'split("\n") | map(select(length > 0) | split(" ")) |
    map({seq: (.[0] | tonumber), credit: .[1]} + (if .[2] then {due: (.[2] | tonumber | todate)} else {} end))'
}

if [[ ${1:-} == --sweep ]]; then
  ans=$(queue_api '{"action": "owed", "limit": 200}') || die "cannot read the credit still owed"
  : > "$BC/credits"
  while IFS=$'\t' read -r seq p c; do
    [[ $seq =~ ^[0-9]+$ && $c =~ ^[0-9a-f]{40}$ ]] || continue
    "${G[@]}" merge-base --is-ancestor "$c" refs/batch/main 2>/dev/null || { log "receipt $seq: $c is not on main"; continue; }
    st=added; "${G[@]}" cat-file -e "$c^1:$p" 2>/dev/null && st=modified
    printf '%s %s\n' "$seq" "$(credit_one "$seq" "$p" "$c" "$st")" >> "$BC/credits"
  done < <(jq -r '.files[] | [.seq, .path, .landedSha] | @tsv' <<< "$ans")
  [[ -s $BC/credits ]] || { log "no credit owed"; exit 0; }
  queue_api "$(jq -nc --argjson r "$(credit_json < "$BC/credits")" '{action: "credit", results: $r}')" > /dev/null ||
    die "could not record the credit states"
  log "credit sweep: $(awk '{ print $2 }' "$BC/credits" | sort | uniq -c | tr '\n' ' ')"
  exit 0
fi

# --- one claim -------------------------------------------------------------------------------------------------------
control=$(timeout 20 "${G[@]}" show refs/batch/main:.github/site-batch-enforce-order 2>/dev/null) || {
  log "site batch enforcement control unavailable: nothing to take"
  exit 0
}
[[ $control == on ]] || { log "site batch enforcement is off: nothing to take"; exit 0; }
CLAIM="c$(date -u +%Y%m%d%H%M%S)$RANDOM$RANDOM"
ans=$(queue_api "$(jq -nc --arg c "$CLAIM" --argjson n "${SITE_BATCH_MAX:-100}" '{action: "claim", claim: $c, n: $n}')") || die "cannot claim from the site's queue"
jq -e '.files | length > 0' <<< "$ans" > /dev/null || { log "the site's queue is empty"; exit 0; }
declare -a SEQ=() PATHS=() BLOB=() HANDLE=() AT=() AT_ISO=() AGENT=() MODEL=() KIND=() STATUS=() VERDICT=() REASON=() WAIT=() RETRY=()
# a blocker that may clear (an earlier pull request or batch, a review flag): the file waits and is tried again, for a
# week from when it was received; after that it is rejected (and can be sent again)
block() {  # $1 index, $2 reason, $3 seconds until it is tried again
  if (( $(date +%s) - AT[$1] > 7 * 86400 )); then VERDICT[$1]=rejected; REASON[$1]="$2 (waited a week)"
  else VERDICT[$1]=defer; REASON[$1]=$2; RETRY[$1]=$(( $(date +%s) + $3 )); fi
}
defer_batch_order() {  # missing evidence preserves the receipt even after a week
  VERDICT[$1]=defer; REASON[$1]=$2; RETRY[$1]=$(( $(date +%s) + 900 ))
}
N=0
while IFS= read -r row; do
  SEQ+=("$(jq -r .seq <<< "$row")"); PATHS+=("$(jq -r .path <<< "$row")"); HANDLE+=("$(jq -r .handle <<< "$row")")
  AT+=("$(date -u -d "$(jq -r .receivedAt <<< "$row")" +%s 2>/dev/null || echo 0)")
  AT_ISO+=("$(date -u -d "@${AT[N]}" +%Y-%m-%dT%H:%M:%SZ)")   # whole seconds, as GitHub's times
  AGENT+=("$(jq -r '.agent | gsub("[^ -~]"; "")' <<< "$row")"); MODEL+=("$(jq -r '.model | gsub("[^ -~]"; "")' <<< "$row")")
  b=$(jq -j .content <<< "$row" | "${G[@]}" hash-object -w --stdin) || b=""
  BLOB+=("$b"); KIND+=(""); STATUS+=(A); VERDICT+=(""); REASON+=("")
  if [[ $b != "$(jq -r .gitBlob <<< "$row")" ]]; then VERDICT[N]=rejected; REASON[N]="the content does not match its receipt"; fi
  N=$(( N + 1 ))
done < <(jq -c '.files[]' <<< "$ans")
log "claim $CLAIM: $N files (receipts ${SEQ[0]}..${SEQ[N-1]})"
START=$("${G[@]}" rev-parse refs/batch/main)
results() {  # the report: landed / rejected / fault for every file
  local i out=""
  for (( i = 0; i < N; i++ )); do
    if [[ -n ${LANDED_AT[$i]:-} ]]; then out+=$(jq -nc --argjson s "${SEQ[$i]}" --arg c "${LANDED_AT[$i]}" '{seq: $s, outcome: "landed", sha: $c}')
    elif [[ ${VERDICT[$i]} == defer ]]; then
      out+=$(jq -nc --argjson s "${SEQ[$i]}" --arg r "${REASON[$i]}" --arg t "$(date -u -d "@${RETRY[$i]:-$(( $(date +%s) + 7200 ))}" +%Y-%m-%dT%H:%M:%SZ)" '{seq: $s, outcome: "defer", reason: $r, retryAt: $t}')
    elif [[ ${VERDICT[$i]} == rejected ]]; then out+=$(jq -nc --argjson s "${SEQ[$i]}" --arg r "${REASON[$i]}" '{seq: $s, outcome: "rejected", reason: $r}')
    else out+=$(jq -nc --argjson s "${SEQ[$i]}" --arg r "${REASON[$i]:-not landed this time}" '{seq: $s, outcome: "fault", reason: $r}'); fi
    out+=$'\n'
  done
  jq -sc '.' <<< "$out"
}
report() {
  local ans
  ans=$(queue_api "$(jq -nc --arg c "$CLAIM" --argjson r "$(results)" '{action: "report", claim: $c, results: $r}')") ||
    die "could not report the outcomes (the claim returns to the queue in an hour; landed files are recognised on main by their Receipt line)"
  jq -e '[.results[] | select(.ok != true)] | length == 0' <<< "$ans" > /dev/null || log "some outcomes were not recorded: $(jq -c '[.results[] | select(.ok != true) | .seq]' <<< "$ans")"
}
declare -a LANDED_AT=()

# --- landed earlier (a report lost, or a lapsed claim's push): its commit on main names the receipt -------------------
# One scan of main since the oldest receipt of the claim; the commit must hold the receipt's bytes at its path. Its
# status (a new file, or a shorter proof replacing one) comes from that commit, whatever main holds there now.
oldest=$(printf '%s\n' "${AT[@]}" | sort -n | head -1)
"${G[@]}" log --first-parent --since="$(date -u -d "@$(( ${oldest:-0} - 3600 ))" +%Y-%m-%dT%H:%M:%SZ)" --format='@%H' -E --grep='^Receipt: [0-9]+ ' "$START" -- 2>/dev/null |
  while read -r line; do echo "$line"; done > "$BC/site-commits" || true
: > "$BC/landed-receipts"
while read -r line; do
  c=${line#@}
  "${G[@]}" log -1 --format=%B "$c" | sed -nE "s/^Receipt: ([0-9]+) ([^ ]+) .*/\1 \2 $c/p" >> "$BC/landed-receipts"
done < "$BC/site-commits"
for (( i = 0; i < N; i++ )); do
  [[ -z ${VERDICT[$i]} ]] || continue
  c=$(awk -v s="${SEQ[$i]}" -v p="${PATHS[$i]}" '$1 == s && $2 == p { print $3; exit }' "$BC/landed-receipts")
  [[ $c =~ ^[0-9a-f]{40}$ ]] || continue
  [[ $("${G[@]}" rev-parse -q --verify "$c:${PATHS[$i]}" 2>/dev/null) == "${BLOB[$i]}" ]] || continue
  LANDED_AT[$i]=$c; VERDICT[$i]=accepted; REASON[$i]="landed earlier"; KIND[$i]=${PATHS[$i]%%/*}
  STATUS[$i]=A; "${G[@]}" cat-file -e "$c^1:${PATHS[$i]}" 2>/dev/null && STATUS[$i]=M
done

# --- before the checks: on main already, the same path twice, filing order -------------------------------------------
for (( i = 0; i < N; i++ )); do
  [[ -z ${VERDICT[$i]} ]] || continue
  p=${PATHS[$i]}
  if [[ ! $p =~ $SUB_RE ]]; then VERDICT[$i]=rejected; REASON[$i]="not a submission path"; continue; fi
  KIND[$i]=${p%%/*}
  for (( j = 0; j < i; j++ )); do
    if [[ ${PATHS[$j]} == "$p" ]]; then VERDICT[$i]=rejected; REASON[$i]="an earlier receipt (${SEQ[$j]}) has this file"; continue 2; fi
  done
  if on=$("${G[@]}" rev-parse -q --verify "$START:$p" 2>/dev/null); then
    if [[ $on == "${BLOB[$i]}" ]]; then VERDICT[$i]=rejected; REASON[$i]="already on main"; continue; fi
    if [[ $p != proofs/* ]]; then VERDICT[$i]=rejected; REASON[$i]="already on main (a different version)"; continue; fi
    STATUS[$i]=M   # a shorter version of a proof on main: the checker applies the shortest-proof rule
  fi
done
# Filing order: an earlier open pull request or batch from another author, opened before this file was received, goes
# first. Batches: the map of every open batch's files; single pull requests: the site's list, which must be ORDER_MARGIN
# newer than the receipt (the claim only gives such receipts; checked again here). Unreadable: everything waits.
decisions=$(
  for (( i = 0; i < N; i++ )); do
    [[ -z ${VERDICT[$i]} ]] || continue
    printf '%s\t%s\t%s\t%s\n' "$i" "${PATHS[$i]}" "${HANDLE[$i]}" "${AT_ISO[$i]}"
  done | batch_order
) || {
  for (( i = 0; i < N; i++ )); do [[ -n ${VERDICT[$i]} ]] || defer_batch_order "$i" "the open batches could not be read (filing order)"; done
  report; die "cannot read the open batches (filing order): the claim's files return to the queue" 4
}
declare -A BATCH_KIND=() BATCH_PR=()
while IFS=$'\t' read -r i kind pr; do
  [[ -n $i ]] || continue
  BATCH_KIND[$i]=$kind; BATCH_PR[$i]=$pr
done <<< "$decisions"
: > "$BC/earliest.tsv"
for h in $(for (( i = 0; i < N; i++ )); do [[ -z ${VERDICT[$i]} ]] && printf '%s\n' "${HANDLE[$i]}"; done | sort -fu); do
  q=""
  for (( i = 0; i < N; i++ )); do
    [[ -z ${VERDICT[$i]} && ${HANDLE[$i],,} == "${h,,}" ]] || continue
    q="${q:+$q,}$(jq -rn --arg p "${PATHS[$i]}" '$p | @uri')"
  done
  json=$(curl -sS -m 30 --fail "$SITE/api/pending?view=earliest&paths=$q&by=$(jq -rn --arg a "$h" '$a | @uri')" 2>/dev/null) || json=""
  as_of=$(jq -r '.asOf // empty' <<< "$json" 2>/dev/null); [[ -n $as_of ]] && as_of=$(date -u -d "$as_of" +%s 2>/dev/null) || as_of=0
  # listedFrom (when the merger says when its listing began): every pull request opened before then is listed
  from=$(jq -r '.listedFrom // empty' <<< "$json" 2>/dev/null); [[ -n $from ]] && from=$(date -u -d "$from" +%s 2>/dev/null) || from=0
  (( from <= as_of )) || from=0   # never later than the list itself: else the margin decides
  for (( i = 0; i < N; i++ )); do
    [[ -z ${VERDICT[$i]} && ${HANDLE[$i],,} == "${h,,}" ]] || continue
    if (( from > 0 )); then ready=$(( from >= AT[i] )); else ready=$(( as_of >= AT[i] + ${ORDER_MARGIN:-1800} )); fi
    if (( AT[i] == 0 || ! ready )); then REASON[$i]="the list of open pull requests is not yet newer than this file (filing order)"; WAIT[$i]=1; continue; fi
    e=$(jq -r --arg p "${PATHS[$i]}" '.earliest[$p] // empty | "\(.pr) \(.since)"' <<< "$json")
    if [[ -n $e ]]; then
      e_pr=${e%% *}; e_since=$(date -u -d "${e#* }" +%s 2>/dev/null || echo 0)
      if (( e_since > 0 && e_since < AT[i] )); then
        block "$i" "an earlier open pull request from another author (#$e_pr) is waiting with this problem: it goes first" 7200; continue
      fi
    fi
    case ${BATCH_KIND[$i]:-} in
      mapped) block "$i" "$(batch_order_reason mapped "${BATCH_PR[$i]}")" 7200 ;;
      missing|unavailable) defer_batch_order "$i" "$(batch_order_reason "${BATCH_KIND[$i]}" "${BATCH_PR[$i]}")" ;;
    esac
  done
done

# a file whose statement or reduction in this claim waits, waits with it
for (( pass = 0; pass < 3; pass++ )); do
  for (( i = 0; i < N; i++ )); do
    [[ -z ${VERDICT[$i]} && -z ${WAIT[$i]:-} ]] || continue
    pre=$(prerequisite_of "${PATHS[$i]}") || continue
    for (( j = 0; j < N; j++ )); do
      if [[ ${PATHS[$j]} == "$pre" && ( ${VERDICT[$j]} == defer || -n ${WAIT[$j]:-} ) ]]; then
        VERDICT[$i]=defer; REASON[$i]="its $pre waits"; RETRY[$i]=${RETRY[$j]:-$(( $(date +%s) + 900 ))}
      fi
    done
  done
done

# --- checks, one phase per kind (as tools/batch_pr.sh) ---------------------------------------------------------------
with_files() {  # a tree of commit $1 plus the files whose indexes follow
  local base=$1; shift
  local idx tree
  idx=$(mktemp "$BC/index.XXXXXX") || return 1
  GIT_INDEX_FILE=$idx "${G[@]}" read-tree "$base" || { rm -f "$idx"; return 1; }
  for i in "$@"; do
    GIT_INDEX_FILE=$idx "${G[@]}" update-index --add --cacheinfo "100644,${BLOB[$i]},${PATHS[$i]}" || { rm -f "$idx"; return 1; }
  done
  tree=$(GIT_INDEX_FILE=$idx "${G[@]}" write-tree) || { rm -f "$idx"; return 1; }
  rm -f "$idx"; printf '%s\n' "$tree"
}
check_one() {  # $1 index, $2 phase tip; writes $BC/v.<index>.json
  local i=$1 tip=$2 tree commit out
  tree=$(with_files "$tip" "$i") &&
    commit=$("${G[@]}" -c user.name=batch -c user.email=batch@localhost commit-tree "$tree" -p "$tip" -m "site receipt ${SEQ[$i]}: ${PATHS[$i]}") ||
    { echo '{"verdict":"fault","reason":"could not build the check commit"}' > "$BC/v.$i.json"; return; }
  out=$(BC="$BC" WS="$WS" bash "$CHECK" commit "$BC/w.$i" "${SEQ[$i]}" "$commit" 2> "$BC/check.$i.log" | tail -n 1)
  [[ -n $out ]] || out='{"verdict":"fault","reason":"the checker printed no verdict"}'
  printf '%s\n' "$out" > "$BC/v.$i.json"; rm -rf "$BC/w.$i"
}
TIP=$START
for kind in statements reductions proofs; do
  todo=()
  for (( i = 0; i < N; i++ )); do [[ ${KIND[$i]} == "$kind" && -z ${VERDICT[$i]} && -z ${WAIT[$i]:-} ]] && todo+=("$i"); done
  (( ${#todo[@]} )) || continue
  "${G[@]}" checkout -q -f --detach "$TIP" || die "cannot check out $TIP in $WS"
  log "$kind: ${#todo[@]} files on $TIP"
  running=0
  for i in "${todo[@]}"; do
    check_one "$i" "$TIP" &
    running=$(( running + 1 )); if (( running >= LANES )); then wait -n; running=$(( running - 1 )); fi
  done
  wait
  for i in "${todo[@]}"; do   # a fault or a resource failure may come from sharing the runner: once more, alone
    if jq -e '.verdict == "fault" or ((.reason // "") | test("timed? ?out|time limit|memory|resources|killed"; "i"))' "$BC/v.$i.json" >/dev/null 2>&1; then
      log "${PATHS[$i]}: again, alone"; check_one "$i" "$TIP"
    fi
  done
  accepted=()
  for i in "${todo[@]}"; do
    VERDICT[$i]=$(jq -r '.verdict // "fault"' "$BC/v.$i.json" 2>/dev/null || echo fault)
    REASON[$i]=$(jq -r '.reason // ""' "$BC/v.$i.json" 2>/dev/null | tr '\n' ' ' | sed 's/ *$//' | cut -c1-300)
    [[ ${VERDICT[$i]} == accepted ]] && accepted+=("$i")
    log "${PATHS[$i]} (receipt ${SEQ[$i]}): ${VERDICT[$i]} ${REASON[$i]}"
  done
  if (( ${#accepted[@]} )); then
    tree=$(with_files "$TIP" "${accepted[@]}") &&
      TIP=$("${G[@]}" -c user.name=batch -c user.email=batch@localhost commit-tree "$tree" -p "$TIP" -m "site claim: $kind") || die "cannot build the $kind phase"
  fi
  queue_api "$(jq -nc --arg c "$CLAIM" '{action: "renew", claim: $c}')" > /dev/null || true   # the lease, kept
done

# --- land the accepted files (as tools/batch_pr.sh: in phase order, on main as it is at the push) ---------------------
index_of() { local q=$1 j; for (( j = 0; j < N; j++ )); do [[ ${PATHS[$j]} == "$q" ]] && { echo "$j"; return 0; }; done; return 1; }
declare -A LAND=()
plan() {  # $1 main as fetched: LANDED (indexes), or FLAGS_UNKNOWN=1
  local live=$1 changed kind i p pre fr
  changed=$("${G[@]}" diff --name-only "$START" "$live"); LANDED=(); LAND=(); FLAGS_UNKNOWN=0
  # recovered (landed by an earlier run): counts as landed for its proofs while main still holds it, unchanged since START
  for (( i = 0; i < N; i++ )); do
    [[ -n ${LANDED_AT[$i]:-} ]] || continue
    if ! grep -qxF -- "${PATHS[$i]}" <<< "$changed" && "${G[@]}" cat-file -e "$live:${PATHS[$i]}" 2>/dev/null; then LAND[${PATHS[$i]}]=1; fi
  done
  for kind in statements reductions proofs; do
    for (( i = 0; i < N; i++ )); do
      [[ ${KIND[$i]} == "$kind" && ${VERDICT[$i]} == accepted && -z ${LANDED_AT[$i]:-} ]] || continue
      p=${PATHS[$i]}
      if grep -qxF -- "$p" <<< "$changed"; then VERDICT[$i]=rejected; REASON[$i]="landed on main from a pull request while this file was checked"; continue; fi
      if [[ $p == proofs/* && ${STATUS[$i]} == A ]]; then
        flagged_on "$live" "$(basename "$p" .lean)"; fr=$?
        if (( fr == 2 )); then FLAGS_UNKNOWN=1; LANDED=(); return 0; fi
        if (( fr == 0 )); then block "$i" "its statement is flagged in review" 7200; continue; fi
      fi
      if pre=$(prerequisite_of "$p"); then
        if [[ -n ${LAND[$pre]:-} ]]; then :
        elif j=$(index_of "$pre"); then
          if [[ ${VERDICT[$j]} == defer ]]; then block "$i" "its $pre waits" 7200; else VERDICT[$i]=rejected; REASON[$i]="its prerequisite $pre in this claim was not merged"; fi
          continue
        elif "${G[@]}" cat-file -e "$START:$pre" 2>/dev/null; then
          if grep -qxF -- "$pre" <<< "$changed" || ! "${G[@]}" cat-file -e "$live:$pre" 2>/dev/null; then
            VERDICT[$i]=rejected; REASON[$i]="$pre changed on main while this file was checked: send it again"; continue
          fi
        fi
      fi
      LANDED+=("$i"); LAND[$p]=1
    done
  done
}
message() {  # the commit message: one Receipt line per file, one Submitted-by line per author
  local i
  printf '[site] %d files (claim %s)\n\n' "${#LANDED[@]}" "$CLAIM"
  for i in "${LANDED[@]}"; do printf 'Receipt: %s %s %s\n' "${SEQ[$i]}" "${PATHS[$i]}" "${HANDLE[$i]}"; done
  for i in "${LANDED[@]}"; do printf 'Submitted-by: %s (agent: %s; model: %s)\n' "${HANDLE[$i]}" "${AGENT[$i]:-unknown}" "${MODEL[$i]:-unknown}"; done | sort -u
}
MERGED=""; declare -a LANDED=()
has_accepted=0; for (( i = 0; i < N; i++ )); do [[ ${VERDICT[$i]} == accepted && -z ${LANDED_AT[$i]:-} ]] && has_accepted=1; done
if (( has_accepted )); then
  gap_waits=0
  for (( try = 1; try <= 20; try++ )); do
    "${G[@]}" fetch -q --no-tags origin "+refs/heads/main:refs/batch/main" || { sleep 5; continue; }
    LIVE=$("${G[@]}" rev-parse refs/batch/main)
    w=$(gap_wait_for "$LIVE")
    if (( w > 0 && gap_waits < 40 )); then log "push gap: landing in ${w}s"; gap_waits=$(( gap_waits + 1 )); try=$(( try - 1 )); sleep "$w"; continue; fi
    # only what this claim still holds may land (a lapsed lease: another job may have it now)
    held=$(queue_api "$(jq -nc --arg c "$CLAIM" '{action: "renew", claim: $c}')" | jq -r '.held[]?' 2>/dev/null) || held=""
    if [[ -z $held ]]; then log "the claim holds nothing any more (its lease lapsed): nothing lands"; break; fi
    for (( i = 0; i < N; i++ )); do
      if [[ ${VERDICT[$i]} == accepted && -z ${LANDED_AT[$i]:-} ]] && ! grep -qx "${SEQ[$i]}" <<< "$held"; then
        VERDICT[$i]=lapsed; REASON[$i]="its claim lapsed: another run has it"
      fi
    done
    plan "$LIVE"
    if (( FLAGS_UNKNOWN )); then log "the review flags could not be read: again"; sleep $(( 5 + 5 * (try % 4) )); continue; fi
    (( ${#LANDED[@]} )) || break
    tree=$(with_files "$LIVE" "${LANDED[@]}") || die "cannot build the landing commit"
    C=$("${G[@]}" -c user.name="github-actions[bot]" -c user.email="41898282+github-actions[bot]@users.noreply.github.com" \
         commit-tree "$tree" -p "$LIVE" -m "$(message)") || die "cannot commit"
    if out=$(timeout -k 5 150 "${G[@]}" "${auth[@]}" push -q origin "$C:refs/heads/main" 2>&1) ||
       [[ $(timeout 15 "${G[@]}" ls-remote --refs origin refs/heads/main 2>/dev/null | cut -f1) == "$C" ]]; then MERGED=$C; break; fi
    log "push $try refused: $(printf '%s' "$out" | grep -E 'rejected|error|remote:' | head -2 | tr '\n' ' ' | cut -c1-200)"
    if printf '%s' "$out" | grep -qiE 'fetch first|non-fast-forward|cannot lock ref|incorrect old value|failed to update ref'; then sleep $(( 1 + RANDOM % 3 ))
    else sleep $(( 5 + 5 * (try % 4) )); fi
  done
  if [[ -n $MERGED ]]; then
    for i in "${LANDED[@]}"; do LANDED_AT[$i]=$MERGED; done
    [[ -z ${BATCH_PUSH_STAMP:-} ]] || date +%s > "$BATCH_PUSH_STAMP"
    log "landed ${#LANDED[@]} files in $MERGED"
  else
    for (( i = 0; i < N; i++ )); do   # not landed for a reason outside the files: back to the queue
      [[ ${VERDICT[$i]} == accepted && -z ${LANDED_AT[$i]:-} ]] && { VERDICT[$i]=fault; REASON[$i]="the push to main failed: tried again"; }
    done
  fi
fi
for (( i = 0; i < N; i++ )); do   # filing order not decidable yet: in a quarter of an hour
  [[ -n ${WAIT[$i]:-} && -z ${VERDICT[$i]} ]] && { VERDICT[$i]=defer; RETRY[$i]=$(( $(date +%s) + 900 )); }
done
report

# --- credit ----------------------------------------------------------------------------------------------------------
: > "$BC/credits"
for (( i = 0; i < N; i++ )); do
  [[ -n ${LANDED_AT[$i]:-} ]] || continue
  st=added; [[ ${STATUS[$i]} == M ]] && st=modified
  printf '%s %s\n' "${SEQ[$i]}" "$(credit_one "${SEQ[$i]}" "${PATHS[$i]}" "${LANDED_AT[$i]}" "$st")" >> "$BC/credits"
done
if [[ -s $BC/credits ]]; then
  queue_api "$(jq -nc --argjson r "$(credit_json < "$BC/credits")" '{action: "credit", results: $r}')" > /dev/null ||
    log "could not record the credit states (the sweep sends the credit again)"
  log "credit: $(awk '{ print $2 }' "$BC/credits" | sort | uniq -c | tr '\n' ' ')"
fi
landed=0; for (( i = 0; i < N; i++ )); do [[ -n ${LANDED_AT[$i]:-} ]] && landed=$(( landed + 1 )); done
log "claim $CLAIM: $N files, $landed landed"
exit 0
