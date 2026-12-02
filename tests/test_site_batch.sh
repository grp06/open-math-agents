#!/usr/bin/env bash
# tools/site_batch.sh against a local origin, a stub checker, a stub gh and a mock site (tests/mock_site.py): nothing
# while the site is not live; one claim's files checked and landed in ONE "[site]" commit with Receipt and Submitted-by
# lines; outcomes reported; credit sent under the receipt (held for a proof of a fresh statement); filing order against
# pull requests and batches; files received too recently wait; a landing whose report was lost is recognised; a refused
# push sends the files back; the credit sweep. Run: bash tests/test_site_batch.sh
set -uo pipefail
here=$(cd "$(dirname "$0")/.." && pwd)
fx=$(mktemp -d)
PORT=$((20000 + RANDOM % 20000))
export MOCK_SITE="$fx/site"; mkdir -p "$MOCK_SITE"
python3 -I "$here/tests/mock_site.py" "$PORT" & MOCK=$!
trap 'kill $MOCK 2>/dev/null; rm -rf "$fx"' EXIT
FAILS=0
fail() { echo "FAIL: $*" >&2; FAILS=$((FAILS + 1)); }
export GIT_AUTHOR_NAME=t GIT_AUTHOR_EMAIL=t@t GIT_COMMITTER_NAME=t GIT_COMMITTER_EMAIL=t@t
export REPO=o/r OMA_SITE="http://127.0.0.1:$PORT" SITE_OIDC=test-oidc
for i in $(seq 1 30); do curl -s -o /dev/null "$OMA_SITE/api/queue" && break; sleep 0.2; done

mkdir -p "$fx/bin"
export ORDER_FIXTURE="$fx/open-batches"
fixture_timeout=$(command -v timeout)
cat > "$fx/bin/timeout" <<EOF
#!/usr/bin/env bash
if [[ \${STALL_CONTROL_LOOKUP:-} == 1 && \${*: -1} == refs/batch/main:.github/site-batch-enforce-order ]]; then
  shift
  exec "$fixture_timeout" 1 "\$@"
fi
exec "$fixture_timeout" "\$@"
EOF
cat > "$fx/bin/gh" <<EOF
#!/usr/bin/env bash
if [[ " \$* " == *" search/issues "* ]]; then jq -r "\${!#}" "$fx/search.json"; exit \$?; fi
echo "unexpected gh \$*" >&2; exit 1
EOF
chmod +x "$fx/bin/gh" "$fx/bin/timeout"; export PATH="$fx/bin:$PATH"
# stub checker (as tests/test_batch_pr.sh): rejected if main has the file, if it says sorry, or a proof without statement
cat > "$fx/check.sh" <<'EOF'
#!/usr/bin/env bash
c=$4; f=$(git -C "$WS" diff --name-only "$c^" "$c")
if git -C "$WS" cat-file -e "HEAD:$f" 2>/dev/null; then echo '{"verdict":"rejected","reason":"already on main"}'; exit 0; fi
if git -C "$WS" show "$c:$f" | grep -q sorry; then echo '{"verdict":"rejected","reason":"uses sorry"}'; exit 0; fi
id=$(basename "$f" .lean); pre=""
case "$f" in proofs/*) pre=statements/$id.lean ;; esac
if [[ -n $pre ]] && ! git -C "$WS" cat-file -e "$c:$pre" 2>/dev/null; then echo '{"verdict":"rejected","reason":"no statement"}'; exit 0; fi
echo '{"verdict":"accepted","reason":""}'
EOF
chmod +x "$fx/check.sh"; export CHECK="$fx/check.sh"

setup() {   # main: statements/old.lean and statements/s2.lean, long on main; the mock site emptied
  rm -rf "$fx/origin.git" "$fx/seed" "$fx/ws" "$fx/bc"* "$MOCK_SITE"/* "$ORDER_FIXTURE"
  git init -q --bare -b main "$fx/origin.git"; git init -q -b main "$fx/seed"
  mkdir -p "$fx/seed/statements" "$fx/seed/proofs" "$fx/seed/data"; echo '{}' > "$fx/seed/data/catalog.json"
  mkdir -p "$fx/seed/.github"; echo on > "$fx/seed/.github/site-batch-enforce-order"
  echo "old" > "$fx/seed/statements/old.lean"; echo "s2" > "$fx/seed/statements/s2.lean"
  git -C "$fx/seed" add -A && GIT_COMMITTER_DATE="2026-11-01T00:00:00Z" git -C "$fx/seed" commit -qm main
  git -C "$fx/seed" push -q "file://$fx/origin.git" main
  git clone -q --filter=blob:none --no-checkout "file://$fx/origin.git" "$fx/ws" 2>/dev/null
  git -C "$fx/ws" checkout -q main
  mkdir -p "$fx/repo/tools"; cp "$here/tools/site_batch.sh" "$fx/repo/tools/"
  sed 's/^build_open_paths()/build_fixture_open_paths()/' "$here/tools/batch_lib.sh" > "$fx/repo/tools/batch_lib.sh"
  cat >> "$fx/repo/tools/batch_lib.sh" <<'EOF'
build_open_paths() {
  if [[ -d $ORDER_FIXTURE ]]; then
    cp "$ORDER_FIXTURE/paths" "$2" || return 1
    [[ ! -e $ORDER_FIXTURE/missing ]] || cp "$ORDER_FIXTURE/missing" "$2.missing" || return 1
    [[ ! -e $ORDER_FIXTURE/nohead ]] || cp "$ORDER_FIXTURE/nohead" "$2.nohead" || return 1
    [[ ! -e $ORDER_FIXTURE/covered-before ]] || cp "$ORDER_FIXTURE/covered-before" "$1.covered-before" || return 1
  else
    build_fixture_open_paths "$@" || return 1
    [[ -e $2.missing ]] || : > "$2.missing"
    [[ -e $2.nohead ]] || : > "$2.nohead"
  fi
}
EOF
  echo '{"total_count": 0, "incomplete_results": false, "items": []}' > "$fx/search.json"
  echo true > "$MOCK_SITE/live"
  main0=$(git --git-dir="$fx/origin.git" rev-parse main)
}
batch_listing() {  # stdin: "<number> <author> <opened>"
  jq -Rn '[inputs | split(" ") | {number: (.[0] | tonumber), user: {login: .[1]}, created_at: .[2], title: "[batch] fixture"}] |
    {total_count: length, incomplete_results: false, items: .}' > "$fx/search.json"
}
ago() { date -u -d "@$(( $(date +%s) - $1 ))" +%Y-%m-%dT%H:%M:%S.000Z; }
claim() {   # "<seq> <path> <handle> <content>" lines on stdin -> claim.json (received an hour ago)
  local seq p h c out="" b s
  while read -r seq p h c; do
    b=$(printf '%s' "$c" | git hash-object --stdin); s=$(printf '%s' "$c" | sha256sum | cut -d' ' -f1)
    out+=$(jq -nc --argjson q "$seq" --arg p "$p" --arg h "$h" --arg c "$c" --arg b "$b" --arg s "$s" --arg at "${AT:-$(ago 3600)}" \
      '{seq: $q, path: $p, gitBlob: $b, sha256: $s, content: $c, handle: $h, receivedAt: $at, submission: ("s" + ($q | tostring)), agent: "test-agent", model: "test-model"}')
    out+=$'\n'
  done
  jq -sc '.' <<< "$out" > "$MOCK_SITE/claim.json"
}
run() { WS="$fx/ws" BC="$fx/bc" LANES=2 bash "$fx/repo/tools/site_batch.sh" "$@" > "$fx/out" 2> "$fx/err"; }
reported() { jq -r --argjson s "$1" 'select(.seq == $s) | .outcome + " " + (.sha // .reason // "")' "$MOCK_SITE/reports.log" 2>/dev/null | tail -1; }

# 1. Not live: nothing is claimed.
setup; echo false > "$MOCK_SITE/live"
run || fail "not live: $(tail -3 "$fx/err")"
! grep -q '"action": "claim"' "$MOCK_SITE/requests.log" || fail "claimed while not live"

setup
git -C "$fx/seed" rm -q .github/site-batch-enforce-order
git -C "$fx/seed" commit -qm 'Remove fixture control' && git -C "$fx/seed" push -q "file://$fx/origin.git" main
run || fail "missing control: $(tail -3 "$fx/err")"
! grep -q '"action": "claim"' "$MOCK_SITE/requests.log" || fail "claimed without a control on fetched main"
echo '{"files":[]}' > "$MOCK_SITE/owed.json"
run --sweep || fail "sweep without control: $(tail -3 "$fx/err")"
grep -q '"action": "owed"' "$MOCK_SITE/requests.log" || fail "control stopped the credit sweep"
mkdir -p "$fx/seed/.github"; echo invalid > "$fx/seed/.github/site-batch-enforce-order"
git -C "$fx/seed" add .github && git -C "$fx/seed" commit -qm 'Invalid fixture control' && git -C "$fx/seed" push -q "file://$fx/origin.git" main
run || fail "invalid control: $(tail -3 "$fx/err")"
! grep -q '"action": "claim"' "$MOCK_SITE/requests.log" || fail "claimed with an invalid control"

# A sparse, blobless checkout may have to fetch the marker after the successful main ref fetch.
setup
git -C "$fx/origin.git" config uploadpack.allowFilter true
rm -rf "$fx/ws"
git clone -q --filter=blob:none --no-checkout "file://$fx/origin.git" "$fx/ws" &&
  git -C "$fx/ws" sparse-checkout set data statements && git -C "$fx/ws" checkout -q main || fail "could not initialize sparse fixture"
cat > "$fx/stall-upload-pack" <<EOF
#!/bin/sh
if [ -e "$fx/control-ref-fetched" ]; then
  : > "$fx/control-blob-requested"
  exec sleep 4
fi
: > "$fx/control-ref-fetched"
exec git upload-pack "\$@"
EOF
chmod +x "$fx/stall-upload-pack"
git -C "$fx/ws" config remote.origin.uploadpack "$fx/stall-upload-pack"
STALL_CONTROL_LOOKUP=1 run || fail "control timeout: $(tail -3 "$fx/err")"
[[ -e $fx/control-blob-requested ]] && grep -q 'enforcement control unavailable' "$fx/err" &&
  ! grep -q '"action": "claim"' "$MOCK_SITE/requests.log" || fail "stalled lookup did not skip the claim"
git -C "$fx/ws" config --unset remote.origin.uploadpack
run || fail "restored control blob: $(tail -3 "$fx/err")"
[[ ! -e $fx/ws/.github/site-batch-enforce-order ]] && grep -q '"action": "claim"' "$MOCK_SITE/requests.log" || fail "the fetched control did not enable a claim"

# 2. One claim: one [site] commit, outcomes reported, credit sent (a proof of a statement in the same commit is held).
setup
claim <<'EOF'
1 statements/n1.lean alice n1-statement
2 proofs/n1.lean alice proof-of-n1
3 proofs/s2.lean bob proof-of-s2
4 proofs/orphan.lean carol orphan
5 proofs/s2.lean dave another-proof-of-s2
EOF
run || fail "claim: $(tail -5 "$fx/err")"
tip=$(git --git-dir="$fx/origin.git" rev-parse main)
[[ $(git --git-dir="$fx/origin.git" rev-parse "$tip^") == "$main0" ]] && ! git --git-dir="$fx/origin.git" rev-parse -q --verify "$tip^2" >/dev/null || fail "not one commit on main"
msg=$(git --git-dir="$fx/origin.git" log -1 --format=%B "$tip")
grep -qE '^\[site\] 3 files \(claim c[0-9]+\)$' <<< "$msg" || fail "subject: $(head -1 <<< "$msg")"
grep -qx 'Receipt: 1 statements/n1.lean alice' <<< "$msg" && grep -qx 'Receipt: 3 proofs/s2.lean bob' <<< "$msg" &&
  grep -qx 'Submitted-by: alice (agent: test-agent; model: test-model)' <<< "$msg" || fail "trailers: $msg"
[[ $(git --git-dir="$fx/origin.git" diff --name-only "$main0" "$tip" | sort | tr '\n' ' ') == "proofs/n1.lean proofs/s2.lean statements/n1.lean " ]] || fail "landed files"
[[ $(reported 1) == "landed $tip" && $(reported 3) == "landed $tip" ]] || fail "landed reports: $(cat "$MOCK_SITE/reports.log")"
[[ $(reported 4) == "rejected no statement" ]] || fail "orphan: $(reported 4)"
[[ $(reported 5) == "rejected an earlier receipt (3) has this file" ]] || fail "duplicate: $(reported 5)"
jq -e 'select(.receipt == 1 and .status == "added")' "$MOCK_SITE/verdicts.log" > /dev/null && jq -e 'select(.receipt == 3)' "$MOCK_SITE/verdicts.log" > /dev/null || fail "credit not sent: $(cat "$MOCK_SITE/verdicts.log" 2>/dev/null)"
! jq -e 'select(.receipt == 2)' "$MOCK_SITE/verdicts.log" > /dev/null || fail "a proof of a fresh statement was credited at once"
jq -e 'select(.seq == 2 and .credit == "held" and (.due | length > 0))' "$MOCK_SITE/credits.log" > /dev/null &&
  jq -e 'select(.seq == 1 and .credit == "ok")' "$MOCK_SITE/credits.log" > /dev/null || fail "credit states: $(cat "$MOCK_SITE/credits.log")"
tip2=$tip

# 3. Filing order: an earlier open pull request from another author, or an earlier open batch, goes first.
setup
mkdir -p "$fx/b60"; git clone -q "file://$fx/origin.git" "$fx/b60/c"
echo "batch statement" > "$fx/b60/c/statements/n9.lean"
git -C "$fx/b60/c" add -A && git -C "$fx/b60/c" commit -qm b60 && git -C "$fx/b60/c" push -q origin "HEAD:refs/pull/60/head"
jq -n --arg at "$(date -u -d "@$(( $(date +%s) - 7200 ))" +%Y-%m-%dT%H:%M:%SZ)" \
  '{total_count: 1, incomplete_results: false, items: [{number: 60, title: "[batch] n9", user: {login: "frank"}, created_at: $at}]}' > "$fx/search.json"
jq -n --arg early "$(ago 7200)" --arg late "$(ago 60)" \
  '{asOf: "2099-01-01T00:00:00Z", earliest: {"proofs/s2.lean": {pr: 50, by: "eve", since: $early}, "statements/n8.lean": {pr: 70, by: "eve", since: $late}}}' > "$MOCK_SITE/earliest.json"
claim <<'EOF'
11 proofs/s2.lean bob proof-of-s2
12 statements/n9.lean gina n9
13 statements/n8.lean gina n8
EOF
run || fail "filing order: $(tail -5 "$fx/err")"
[[ $(reported 11) == "defer an earlier open pull request from another author (#50)"* ]] || fail "earlier PR: $(reported 11)"
[[ $(reported 12) == "defer an earlier open batch from another author (#60)"* ]] || fail "earlier batch: $(reported 12)"
jq -e 'select(.seq == 11 and (.retryAt | length > 0))' "$MOCK_SITE/reports.log" > /dev/null || fail "a deferral without its time"
[[ $(reported 13) == landed* ]] || fail "a later pull request held a receipt back: $(reported 13)"

# 3a. An older missing head blocks without a path, but a headless batch, newer head, or the same author does not.
setup; mkdir "$ORDER_FIXTURE"
t=$(ago 3600); older=$(date -u -d "$(ago 7200)" +%Y-%m-%dT%H:%M:%SZ); newer=$(date -u -d "$(ago 60)" +%Y-%m-%dT%H:%M:%SZ)
batch_listing <<EOF
60 frank $older
61 alice $older
62 eve $older
63 eve $newer
EOF
printf 'statements/n60.lean\t60\tfrank\t%s\n' "$older" > "$ORDER_FIXTURE/paths"
printf '61\n63\n' > "$ORDER_FIXTURE/missing"; echo 62 > "$ORDER_FIXTURE/nohead"
AT="$t" claim <<'EOF'
60 statements/n60.lean carol n60
61 statements/n61.lean bob n61
62 statements/n62.lean ALICE n62
EOF
jq '{receipts: map({seq, line: (["r1", (.seq | tostring), .receivedAt, .handle, .path, .gitBlob, .sha256, .submission, "sig", "prev"] | join(" "))})}' "$MOCK_SITE/claim.json" > "$fx/audit.json"
cp "$MOCK_SITE/claim.json" "$fx/first-claim.json"
echo false > "$MOCK_SITE/live"
SITE_OIDC= run --audit-filing-order < "$fx/audit.json" || fail "shadow audit: $(tail -5 "$fx/err")"
grep -q 'receipt 60: would hold: .*#60.*has this file' "$fx/err" &&
  grep -q 'receipt 61: would hold: .*#61.*unread paths' "$fx/err" &&
  ! grep -q 'receipt 62: would hold' "$fx/err" || fail "wrong shadow decisions: $(cat "$fx/err")"
[[ ! -s $MOCK_SITE/requests.log && $(git --git-dir="$fx/origin.git" rev-parse main) == "$main0" ]] || fail "shadow wrote to the queue or main"
echo true > "$MOCK_SITE/live"
run || fail "partial map: $(tail -5 "$fx/err")"
[[ $(reported 60) == 'defer an earlier open batch'* && $(reported 61) == 'defer '*unread\ paths* && $(reported 62) == landed* ]] ||
  fail "partial map decisions: $(reported 60) / $(reported 61) / $(reported 62)"
jq -es 'any(.[]; .seq == 61 and .outcome == "defer" and (.retryAt | fromdateiso8601) > now and (has("keep") | not))' "$MOCK_SITE/reports.log" >/dev/null ||
  fail "the unread head did not produce a plain retry"
! jq -e 'select(.receipt == 60 or .receipt == 61)' "$MOCK_SITE/verdicts.log" >/dev/null || fail "a held receipt was credited"
printf 'statements/unrelated.lean\t61\talice\t%s\n' "$older" >> "$ORDER_FIXTURE/paths"
echo 63 > "$ORDER_FIXTURE/missing"
jq '[.[] | select(.seq == 61)]' "$fx/first-claim.json" > "$MOCK_SITE/claim.json"
mv "$MOCK_SITE/reports.log" "$fx/first-reports.log"
run || fail "coverage retry: $(tail -5 "$fx/err")"
[[ $(reported 61) == landed* ]] || fail "the original receipt did not land on retry: $(reported 61)"

# 3b. Whole-second cutoff and tie. A receipt within T cannot have an older contender in second T.
setup; mkdir "$ORDER_FIXTURE"
t=$(($(date +%s) - 3600)); boundary=$(date -u -d "@$t" +%Y-%m-%dT%H:%M:%SZ)
echo "64 eve $boundary" | batch_listing
printf 'statements/n64.lean\t64\teve\t%s\n' "$boundary" > "$ORDER_FIXTURE/paths"
: > "$ORDER_FIXTURE/missing"; : > "$ORDER_FIXTURE/nohead"; echo "$boundary" > "$ORDER_FIXTURE/covered-before"
AT="${boundary%Z}.750Z" claim <<< '64 statements/n64.lean alice n64'
cp "$MOCK_SITE/claim.json" "$fx/receipt-at-boundary.json"
AT=$(date -u -d "@$((t + 1))" +%Y-%m-%dT%H:%M:%SZ) claim <<< '65 statements/n65.lean alice n65'
jq -s add "$fx/receipt-at-boundary.json" "$MOCK_SITE/claim.json" > "$fx/cutoff-claim.json"
cp "$fx/cutoff-claim.json" "$MOCK_SITE/claim.json"
run || fail "cutoff: $(tail -5 "$fx/err")"
[[ $(reported 64) == landed* && $(reported 65) == 'defer open batch coverage is unavailable'* ]] || fail "cutoff decisions: $(reported 64) / $(reported 65)"

# An unread head is still transient on a receipt older than the mapped-conflict wait limit.
setup; mkdir "$ORDER_FIXTURE"
echo "66 eve $(date -u -d "$(ago 864000)" +%Y-%m-%dT%H:%M:%SZ)" | batch_listing
: > "$ORDER_FIXTURE/paths"; echo 66 > "$ORDER_FIXTURE/missing"; : > "$ORDER_FIXTURE/nohead"
AT=$(ago 691200) claim <<< '66 statements/n66.lean alice n66'
run || fail "older unread head: $(tail -5 "$fx/err")"
[[ $(reported 66) == 'defer '*unread\ paths* ]] || fail "an older receipt lost its place: $(reported 66)"

# 4. A list of open pull requests not yet newer than the files: they go back to the queue.
setup; echo '{"asOf": "2026-11-30T00:00:00Z", "earliest": {}}' > "$MOCK_SITE/earliest.json"
echo "21 statements/w1.lean alice w1" | claim
run || fail "wait: $(tail -5 "$fx/err")"
[[ $(git --git-dir="$fx/origin.git" rev-parse main) == "$main0" && $(reported 21) == "defer the list of open pull requests is not yet newer"* ]] || fail "wait: $(reported 21)"

# 4b. The merger's listing start time (listedFrom) before the file was received: it waits, however late the list.
setup; jq -n --arg f "$(ago 7200)" '{asOf: "2099-01-01T00:00:00Z", listedFrom: $f, earliest: {}}' > "$MOCK_SITE/earliest.json"
echo "22 statements/w2.lean alice w2" | claim
run || fail "listedFrom: $(tail -5 "$fx/err")"
[[ $(reported 22) == "defer the list of open pull requests is not yet newer"* ]] || fail "listedFrom: $(reported 22)"

# 5. Landed earlier, its report lost: recognised by its Receipt line, reported landed, nothing new pushed.
setup
d=$(mktemp -d); git clone -q "file://$fx/origin.git" "$d/c"; printf '%s' "r7" > "$d/c/statements/r7.lean"
git -C "$d/c" add -A && git -C "$d/c" commit -qm "$(printf '[site] 1 files (claim cold)\n\nReceipt: 7 statements/r7.lean alice')" && git -C "$d/c" push -q origin main
earlier=$(git -C "$d/c" rev-parse HEAD); rm -rf "$d"
mkdir "$ORDER_FIXTURE"
echo "71 eve $(date -u -d "$(ago 7200)" +%Y-%m-%dT%H:%M:%SZ)" | batch_listing
: > "$ORDER_FIXTURE/paths"; echo 71 > "$ORDER_FIXTURE/missing"; : > "$ORDER_FIXTURE/nohead"
claim <<'EOF'
7 statements/r7.lean alice r7
71 statements/new-after-recovery.lean alice new
EOF
cp "$MOCK_SITE/claim.json" "$fx/recovery-claim.json"
run || fail "recovery: $(tail -5 "$fx/err")"
[[ $(reported 7) == "landed $earlier" && $(reported 71) == 'defer '*unread\ paths* && $(git --git-dir="$fx/origin.git" rev-parse main) == "$earlier" ]] || fail "partial-map recovery: $(reported 7) / $(reported 71)"
jq -e 'select(.receipt == 7)' "$MOCK_SITE/verdicts.log" >/dev/null || fail "partial map skipped recovered credit"
mv "$MOCK_SITE/reports.log" "$fx/recovery-reports.log"
cp "$fx/recovery-claim.json" "$MOCK_SITE/claim.json"
rm "$ORDER_FIXTURE/nohead"
rc=0; run || rc=$?
[[ $rc == 4 && $(reported 71) == 'defer the open batches could not be read'* ]] || fail "absent sidecar was treated as empty: $rc / $(reported 71)"
mv "$MOCK_SITE/reports.log" "$fx/absent-reports.log"
cp "$fx/recovery-claim.json" "$MOCK_SITE/claim.json"
: > "$ORDER_FIXTURE/nohead"
echo '{"total_count":0,"incomplete_results":true,"items":[]}' > "$fx/search.json"
rc=0; run || rc=$?
[[ $rc == 4 && $(reported 7) == "landed $earlier" && $(reported 71) == 'defer the open batches could not be read'* &&
   $(git --git-dir="$fx/origin.git" rev-parse main) == "$earlier" ]] || fail "failed-listing recovery: $rc / $(reported 7) / $(reported 71)"

# 5b. Landed earlier as a shorter proof (its report lost), and main changed since: still recognised, credited as a
# replacement ("modified"), not as a new solve.
setup
d=$(mktemp -d); git clone -q "file://$fx/origin.git" "$d/c"; mkdir -p "$d/c/proofs"; printf '%s' "long proof of s2" > "$d/c/proofs/s2.lean"
git -C "$d/c" add -A && git -C "$d/c" commit -qm "s2 proof" && git -C "$d/c" push -q origin main
printf '%s' "short" > "$d/c/proofs/s2.lean"
git -C "$d/c" add -A && git -C "$d/c" commit -qm "$(printf '[site] 1 files (claim cold)\n\nReceipt: 8 proofs/s2.lean alice')" && git -C "$d/c" push -q origin main
shorter=$(git -C "$d/c" rev-parse HEAD)
printf '%s' "even shorter" > "$d/c/proofs/s2.lean"; git -C "$d/c" commit -qam "replaced again" && git -C "$d/c" push -q origin main; rm -rf "$d"
echo "8 proofs/s2.lean alice short" | claim
run || fail "recovery of a replacement: $(tail -5 "$fx/err")"
[[ $(reported 8) == "landed $shorter" ]] || fail "recovery of a replacement: $(reported 8)"
jq -e 'select(.receipt == 8 and .status == "modified")' "$MOCK_SITE/verdicts.log" > /dev/null || fail "a recovered replacement credited as new: $(cat "$MOCK_SITE/verdicts.log" 2>/dev/null)"

# 5c. A statement deferred by the filing order holds its proof in the same claim back with it.
setup
jq -n --arg early "$(ago 7200)" '{asOf: "2099-01-01T00:00:00Z", earliest: {"statements/n5.lean": {pr: 55, by: "eve", since: $early}}}' > "$MOCK_SITE/earliest.json"
claim <<'EOF'
51 statements/n5.lean alice n5
52 proofs/n5.lean alice proof-of-n5
EOF
run || fail "deferred statement: $(tail -5 "$fx/err")"
[[ $(reported 51) == defer* && $(reported 52) == "defer its statements/n5.lean waits" && $(git --git-dir="$fx/origin.git" rev-parse main) == "$main0" ]] || fail "deferred statement: $(reported 51) / $(reported 52)"

# 5e. A statement landed earlier (its report lost) and its proof in the same claim: the proof lands on it.
setup
d=$(mktemp -d); git clone -q "file://$fx/origin.git" "$d/c"; printf '%s' "n6" > "$d/c/statements/n6.lean"
git -C "$d/c" add -A && git -C "$d/c" commit -qm "$(printf '[site] 1 files (claim cold)\n\nReceipt: 71 statements/n6.lean alice')" && git -C "$d/c" push -q origin main
earlier=$(git -C "$d/c" rev-parse HEAD); rm -rf "$d"
claim <<'EOF'
71 statements/n6.lean alice n6
72 proofs/n6.lean alice proof-of-n6
EOF
run || fail "recovered statement: $(tail -5 "$fx/err")"
[[ $(reported 71) == "landed $earlier" && $(reported 72) == "landed $(git --git-dir="$fx/origin.git" rev-parse main)" && $(git --git-dir="$fx/origin.git" rev-parse main) != "$earlier" ]] || fail "recovered statement: $(reported 71) / $(reported 72)"

# 5d. The claim lapsed (another run took its files): nothing lands.
setup; touch "$MOCK_SITE/lapsed"
echo "61 statements/l1.lean alice l1" | claim
run || fail "lapsed: $(tail -5 "$fx/err")"
[[ $(git --git-dir="$fx/origin.git" rev-parse main) == "$main0" ]] || fail "a lapsed claim landed"

# 6. GitHub refuses the push: the accepted files go back to the queue.
setup
printf '#!/bin/sh\necho "remote: internal error" >&2; exit 1\n' > "$fx/origin.git/hooks/pre-receive"; chmod +x "$fx/origin.git/hooks/pre-receive"
echo "31 statements/p1.lean alice p1" | claim
sleep() { :; }; export -f sleep
run || fail "refused push: $(tail -5 "$fx/err")"
unset -f sleep; rm -f "$fx/origin.git/hooks/pre-receive"
[[ $(reported 31) == "fault the push to main failed"* && $(git --git-dir="$fx/origin.git" rev-parse main) == "$main0" ]] || fail "refused push: $(reported 31)"

# 7. The credit sweep: a landed file whose statement is old is credited; a proof of a fresh statement stays held.
setup
claim <<'EOF'
41 statements/f1.lean alice f1
42 proofs/f1.lean alice proof-of-f1
43 proofs/s2.lean bob proof-of-s2
EOF
run || fail "sweep setup: $(tail -5 "$fx/err")"
tip=$(git --git-dir="$fx/origin.git" rev-parse main)
rm -f "$MOCK_SITE/verdicts.log" "$MOCK_SITE/credits.log"
jq -n --arg c "$tip" '[{seq: 42, path: "proofs/f1.lean", landedSha: $c}, {seq: 43, path: "proofs/s2.lean", landedSha: $c}]' > "$MOCK_SITE/owed.json"
run --sweep || fail "sweep: $(tail -5 "$fx/err")"
jq -e 'select(.receipt == 43)' "$MOCK_SITE/verdicts.log" > /dev/null && ! jq -e 'select(.receipt == 42)' "$MOCK_SITE/verdicts.log" > /dev/null || fail "sweep credit: $(cat "$MOCK_SITE/verdicts.log" 2>/dev/null)"
jq -e 'select(.seq == 43 and .credit == "ok")' "$MOCK_SITE/credits.log" > /dev/null && jq -e 'select(.seq == 42 and .credit == "held")' "$MOCK_SITE/credits.log" > /dev/null || fail "sweep states: $(cat "$MOCK_SITE/credits.log")"
HOLD_HOURS=0 run --sweep || fail "sweep due: $(tail -5 "$fx/err")"
jq -e 'select(.receipt == 42)' "$MOCK_SITE/verdicts.log" > /dev/null || fail "held credit not sent once due"

echo
if (( FAILS == 0 )); then echo "site batch: all checks passed"; else echo "site batch: $FAILS FAILED"; exit 1; fi
