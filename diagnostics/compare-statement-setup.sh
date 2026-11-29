#!/usr/bin/env bash
set -euo pipefail
cd "$WS"
fixture="$GITHUB_WORKSPACE/fixture"
sed '/^case "\$CMD" in/,$d' tools/batch_check.sh > "$RUNNER_TEMP/statement-functions.sh"
source "$RUNNER_TEMP/statement-functions.sh"
# Pass only the opt-in argument to the isolated checker in the trial arm.
declare -f sandbox | sed -e '1s/^sandbox /statement_trial /' -e 's|/work/out/verdict.json >|/work/out/verdict.json --mathlib-statement >|' > "$RUNNER_TEMP/statement-trial.sh"
grep -q -- '--mathlib-statement' "$RUNNER_TEMP/statement-trial.sh"
source "$RUNNER_TEMP/statement-trial.sh"
row=0
while IFS=$'\t' read -r pr path blob; do
  ((row+=1))
  test "$(git rev-parse "HEAD:$path")" = "$blob"
  arms=(ordinary trial)
  if ((row % 2 == 0)); then arms=(trial ordinary); fi
  for arm in "${arms[@]}"; do
    w="$BC/sample"
    mkdir -p "$w/root" "$w/out"
    cp -al "$WS/tools" "$WS/data" "$WS/reductions" "$WS/statements" "$w/root/"
    if [[ $arm == trial ]]; then
      rm "$w/root/tools/check.sh"
      cp "$fixture/tools/check.sh" "$w/root/tools/check.sh"
    fi
    if ((row == 7)); then
      # A well-formed declaration with a missing type, so Lean itself must reject it.
      awk 'NR==2{print "abbrev InvalidFixture := MissingStatementFixtureType"}{print}' "$WS/$path" > "$w/new.lean"
      mv -f "$w/new.lean" "$w/root/$path"
    fi
    echo "$path" > "$w/file"
    start=$(date +%s%N)
    # The production harness collects an ordinary nonzero Lean exit in verdict.json.
    set +e
    if [[ $arm == trial ]]; then statement_trial "$w"; else sandbox "$w"; fi
    rc=$?
    set -e
    (( rc == 0 ))
    stop=$(date +%s%N)
    expected=accepted
    if ((row == 7)); then expected=rejected; fi
    jq -e --arg expected "$expected" '.verdict==$expected and .type=="statement" and .imports=="Mathlib"' "$w/verdict.json" >/dev/null
    if ((row == 7)); then
      jq -e '.reason=="does not compile" and (.log|contains("MissingStatementFixtureType"))' "$w/verdict.json" >/dev/null
    fi
    jq -c --arg arm "$arm" --argjson row "$row" --argjson pr "$pr" --arg blob "$blob" --argjson ns "$((stop-start))" \
      '{arm:$arm,row:$row,pr:$pr,blob:$blob,seconds:($ns/1000000000),result:del(.log)}' "$w/verdict.json" | tee -a "$RESULTS"
    rm -rf -- "$w"
  done
  jq -es --argjson row "$row" '[.[]|select(.row==$row)|.result] | length==2 and .[0]==.[1]' "$RESULTS" > /dev/null
done < <(cat "$fixture/diagnostics/statement-fixtures.tsv"; head -1 "$fixture/diagnostics/statement-fixtures.tsv")
