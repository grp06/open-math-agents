#!/usr/bin/env bash
set -euo pipefail
trial="$GITHUB_WORKSPACE/candidate/tools/batch_check.sh"
cd "$WS"
export GIT_AUTHOR_NAME=fixture GIT_AUTHOR_EMAIL=fixture@localhost GIT_COMMITTER_NAME=fixture GIT_COMMITTER_EMAIL=fixture@localhost
export GIT_INDEX_FILE="$RUNNER_TEMP/fixture-index"
git read-tree HEAD
existing=$(git ls-tree -r --name-only HEAD statements | sed -n '1p')
git update-index --force-remove -- "$existing"
tree=$(git write-tree)
parent=$(git commit-tree "$tree" -p HEAD -m 'Fixture parent without the submitted statement')
duplicate=$(git commit-tree 'HEAD^{tree}' -p "$parent" -m 'Submit the existing statement')
git read-tree HEAD
fresh=statements/ReplayPreparationStatement.lean
test ! -e "$fresh"
blob=$(git rev-parse "HEAD:$existing")
git update-index --add --cacheinfo "100644,$blob,$fresh"
tree=$(git write-tree)
submitted=$(git commit-tree "$tree" -p HEAD -m 'New statement with the submitted bytes')
unset GIT_INDEX_FILE
for arm in ordinary candidate; do
  file="$WS/tools/batch_check.sh"
  if [[ $arm == candidate ]]; then file="$trial"; fi
  sed '/^case "\$CMD" in/,$d' "$file" > "$RUNNER_TEMP/$arm.functions"
done
for kind in duplicate new_statement; do
  rev="$duplicate"
  if [[ $kind == new_statement ]]; then rev="$submitted"; fi
  for iteration in 1 2 3 4; do
    arms=(ordinary candidate)
    if (( iteration % 2 == 0 )); then arms=(candidate ordinary); fi
    for arm in "${arms[@]}"; do
      (
        export BC="$RUNNER_TEMP/$arm-batch"
        source "$RUNNER_TEMP/$arm.functions"
        start=$(date +%s%N)
        status=0
        prepare "$BC/work" 1 "$rev" || status=$?
        end=$(date +%s%N)
        if [[ $kind == duplicate ]]; then
          test "$status" = 0
          jq -e '.verdict == "rejected" and (.reason | startswith("already on main:"))' "$BC/work/verdict.json" >/dev/null
        else
          test "$status" = 1
          test "$(cat "$BC/work/file")" = "$fresh"
          test "$(git hash-object "$BC/work/root/$fresh")" = "$blob"
        fi
        jq -nc --arg kind "$kind" --arg arm "$arm" --argjson iteration "$iteration" --argjson ns "$((end-start))" '{kind:$kind,arm:$arm,iteration:$iteration,seconds:($ns/1e9)}' | tee -a "$RUNNER_TEMP/preparation.jsonl"
      )
    done
    if [[ $kind == duplicate ]]; then
      cmp "$RUNNER_TEMP/ordinary-batch/work/verdict.json" "$RUNNER_TEMP/candidate-batch/work/verdict.json"
    else
      diff -qr --no-dereference "$RUNNER_TEMP/ordinary-batch/work/root" "$RUNNER_TEMP/candidate-batch/work/root"
    fi
    rm -rf "$RUNNER_TEMP/ordinary-batch/work" "$RUNNER_TEMP/candidate-batch/work"
  done
done
