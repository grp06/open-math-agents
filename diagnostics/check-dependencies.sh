#!/usr/bin/env bash
set -euo pipefail
cd "$WS"
base=$(git rev-parse HEAD)
git config user.name grp06
git config user.email 1573959+grp06@users.noreply.github.com
# The exact two checking functions from the pinned upstream checkout. Nothing
# from a submitted tree is sourced or checked out. All compilation is in bwrap.
sed '/^case "\$CMD" in/,$d' tools/batch_check.sh > "$RUNNER_TEMP/check-functions.sh"
source "$RUNNER_TEMP/check-functions.sh"
input="$GITHUB_WORKSPACE/fixture/diagnostics/dependency-fixtures.json"
while IFS=$'\t' read -r pr head path parent expected_blob; do
  [[ "$pr" =~ ^[0-9]+$ && "$head" =~ ^[a-f0-9]{40}$ && "$path" =~ ^proofs/[A-Za-z0-9_.\'-]+\.lean$ ]]
  w="$BC/work-$pr"
  # Only the originally submitted single file can contribute to this replay.
  gh api "repos/lefttosolve2/open-math-agents/pulls/$pr" > "$RUNNER_TEMP/pr.json"
  gh api "repos/lefttosolve2/open-math-agents/pulls/$pr/files?per_page=2" > "$RUNNER_TEMP/files.json"
  if ! jq -e --arg h "$head" '.state=="open" and .base.ref=="main" and .head.sha==$h and .changed_files==1' "$RUNNER_TEMP/pr.json" > /dev/null ||
     ! jq -e --arg path "$path" 'length==1 and .[0].filename==$path and .[0].status=="added"' "$RUNNER_TEMP/files.json" > /dev/null; then
    jq -nc --argjson pr "$pr" '{pr:$pr,state:"changed_before_recheck"}' >> "$RESULTS"; continue
  fi
  git fetch -q --no-tags --depth=1 --filter=blob:none origin "refs/pull/$pr/head"
  test "$(git rev-parse FETCH_HEAD)" = "$head"
  read -r mode kind blob _ < <(git ls-tree "$head" -- "$path")
  [[ "$mode" == 100644 && "$kind" == blob && "$blob" == "$expected_blob" ]]
  git cat-file -e "$base:$parent"
  if git cat-file -e "$base:$path" 2>/dev/null; then
    jq -nc --argjson pr "$pr" '{pr:$pr,state:"proof_already_present_on_pinned_main"}' >> "$RESULTS"; continue
  fi
  git cat-file blob "$blob" >/dev/null
  # Stage only that blob on pinned main. The synthetic merge stays on this runner.
  index="$RUNNER_TEMP/index-$pr"
  GIT_INDEX_FILE="$index" git read-tree "$base"
  GIT_INDEX_FILE="$index" git update-index --add --cacheinfo "100644,$blob,$path"
  tree=$(GIT_INDEX_FILE="$index" git write-tree)
  merge=$(git -c user.name=grp06 -c user.email=1573959+grp06@users.noreply.github.com commit-tree "$tree" -p "$base" -p "$head" -m "Local prerequisite replay $pr")
  if prepare "$w" "$pr" "$merge"; then :; else
    # sandbox records compilation outcomes, including nonzero exits, in verdict.json.
    set +e; sandbox "$w"; set -e
  fi
  jq -c --argjson pr "$pr" --arg head "$head" --arg main "$base" --arg blob "$blob" \
    '{pr:$pr,head:$head,main:$main,blob:$blob,verdict,reason,kind,polarity,theorem}' "$w/verdict.json" | tee -a "$RESULTS"
  rm -rf -- "$w"
done < <(jq -r '.[]|[.pr,.head,.path,.parent,.blob]|@tsv' "$input")

jq -es --slurpfile pins "$input" 'length == ($pins[0] | length) and all(.[]; .verdict == "accepted" and (.reason | contains("kernel accepted")))' "$RESULTS" >/dev/null
