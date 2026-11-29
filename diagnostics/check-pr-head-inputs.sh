#!/usr/bin/env bash
set -euo pipefail
cd "$WS"
source_data="$GITHUB_WORKSPACE/fixture/diagnostics/pr-head-inputs.json"
base=$(git rev-parse HEAD)
test "$base" = "$(jq -er .main "$source_data")"
# Only the production checker pinned on upstream main can interpret the submitted file.
sed '/^case "\$CMD" in/,$d' tools/batch_check.sh > "$RUNNER_TEMP/check-functions.sh"
source "$RUNNER_TEMP/check-functions.sh"
while IFS=$'\t' read -r pr head parent path blob expected_tree; do
  [[ "$pr" =~ ^[0-9]+$ && "$head" =~ ^[a-f0-9]{40}$ && "$parent" =~ ^[a-f0-9]{40}$ ]]
  git fetch -q --no-tags --filter=blob:none --depth=2 origin "$head"
  test "$(git rev-parse FETCH_HEAD)" = "$head"
  test "$(git show -s --format=%P "$head")" = "$parent"
  test "$(git diff-tree --no-commit-id --no-renames -r --name-status "$parent" "$head")" = "$(printf 'A\t%s' "$path")"
  test -z "$(git ls-tree "$base" -- "$path")"
  test "$(git ls-tree "$head" -- "$path")" = "$(printf '100644 blob %s\t%s' "$blob" "$path")"
  tree=$(git merge-tree --write-tree --merge-base="$parent" "$base" "$head")
  test "$tree" = "$expected_tree"
  test "$(git diff-tree --no-commit-id --no-renames -r --name-status "$base" "$tree")" = "$(printf 'A\t%s' "$path")"
  test "$(git ls-tree "$tree" -- "$path")" = "$(git ls-tree "$head" -- "$path")"
  merge=$(git -c user.name=grp06 -c user.email=1573959+grp06@users.noreply.github.com commit-tree "$tree" -p "$base" -p "$head" -m "Frozen check of PR $pr")
  w="$BC/work-$pr"
  if prepare "$w" "$pr" "$merge"; then :; else
    set +e
    sandbox "$w"
    set -e
  fi
  jq -c --argjson pr "$pr" --arg head "$head" --arg base "$base" --arg tree "$tree" --arg blob "$blob" \
    '{pr:$pr,head:$head,main:$base,tree:$tree,blob:$blob,verdict,reason,kind,polarity,theorem}' "$w/verdict.json" | tee -a "$RESULTS"
done < <(jq -r '.rows[]|[.pr,.head,.parent,.file,.blob,.tree]|@tsv' "$source_data")
test "$(wc -l < "$RESULTS")" -eq "$(jq '.rows|length' "$source_data")"
