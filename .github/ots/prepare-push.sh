#!/usr/bin/env bash
set -euo pipefail

before=$1
after=$2
output=$3

revisions=("$after")
if [[ ! "$before" =~ ^0+$ ]]; then
  # A force push may have removed the old tip from the advertised branches.
  if ! git cat-file -e "$before^{commit}" 2>/dev/null; then
    git fetch --no-tags origin "$before"
  fi
  revisions+=("^$before")
fi

mkdir "$output"
commits=$(git rev-list --reverse "${revisions[@]}")
if [[ -z "$commits" ]]; then
  echo 'has_commits=false' >> "$GITHUB_OUTPUT"
  exit 0
fi

# Branch creation and merges can make earlier receipts relevant again.
existing=$(git ls-tree --name-only refs/remotes/origin/ots-evidence 2>/dev/null || true)
has_commits=false
while IFS= read -r commit; do
  if grep -Fxq "$commit.commit.ots" <<< "$existing"; then
    continue
  fi
  git cat-file commit "$commit" > "$output/$commit.commit"
  has_commits=true
done <<< "$commits"
echo "has_commits=$has_commits" >> "$GITHUB_OUTPUT"
