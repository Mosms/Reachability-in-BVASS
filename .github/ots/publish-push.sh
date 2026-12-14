#!/usr/bin/env bash
set -euo pipefail

proofs=$1
export GIT_INDEX_FILE=$2
evidence_ref=refs/heads/ots-evidence
receipt_name_pattern='^([0-9a-f]{40}|[0-9a-f]{64})\.commit\.ots$'

# Use a separate index and append to the current branch tip. Concurrent runs
# can race to publish, so refetch and merge their receipts after a rejected push.
for attempt in {1..6}; do
  parents=()
  if git ls-remote --exit-code --heads origin "$evidence_ref" >/dev/null; then
    git fetch --no-tags origin "$evidence_ref"
    parent=$(git rev-parse FETCH_HEAD)
    parents=(-p "$parent")
    git read-tree "$parent"
  else
    status=$?
    if [[ "$status" != 2 ]]; then
      exit "$status"
    fi
    git read-tree --empty
  fi

  previous_tree=$(git write-tree)
  for proof in "$proofs"/*.commit.ots; do
    name=${proof##*/}
    [[ "$name" =~ $receipt_name_pattern && -s "$proof" ]]
    if git ls-files --error-unmatch -- "$name" >/dev/null 2>&1; then
      continue
    fi
    blob=$(git hash-object -w --no-filters "$proof")
    git update-index --add --cacheinfo "100644,$blob,$name"
  done
  tree=$(git write-tree)
  if [[ "$tree" == "$previous_tree" ]]; then
    exit 0
  fi

  commit=$(git -c commit.gpgsign=false commit-tree "$tree" "${parents[@]}" \
    -m 'Store OpenTimestamps receipts')
  if git push origin "$commit:$evidence_ref"; then
    exit 0
  fi
  sleep "$attempt"
done

echo 'Could not publish receipts to ots-evidence. The run artifact is available for recovery.' >&2
exit 1
