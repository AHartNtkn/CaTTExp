#!/bin/bash
# Run right before merging a pull request that touches rocq/, from this
# directory, with the pull request's branch checked out and committed:
#
#   ./premerge.sh          merge current main into the branch, build, push
#   ./premerge.sh 1234     the same, and then merge pull request 1234
#
# Two pull requests that each build alone may not build together, so the build
# has to see main as it is at the merge. The build is incremental: make rebuilds
# the files that changed on either side and everything that depends on them. If
# main moved during the build, the script starts again. It stops at a merge
# conflict and at the first error. It does not run slow-checks.sh.
set -euo pipefail
cd "$(dirname "$0")"
pr=${1:-}
git diff --quiet HEAD || { echo "commit your changes first"; exit 1; }
[ -z "$(git ls-files --others --exclude-standard -- .)" ] || { echo "commit or remove the untracked files in rocq/ first"; exit 1; }
branch=$(git symbolic-ref --short HEAD)
[ "$branch" != main ] || { echo "check out the pull request's branch first"; exit 1; }
[ ! -f env.sh ] || . ./env.sh
jobs=${JOBS:-$(nproc)}
log=$(mktemp)

for attempt in 1 2 3 4 5; do
  git fetch -q origin main
  main=$(git rev-parse FETCH_HEAD)
  git merge --no-edit "$main" || { echo "resolve the conflict, commit, and run this again"; exit 1; }
  rocq makefile -f _RocqProject -o Makefile.rocq 2>/dev/null
  make -s -j"$jobs" -f Makefile.rocq > "$log" 2>&1 ||
    { grep -A12 '^File .*' "$log" | tail -40; echo "the branch does not build with main at $main; log in $log"; exit 1; }
  git fetch -q origin main
  [ "$(git rev-parse FETCH_HEAD)" = "$main" ] || { echo "main moved during the build; again"; continue; }
  git push -q origin "HEAD:$branch"
  echo "builds with main at $main; pushed $branch"
  if [ -n "$pr" ]; then
    # Refused if the pull request's head is not the commit that was built.
    repo=$(git remote get-url origin | sed -E 's#(\.git)?/?$##; s#.*[:/]([^/]+/[^/]+)$#\1#')
    gh api -X PUT "repos/$repo/pulls/$pr/merge" -f sha="$(git rev-parse HEAD)" -f merge_method=merge --jq .message
  fi
  exit 0
done
echo "main moved during five builds; try again later"
exit 1
