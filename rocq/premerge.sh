#!/bin/bash
# Run right before merging a pull request that touches rocq/, from this
# directory, with the pull request's branch checked out and committed:
#
#   ./premerge.sh          merge current main into the branch, build, push
#
# It does not merge the pull request. Merge it at once afterwards, if its
# review has passed.
#
# Two pull requests that each build alone may not build together, so the build
# has to see main as it is at the merge. The build is incremental: make rebuilds
# the files that changed on either side and everything that depends on them. If
# rocq/ on main moved during the build, the script starts again; other changes on
# main are merged without a build. It stops at a merge
# conflict and at the first error.
set -euo pipefail
cd "$(dirname "$0")"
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
  python3 check_project.py || exit 1
  rocq makefile -f _RocqProject -o Makefile.rocq 2>/dev/null
  make -s -j"$jobs" -f Makefile.rocq > "$log" 2>&1 ||
    { grep -A12 '^File .*' "$log" | tail -40; echo "the branch does not build with main at $main; log in $log"; exit 1; }
  git fetch -q origin main
  new=$(git rev-parse FETCH_HEAD)
  git diff --quiet "$main" "$new" -- . || { echo "rocq/ on main moved during the build; again"; continue; }
  git merge --no-edit "$new" || { echo "resolve the conflict, commit, and run this again"; exit 1; }
  git push -q origin "HEAD:$branch"
  echo "builds with main at $new; pushed $branch. Merge the pull request now, before main moves"
  exit 0
done
echo "rocq/ on main moved during five builds; try again later"
exit 1
