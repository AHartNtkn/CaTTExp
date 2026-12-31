#!/bin/sh
# Export native checker judgments and compare the extracted verified verdicts.
#
#   ./cross-check.sh [FILE.ktt…]     default: the numbered vignettes
#   CANON=1 ./cross-check.sh [FILE.ktt…]   also the witnesses of kcheck --canon
#
# A timeout is reported without a verdict. Missing exports, missing selections,
# and unexpected verdict differences fail the run. OUT retains the reports.
set -e
cd "$(dirname "$0")"
. ../rocq/env.sh
T=../rocq/Tests; B=$T/_build/replay

if [ -z "$OUT" ]; then
  OUT=$(mktemp -d)
  trap 'rm -rf -- "$OUT"' EXIT
else
  mkdir -p -- "$OUT"
  OUT=$(realpath -- "$OUT")
  lock=$OUT/.cross-check-lock
  if ! mkdir -- "$lock"; then
    printf '%s: could not reserve the output directory\n' "$OUT" >&2
    exit 2
  fi
  trap 'rmdir -- "$lock"' EXIT
  existing=$(find "$OUT" -mindepth 1 -maxdepth 1 ! -name .cross-check-lock -print -quit)
  if [ -n "$existing" ]; then
    printf '%s: OUT must be an empty directory\n' "$OUT" >&2
    exit 2
  fi
fi
# These opaque files stand alone. Other imported lets are exported by their importers.
[ $# -gt 0 ] || set -- vignettes/[0-9]*.ktt vignettes/opaque/nat-base.ktt vignettes/opaque/add-v1.ktt vignettes/opaque/add-v2.ktt
if ! printf '%s\n' "$@" | awk -F/ '{ name = $NF; sub(/[.]ktt$/, "", name); if (seen[name]++) exit 1 }'; then
  echo 'Vignette filenames must have distinct basenames' >&2
  exit 2
fi
case ${ONLY+x}:$ONLY in
  x:|x:,*|x:*,,*|x:*,) echo 'ONLY must contain comma-separated judgment names' >&2; exit 2;;
esac
cargo build --release -q 2>/dev/null || cargo build --release
make -C ../rocq -j4 -s replay
ulimit -s unlimited 2>/dev/null || ulimit -s "$(ulimit -H -s)"
if [ -n "${MEM-}" ]; then
  case $MEM in *[!0-9]*|0) echo 'MEM must be a positive integer in GB' >&2; exit 2;; esac
  ulimit -v "$((MEM * 1024 * 1024))"
fi
export OUT B
# Large exports share a lock since each can use several GB.
# Expected native refusals are successful kcheck tests and still produce R records.
printf '%s\0' "$@" | xargs -0 -P 4 -I{} sh -c '
  run_file() {
    imp=client.ktt
    [ "$1" = vignettes/100-universe.ktt ] && imp=client.ktt,core
    [ "$1" = vignettes/22-trunc.ktt ] && imp=client.ktt,trunc1
    status=0
    ./target/release/kcheck --quiet ${CANON:+--canon} --rocq "$f.rx" --rocq-imported-lets "$imp" "$1" \
      > "$f.native" 2> "$f.export.txt" || status=$?
    if [ "$status" -ne 0 ]; then
      printf "%s: kcheck exited with status %s\n" "$1" "$status"
      cat "$f.native" "$f.export.txt"
      return 1
    fi
    if [ ! -s "$f.rx" ] || ! grep -q "^[KR] " "$f.rx"; then
      printf "%s: no judgments were exported\n" "$1"
      return 1
    fi
    if [ "${ONLY+x}" = x ]; then
      awk -v names="$ONLY" "
        BEGIN { n = split(names, names_by_index, \",\"); for (i = 1; i <= n; i++) wanted[names_by_index[i]] = 1 }
        /^[KR] / && \$2 in wanted && !found[\$2]++ { print \$2 }
      " "$f.rx" > "$f.selected" || return 1
      [ -s "$f.selected" ] || return 0
      ONLY=$(paste -sd , "$f.selected")
      export ONLY
    fi
    if [ "$(stat -c %s "$f.rx")" -gt 200000000 ]; then
      flock "$OUT/large.lock" "$B/replay" "$f.rx"
    else
      "$B/replay" "$f.rx"
    fi
  }

  f=$OUT/$(basename "$1" .ktt)
  if [ "${ONLY+x}" = x ]; then : > "$f.selected"; fi
  run_file "$1" > "$f.txt" 2>&1 || printf "%s\n" "$1" >> "$OUT/failed.txt"
' _ {}

reports() {
  for report in "$OUT"/*.txt; do
    case $report in
      *.export.txt | */failed.txt) ;;
      *) cat "$report";;
    esac
  done
}

reports | grep -v ', 0 without an answer, 0 with another verdict' || true
echo 'not exported:'
awk '/^  / { n = $1; $1 = ""; c[$0] += n } END { for (k in c) print "  " c[k] k }' "$OUT"/*.export.txt | sort -k1,1nr
reports | awk '
  /[.]rx: [0-9]+ items accepted by both, [0-9]+ refused by both, [0-9]+ without an answer, [0-9]+ with another verdict/ {
    sub(/^.*[.]rx: /, "")
    a += $1; r += $6; u += $10; b += $14
  }
  /[.]rx: [0-9]+ opaque definitions admitted$/ { sub(/^.*[.]rx: /, ""); d += $1 }
  END {
    print a+0 " items accepted by both, " r+0 " refused by both, " u+0 " without an answer, " b+0 " with another verdict"
    print d+0 " opaque definitions admitted"
  }'
sed -n 's/.*accepted items (\([0-9]*\) of the \([0-9]*\) lets).*/\1 \2/p' "$OUT"/*.export.txt |
  awk '{ e += $1; n += $2 } END { print "lets: " e+0 " of " n+0 " exported" }'

missing=0
if [ "${ONLY+x}" = x ]; then
  awk '
    BEGIN { n = split(ENVIRON["ONLY"], names, ",") }
    { found[$0] = 1 }
    END {
      for (i = 1; i <= n; i++)
        if (!found[names[i]]++) {
          print "Requested judgment was not exported: " names[i]
          missing = 1
        }
      exit missing
    }
  ' "$OUT"/*.selected >&2 || missing=1
fi
if [ -s "$OUT/failed.txt" ]; then
  echo 'no complete result, or another verdict (see per-file reports above):' >&2
  sed 's/^/  /' "$OUT/failed.txt" >&2
  exit 1
fi
exit "$missing"
