#!/bin/sh
# The second check of kcheck: export the items of the test files to the Rocq
# kernel, and run its table of rules (rocq/Kernel/Rules.v) on them.
#
#   ./cross-check.sh [FILE.ktt…]     default: the numbered vignettes
#   CANON=1 ./cross-check.sh [FILE.ktt…]   also the witnesses of `kcheck --canon`
#
# It fails if an exported item gets another verdict than kcheck's, unless it is
# listed in rocq/Tests/replay-known.txt. What the check does and does not show
# is in README.md, "The second check". An item without an answer in LIMIT
# seconds (default 20) is printed and is not a failure. OUT keeps the exports.
set -e
cd "$(dirname "$0")"
. ../rocq/env.sh
cargo build --release -q 2>/dev/null || cargo build --release      # the second one shows the error
( cd ../rocq && rocq makefile -f _RocqProject -o Makefile.rocq 2>/dev/null && make -j4 -s -f Makefile.rocq Kernel/Notions.vo Checker/Check.vo )      # what Replay.v reads

T=../rocq/Tests; B=$T/_build/replay
mkdir -p "$B"
rocq compile -native-compiler no -w none -Q ../rocq CaTTExp -output-directory "$B" $T/Replay.v
cp $T/share.ml $T/run.ml $T/replay.ml "$B"
bash $T/sharing.sh "$B/kernel.ml"
( cd "$B" && ocamlfind ocamlopt -inline 200 -w -a -package unix -linkpkg share.ml kernel.mli kernel.ml run.ml replay.ml -o replay )

if [ -z "$OUT" ]; then OUT=$(mktemp -d); trap 'rm -rf "$OUT"' EXIT; fi
mkdir -p "$OUT"; rm -f "$OUT"/*.rx "$OUT"/*.txt
# the opaque files that stand alone are checked as files. client.ktt needs an
# implementation of Add, so its lets are exported by its importers, and core.ktt
# needs the prelude's names, so vignette 100 exports its lets (S176).
# trunc1.ktt is read with `Trunc(_, 1)`, so vignette 22 exports its lets
[ $# -gt 0 ] || set -- vignettes/[0-9]*.ktt vignettes/opaque/nat-base.ktt vignettes/opaque/add-v1.ktt vignettes/opaque/add-v2.ktt
ulimit -s unlimited 2>/dev/null || ulimit -s "$(ulimit -H -s)"
export OUT B KNOWN=$T/replay-known.txt
# an export of more than 200 MB needs up to 6 GB, so these run one at a time
# a vignette that kcheck fails on is reported by the corpus check, not here
printf '%s\n' "$@" | xargs -P 4 -I{} sh -c '
  f=$OUT/$(basename "$1" .ktt)
  imp=client.ktt; [ "$1" = vignettes/100-universe.ktt ] && imp=client.ktt,core
  [ "$1" = vignettes/22-trunc.ktt ] && imp=client.ktt,trunc1
  ./target/release/kcheck --quiet ${CANON:+--canon} --rocq "$f.rx" --rocq-imported-lets "$imp" "$1" > /dev/null 2> "$f.export.txt" || true
  if [ ! -s "$f.rx" ]; then echo "$1: nothing was exported"; elif [ "$(stat -c %s "$f.rx")" -gt 200000000 ]; then flock "$OUT/large.lock" "$B/replay" "$f.rx"; else "$B/replay" "$f.rx"; fi > "$f.txt" 2>&1 || echo "$1" >> "$OUT/failed.txt"' _ {}
cat $(ls "$OUT"/*.txt | grep -v 'export.txt\|failed.txt') | grep -v ', 0 known differences, 0 without an answer, 0 with another verdict' || true
echo "not exported:"
cat "$OUT"/*.export.txt | grep '^  ' | sed 's/^ *//' | awk '{ n = $1; $1 = ""; c[$0] += n } END { for (k in c) print "  " c[k] k }' | sort -k1,1nr
cat "$OUT"/*.txt | awk '/items accepted by both/ { a += $2; r += $7; k += $11; u += $14; b += $18 }
  END { print a " items accepted by both, " r " refused by both, " k " known differences, " u " without an answer, " b " with another verdict" }'
cat "$OUT"/*.export.txt | sed -n 's/.*accepted items (\([0-9]*\) of the \([0-9]*\) lets).*/\1 \2/p' | awk '{ e += $1; n += $2 } END { print "lets: " e " of " n " exported (each is an item above, like a check)" }'
if [ -s "$OUT/failed.txt" ]; then echo "no complete result, or another verdict (not all in the totals above):"; sed 's/^/  /' "$OUT/failed.txt"; exit 1; fi
