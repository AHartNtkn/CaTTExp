#!/bin/sh
# Replay kcheck's verdicts in Rocq: every exported coherence head and mark
# verdict, and the claims of the integrated-kernel export whose terms use only
# coherences and (DES). cross-check.sh does the whole kernel export in Agda
# until the Rocq kernel has the other formers (notes/port-scope.md, R9).
# Needs the Rocq version pinned in rocq/cattexp.opam on PATH.
set -e
cd "$(dirname "$0")"
cargo build --release -q
python3 bench/gen.py bench/gen
./target/release/kcheck --quiet --agda agda/KcheckCross.agda \
  vignettes/[0-9]*.ktt bench/gen/assoc-16.ktt bench/gen/pad-16.ktt > /dev/null
out=$(./target/release/kcheck --quiet --agda-kernel agda/KernelCross.agda \
  vignettes/[0-9]*.ktt 2>&1) || true
if printf '%s\n' "$out" | grep 'FAILED'; then
  echo "kernel export: native rejections" >&2
  exit 1
fi
printf '%s\n' "$out" | grep '^wrote ' || { echo "kernel export: no module written" >&2; exit 1; }
cd ../rocq
rocq makefile -f _RocqProject -o Makefile.rocq
make -s -f Makefile.rocq -j"$(nproc)"
python3 cross_check.py ../checker/agda/KcheckCross.agda > KcheckCross.v
python3 cross_des.py ../checker/agda/KernelCross.agda > DesCross.v
rocq compile -Q . CaTTExp KcheckCross.v &
pure=$!
rocq compile -Q . CaTTExp DesCross.v
wait "$pure"
echo "Rocq agrees with every replayed verdict"
