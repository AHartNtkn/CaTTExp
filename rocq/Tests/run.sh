#!/bin/bash
# The tests: run.sh, run.sh slow, or run.sh one GROUP TEST (see main.ml). Build the kernel first (rocq/README.md)
set -e
cd "$(dirname "$0")"
[ ! -f ../env.sh ] || . ../env.sh
out=${OUT:-_build}; mkdir -p "$out"
for f in Common Terms Structures OverStar NotionCases Refused; do
  [ $f.vo -nt $f.v ] && [ $f.vo -nt ../Checker/Check.vo ] && [ $f.vo -nt Common.vo -o $f = Common ] || rocq compile -native-compiler no -w none -Q .. CaTTExp $f.v
done
rocq compile -native-compiler no -w none -Q .. CaTTExp -output-directory "$out" All.v
cp run.ml main.ml "$out"; cd "$out"
ocamlfind ocamlopt -O3 -w -a -package unix -linkpkg kernel.mli kernel.ml run.ml main.ml -o tests
ulimit -s unlimited 2>/dev/null || true
exec ./tests "$@"
