#!/bin/bash
# run.sh TestFile [index] [depth] : extracts [tests] of the file and runs it
. /tmp/env; cd /tmp/kn; f=$1; shift
rocq compile -Q . CaTTExp $f.v 2>&1 | grep -A12 Error && exit 1
cat > Ext.v <<X
From CaTTExp Require Import $f.
From Stdlib Require Extraction.
From Stdlib Require Import ExtrOcamlBasic ExtrOcamlNatInt.
Set Warnings "-extraction".
Extraction "/tmp/kn/ml/k.ml" tests rule_tm side_b eqty eqtm eqentry result_ fine.
X
rocq compile -Q . CaTTExp Ext.v 2>&1 | grep -A5 Error
cd ml; ocamlfind ocamlopt -O3 -package unix -linkpkg -w -a k.mli k.ml d.ml -o t 2>&1 | grep -v -i warning | head -20
timeout 100 ./t "$@" > out.txt 2>&1; awk '/: ok/{c++;next}{print} END{print c " ok"}' out.txt | head -${N:-40} | cut -c1-${W:-900}
