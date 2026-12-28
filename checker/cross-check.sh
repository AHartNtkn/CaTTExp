#!/bin/sh
# This compares with the older kernel, which is archived. It says nothing about
# the rules added since: the signature rules of the sheet's section 6 and the
# rules for cells of type ≡ are not exported (README.md).
# Cross-check the native 𝔉 port against the certified Agda checker (ledger
# S62(b)): export every coherence head of the vignettes and of two bench
# files, with this checker's verdicts, and let Agda prove each verdict by
# evaluation (SupportG ∅ ccV's sideG, and CheckWith at sideG on the whole
# head), and every inv/ps verdict on the pure subterms of accepted checks
# against Gray/MarksG ∅ ccV (spec §3.2–3.3 at the same side condition).
set -e
cd "$(dirname "$0")"
cargo build --release -q
python3 bench/gen.py bench/gen
./target/release/kcheck --quiet --agda agda/KcheckCross.agda \
  vignettes/[0-9]*.ktt bench/gen/assoc-16.ktt bench/gen/pad-16.ktt > /dev/null
# The integrated kernel (CaTTExp.Kernel; blind spot 5, ledger S77): every
# accepted check of the vignettes whose syntax the Agda kernel has, as
# `checks Γ t A`, and every inv verdict on its subterms, proved by
# evaluation (`all-agree`), and every `fail` item the native checker
# rejects after elaborating its term, as `not (checks Γ t A)` (negative
# controls, ledger S77(g)). The Agda mark judgment has (LAM-inv)
# (CaTTExp.Gray.MarksBGL, S77(a)), so the run uses the native checker's
# full mark rules and every vignette check must be accepted; any
# rejection fails this script. What is not exported is listed by
# KEXPORT_VERBOSE=1.
out=$(./target/release/kcheck --quiet --agda-kernel agda/KernelCross.agda \
  vignettes/[0-9]*.ktt 2>&1) || true
got=$(printf '%s\n' "$out" | grep 'FAILED' | grep -o '[0-9][0-9]-[a-z-]*\.ktt:[0-9]*' | sort)
if [ -n "$got" ]; then
  echo "kernel export: native rejections:" >&2
  printf '%s\n' "$got" >&2
  exit 1
fi
printf '%s\n' "$out" | grep '^wrote ' || { echo "kernel export: no module written" >&2; exit 1; }
cd agda
LC_ALL=C.UTF-8 agda +RTS -M12G -RTS KcheckCross.agda
LC_ALL=C.UTF-8 agda +RTS -M12G -RTS KernelCross.agda
