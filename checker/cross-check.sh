#!/bin/sh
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
# evaluation (`all-agree`). Run without (LAM-inv), which the Agda mark
# judgment lacks (it does not judge bodies under binders:
# notes/integrated-kernel.md, seam K-I4). Without it the native checker
# rejects exactly the five checks below (four over limits, among them two
# directed rewrites whose gap is filled through (LAM-inv), and one over an
# initial model); any other rejection fails this script. What is not
# exported is listed by KEXPORT_VERBOSE=1.
expected='04-limits.ktt:38
09-lam-inv.ktt:24
09-lam-inv.ktt:40
21-rewrite.ktt:224
21-rewrite.ktt:238'
out=$(./target/release/kcheck --quiet --no-lam-inv --agda-kernel agda/KernelCross.agda \
  vignettes/[012]*.ktt 2>&1) || true
got=$(printf '%s\n' "$out" | grep 'FAILED' | grep -o '[0-9][0-9]-[a-z-]*\.ktt:[0-9]*' | sort)
if [ "$got" != "$expected" ]; then
  echo "kernel export: rejections without (LAM-inv) differ from the expected five:" >&2
  printf '%s\n' "$got" >&2
  exit 1
fi
printf '%s\n' "$out" | grep '^wrote ' || { echo "kernel export: no module written" >&2; exit 1; }
cd agda
LC_ALL=C.UTF-8 agda +RTS -M12G -RTS KcheckCross.agda
LC_ALL=C.UTF-8 agda +RTS -M12G -RTS KernelCross.agda
