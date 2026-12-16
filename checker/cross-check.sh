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
cd agda
LC_ALL=C.UTF-8 agda +RTS -M12G -RTS KcheckCross.agda
