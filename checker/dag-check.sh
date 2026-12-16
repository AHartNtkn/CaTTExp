#!/bin/sh
# DAG certificates from the native checker, certified by the Agda DAG checker
# at the two-tier side condition (Dag.SoundWith at SupportG ∅ ccV's sideG;
# ledger S62(a)), with mark claims (Dag.MarksCert) for pure checks and (DES)
# premises. Writes agda/KDag*.agda (not in git) and checks them all.
set -e
cd "$(dirname "$0")"
cargo build --release -q
python3 bench/gen.py bench/gen
rm -rf /tmp/kcheck-dag && mkdir -p /tmp/kcheck-dag
./target/release/kcheck --quiet --dagjson /tmp/kcheck-dag \
  vignettes/[01]*.ktt bench/gen/assoc-16.ktt bench/gen/pad-256.ktt > /dev/null
python3 dag_export.py /tmp/kcheck-dag
cd agda
LC_ALL=C.UTF-8 agda +RTS -M12G -RTS KDagAll.agda
