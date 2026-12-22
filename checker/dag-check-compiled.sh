#!/bin/sh
# Like dag-check.sh, but the certified checker is compiled by GHC and run,
# instead of evaluated by `refl`. It includes the heads dag-check.sh skips
# (contexts of more than 64 entries, e.g. the 128-ary associator). See
# dag_compiled.py for what this trusts.
#   sh dag-check-compiled.sh [FILE.ktt ...]
set -e
cd "$(dirname "$0")"
cargo build --release -q
python3 bench/gen.py bench/gen
rm -rf /tmp/kcheck-dag /tmp/kdag-run && mkdir -p /tmp/kcheck-dag
[ $# -gt 0 ] || set -- vignettes/[01]*.ktt bench/gen/assoc-16.ktt bench/gen/assoc-128.ktt bench/gen/pad-256.ktt
./target/release/kcheck --quiet --dagjson /tmp/kcheck-dag "$@" > /dev/null
python3 dag_export.py /tmp/kcheck-dag --max-ctx 100000
python3 dag_compiled.py /tmp/kdag-run
cd /tmp/kdag-run
LC_ALL=C.UTF-8 agda --compile --ghc-flag=-O1 KDagRun.agda > build.log || { tail -20 build.log; exit 1; }
time ./KDagRun
