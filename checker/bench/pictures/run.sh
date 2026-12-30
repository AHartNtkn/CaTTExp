#!/bin/sh
# Random tests of draw, layers, drag and rewrite (notes/drawn-two-cells.md §8).
# Every file has to end with "0 failed". About a minute.
cd "$(dirname "$0")"
K=${K:-$PWD/../../target/release/kcheck}; D=$(mktemp -d); trap 'rm -rf "$D"' EXIT; cp ../../vignettes/prelude.ktt "$D"
export K D
xargs -P 3 -I{} sh -c 'set -- {}; p=$1; shift; f=$p-$1.ktt; python3 $p.py "$@" "$D/$f" && $K --quiet "$D/$f" | tail -5 | cut -c1-300' <<'L'
drags 11 2 40
drags 12 3 200
drags 13 4 120
drags 14 5 60
rewrites 1 0 0 1 300
rewrites 2 1 1 1 500
rewrites 3 1 0 2 500
rewrites 4 1 1 2 500
rewrites 5 2 1 2 400
rewrites 6 0 2 2 400
rewrites 7 2 2 3 200
rewrites 8 0 1 3 400
loose_drags 1 2 60
loose_drags 2 3 80
loose_drags 3 4 80
loose_drags 4 5 50
loose_rewrites 1 1 1 80
loose_rewrites 2 2 1 150
loose_rewrites 3 3 2 200
loose_rewrites 4 4 2 200
L
