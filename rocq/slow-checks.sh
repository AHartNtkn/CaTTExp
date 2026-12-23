#!/bin/sh
# Checks that take minutes and are not in _RocqProject. Run after a build, from this directory.
# Uses up to five processes, and needs about four minutes on four cores, then about
# nine more for Kernel/BrepPhiHigherCells.v on one.
set -e
one() { rocq compile -w none -Q . CaTTExp "Naturality/LidThree$1.v"; }
pids=
for part in CheckTwo CheckPsi CheckNext CheckLid CheckFiller; do one $part & pids="$pids $!"; done
for pid in $pids; do wait "$pid"; done
one Typed
rocq compile -w none -Q . CaTTExp Kernel/BrepPhiHigherCells.v
echo "slow checks passed"
