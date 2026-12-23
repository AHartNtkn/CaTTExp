#!/bin/sh
# Checks that take minutes and are not in _RocqProject. Run after a build, from this directory.
# Needs about nine minutes on one core, for Kernel/BrepPhiHigherCells.v.
set -e
rocq compile -w none -Q . CaTTExp Kernel/BrepPhiHigherCells.v
echo "slow checks passed"
