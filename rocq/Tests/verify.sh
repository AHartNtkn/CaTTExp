#!/bin/bash
# Check the selected part of the shared corpus inside Rocq.
set -e
suite=ordinary_groups
unfold_suite='ordinary_groups groups app'
if [ "${1-}" = slow ]; then
  suite=slow_groups
  unfold_suite=slow_groups
  shift
fi
scratch=$(mktemp -d)
trap 'rm -rf -- "$scratch"' EXIT
source="$scratch/VerifiedSelection.v"
cat > "$source" <<'ROCQ'
From CaTTExp.Tests Require Import Common TestCorpus VerifiedCorpus.

Ltac verify_groups :=
  lazymatch goal with
  | |- mismatched_groups stage_matches_reusing [] _ = [] => reflexivity
  | |- mismatched_groups stage_matches_reusing (_ :: _) ?n = [] =>
      idtac "Checking group" n;
      apply stage_group_cons; [vm_compute; reflexivity | verify_groups]
  end.
ROCQ

if [ "$suite" = ordinary_groups ]; then
  echo 'From CaTTExp.Tests Require Import Def19TensorRegression.' >> "$source"
fi
if [ "$#" = 0 ]; then
  suites=("$suite")
  if [ "$suite" = ordinary_groups ]; then suites+=(slow_groups); fi
  for suite in "${suites[@]}"; do
    echo "Checking $suite"
    if [ "$suite" = slow_groups ]; then unfold_suite=slow_groups; fi
    cat >> "$source" <<ROCQ
Goal mismatched_groups verified_matches ($suite tt) 0 = [].
Proof.
  apply verified_groups_from_stage. cbn [$unfold_suite].
  verify_groups.
Qed.
ROCQ
  done
elif [ "$#" = 2 ] && [ "$1" = group ] && [[ $2 =~ ^[0-9]+$ ]]; then
  cat >> "$source" <<ROCQ
Goal mismatched_group $2 $suite = [].
Proof.
  let selected := eval cbn [$unfold_suite nth_error] in (nth_error ($suite tt) $2) in
  lazymatch selected with
  | None => fail "No such test group" $2
  | Some _ => idtac
  end.
  apply verified_group_from_stage.
  cbn [group_mismatches $unfold_suite nth_error].
  vm_compute. reflexivity.
Qed.
ROCQ
else
  echo 'Usage: Tests/run.sh verified [slow] [group N]' >&2
  exit 2
fi

rocq compile -native-compiler no -Q .. CaTTExp "$source"
