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
compile() {
  rocq compile -native-compiler no -Q .. CaTTExp -Q "$scratch" CaTTExpVerification "$1"
}

verify_tensor() {
  # Separate processes release each fully checked gate before the next reduction.
  echo "Checking exact tensor type readback"
  cp Def19TensorReadback.v "$scratch/TensorReadback.v"
  compile "$scratch/TensorReadback.v"
  cp Def19TensorVerification.v "$scratch/TensorVerificationSupport.v"
  compile "$scratch/TensorVerificationSupport.v"
  local gate prepare imports=() proofs=()
  for gate in {0..13}; do
    prepare=
    if [ "$gate" = 3 ]; then prepare='apply stage_fine_public.'; fi
    echo "Checking exact tensor gate $gate"
    cat > "$scratch/TensorGate$gate.v" <<ROCQ
From CaTTExpVerification Require Import TensorVerificationSupport.
Theorem verified : tensor_gate $gate.
Proof.
  cbn [tensor_gate].
  $prepare
  (* The cast avoids a second VM reduction. Rocq validates it at Qed. *)
  lazymatch goal with
  | |- _ = ?expected => vm_cast_no_check (eq_refl expected)
  end.
Qed.
ROCQ
    compile "$scratch/TensorGate$gate.v"
    imports+=("TensorGate$gate")
    proofs+=("TensorGate$gate.verified")
  done
  cat > "$scratch/TensorVerification.v" <<ROCQ
From CaTTExp.Tests Require Import Common TestCorpus VerifiedCorpus Def19TensorRegression.
From CaTTExpVerification Require Import TensorReadback TensorVerificationSupport ${imports[*]}.
Theorem verified_tensor_tests :
  mismatched_tests stage_matches_reusing true (exact_el_tensor_group tt) 0 = [].
Proof. exact (exact_tensor_stage_from_gates ${proofs[*]} verified_readback). Qed.
Theorem verified_tensor_exact : mismatched_group 34 ordinary_groups = [].
Proof.
  apply verified_group_from_stage.
  cbn [group_mismatches ordinary_groups groups app nth_error].
  exact verified_tensor_tests.
Qed.
ROCQ
  compile "$scratch/TensorVerification.v"
}

cat > "$source" <<'ROCQ'
From CaTTExp.Tests Require Import Common TestCorpus VerifiedCorpus.

Ltac verify_by_reduction n := vm_compute; reflexivity.

Ltac verify_groups verify_group :=
  lazymatch goal with
  | |- mismatched_groups stage_matches_reusing [] _ = [] => reflexivity
  | |- mismatched_groups stage_matches_reusing (_ :: _) ?n = [] =>
      idtac "Checking group" n;
      apply stage_group_cons; [verify_group n | verify_groups verify_group]
  end.
ROCQ

if [ "$suite" = ordinary_groups ]; then
  echo 'From CaTTExp.Tests Require Import Def19TensorRegression.' >> "$source"
  if [ "$#" = 0 ] || { [ "$#" = 2 ] && [ "$1" = group ] && [[ $2 =~ ^0*34$ ]]; }; then
    verify_tensor
    cat >> "$source" <<'ROCQ'
From CaTTExpVerification Require Import TensorVerification.
Ltac verify_ordinary_group n :=
  lazymatch n with
  | 34 => exact verified_tensor_tests
  | _ => verify_by_reduction n
  end.
ROCQ
  fi
fi
if [ "$#" = 0 ]; then
  suites=("$suite")
  if [ "$suite" = ordinary_groups ]; then suites+=(slow_groups); fi
  for suite in "${suites[@]}"; do
    echo "Checking $suite"
    verify_group=verify_ordinary_group
    if [ "$suite" = slow_groups ]; then
      unfold_suite=slow_groups
      verify_group=verify_by_reduction
    fi
    cat >> "$source" <<ROCQ
Goal mismatched_groups verified_matches ($suite tt) 0 = [].
Proof.
  apply verified_groups_from_stage. cbn [$unfold_suite].
  verify_groups $verify_group.
Qed.
ROCQ
  done
elif [ "$#" = 2 ] && [ "$1" = group ] && [[ $2 =~ ^[0-9]+$ ]]; then
  if [ "$suite" = ordinary_groups ] && [[ $2 =~ ^0*34$ ]]; then
    cat >> "$source" <<ROCQ
Goal mismatched_group $2 $suite = [].
Proof. exact verified_tensor_exact. Qed.
ROCQ
  else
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
  fi
else
  echo 'Usage: Tests/run.sh verified [slow] [group N]' >&2
  exit 2
fi

compile "$source"
