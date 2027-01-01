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

verify_slow_group() {
  local group=$1 index count width projection gate
  local imports=(SlowGroupVerification)
  local proofs=()
  if [[ $group =~ ^[013]$ ]]; then
    if [ "$group" = 1 ]; then
      cat > "$scratch/SlowGroupWidth.v" <<'ROCQ'
From CaTTExpVerification Require Import SlowGroupVerification.
Eval lazy in (length slow_one_gates).
ROCQ
    else
      cat > "$scratch/SlowGroupWidth.v" <<ROCQ
From CaTTExp.Tests Require Import Common TestCorpus.
Eval lazy in (match nth_error (slow_groups tt) $group with
  | Some (_, tests) => length (tests tt)
  | None => 0
  end).
ROCQ
    fi
    width=$(compile "$scratch/SlowGroupWidth.v")
    count=$(sed -nE 's/^ * = ([0-9]+) *$/\1/p' <<< "$width")
    if [[ ! $count =~ ^[1-9][0-9]*$ ]]; then
      echo "Could not determine test count for slow group $group" >&2
      return 1
    fi
    for (( index=0; index<count; index++ )); do
      gate="Slow${group}Case$index"
      echo "Checking slow group $group case $index"
      if [ "$group" = 1 ]; then
        cat > "$scratch/$gate.v" <<ROCQ
From CaTTExp.Tests Require Import Common.
From CaTTExpVerification Require Import SlowGroupVerification.
Theorem verified : nth $index slow_one_gates False.
Proof.
  cbn [slow_one_gates nth app].
  lazymatch goal with |- _ = ?expected => vm_cast_no_check (eq_refl expected) end.
Qed.
ROCQ
      else
        cat > "$scratch/$gate.v" <<ROCQ
From CaTTExp.Tests Require Import Common TestCorpus.
From CaTTExpVerification Require Import SlowGroupVerification.
Theorem verified : stage_case slow_groups $group $index = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
ROCQ
      fi
      compile "$scratch/$gate.v"
      imports+=("$gate")
      proofs+=("exact $gate.verified.")
    done
  else
    for projection in fst snd; do
      gate="Slow${group}Contraction$projection"
      if [ "$projection" = fst ]; then
        echo "Checking slow group $group lift premises"
      else
        echo "Checking slow group $group morphism premises"
      fi
      cat > "$scratch/$gate.v" <<ROCQ
From CaTTExp.Tests Require Import Common TestCorpus.
From CaTTExpVerification Require Import SlowGroupVerification.
Theorem verified :
  ltac:(let gates := slow_contraction_gates $group in
    let passed := eval cbn [$projection] in ($projection gates) in exact (passed = true)).
Proof. vm_cast_no_check (eq_refl true). Qed.
ROCQ
      compile "$scratch/$gate.v"
      imports+=("$gate")
    done
  fi
  cat > "$scratch/SlowGroup$group.v" <<ROCQ
From CaTTExp.Tests Require Import Common TestCorpus VerifiedCorpus CoreSliceMorphisms.
From CaTTExp.Facts Require Import CheckedContractionReuse MorphismContractionComputation.
From CaTTExpVerification Require Import ${imports[*]}.
Local Opaque prepare_contraction prepared_premises_b.
Theorem verified_tests :
  ltac:(let tests := slow_test_list $group in
    exact (mismatched_tests stage_matches_reusing true (tests tt) 0 = [])).
Proof.
ROCQ
  if [ "$group" = 1 ]; then
    cat >> "$scratch/SlowGroup$group.v" <<'ROCQ'
  let cases := mixed_slow_cases 1 in
    change (mismatched_tests stage_matches_reusing true cases 0 = []).
  apply_mixed_stage_gates.
ROCQ
    printf '  - %s\n' "${proofs[@]}" >> "$scratch/SlowGroup$group.v"
  elif [[ $group =~ ^[03]$ ]]; then
    cat >> "$scratch/SlowGroup$group.v" <<ROCQ
  eapply stage_tests_from_checked_cases with (suite := slow_groups) (group := $group) (count := $count).
  - reflexivity.
  - reflexivity.
  - repeat (apply stage_cases_extend || apply stage_cases_empty).
ROCQ
    printf '    + %s\n' "${proofs[@]}" >> "$scratch/SlowGroup$group.v"
  else
    cat >> "$scratch/SlowGroup$group.v" <<ROCQ
  cbn [core_slice_contractions lift_ok mor_ok].
  apply mismatch_chunks_pass.
  - apply contraction_premises_pass_stage. exact Slow${group}Contractionfst.verified.
  - apply contraction_premises_pass_stage. exact Slow${group}Contractionsnd.verified.
ROCQ
  fi
  cat >> "$scratch/SlowGroup$group.v" <<ROCQ
Qed.
Theorem verified_public : mismatched_group $group slow_groups = [].
Proof.
  apply verified_group_from_stage.
  cbn [group_mismatches slow_groups nth_error].
  exact verified_tests.
Qed.
ROCQ
  compile "$scratch/SlowGroup$group.v"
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
slow_verified=
if [ "$#" = 0 ]; then
  cp SlowGroupVerification.v "$scratch/SlowGroupVerification.v"
  compile "$scratch/SlowGroupVerification.v"
  for group in 0 1 {3..7}; do verify_slow_group "$group"; done
  cat >> "$source" <<'ROCQ'
From CaTTExpVerification Require Import SlowGroup0 SlowGroup1 SlowGroup3 SlowGroup4 SlowGroup5 SlowGroup6 SlowGroup7.
Ltac verify_slow_selection n :=
  lazymatch n with
  | 0 => exact SlowGroup0.verified_tests
  | 1 => exact SlowGroup1.verified_tests
  | 3 => exact SlowGroup3.verified_tests
  | 4 => exact SlowGroup4.verified_tests
  | 5 => exact SlowGroup5.verified_tests
  | 6 => exact SlowGroup6.verified_tests
  | 7 => exact SlowGroup7.verified_tests
  | _ => verify_by_reduction n
  end.
ROCQ
elif [ "$suite" = slow_groups ] && [ "$#" = 2 ] && [ "$1" = group ] && [[ $2 =~ ^0*[013-7]$ ]]; then
  slow_verified=${2: -1}
  cp SlowGroupVerification.v "$scratch/SlowGroupVerification.v"
  compile "$scratch/SlowGroupVerification.v"
  verify_slow_group "$slow_verified"
fi
if [ "$#" = 0 ]; then
  suites=("$suite")
  if [ "$suite" = ordinary_groups ]; then suites+=(slow_groups); fi
  for suite in "${suites[@]}"; do
    echo "Checking $suite"
    verify_group=verify_ordinary_group
    expose_groups='cbn [ordinary_groups groups app]'
    if [ "$suite" = slow_groups ]; then
      expose_groups='unfold slow_groups'
      verify_group=verify_slow_selection
    fi
    cat >> "$source" <<ROCQ
Goal mismatched_groups verified_matches ($suite tt) 0 = [].
Proof.
  apply verified_groups_from_stage. $expose_groups.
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
  elif [ -n "$slow_verified" ]; then
    cat >> "$source" <<ROCQ
From CaTTExpVerification Require Import SlowGroup$slow_verified.
Goal mismatched_group $2 $suite = [].
Proof. exact SlowGroup$slow_verified.verified_public. Qed.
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
