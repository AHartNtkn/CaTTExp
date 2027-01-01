(* Give the full type readback a process with only its own dependencies. *)
From CaTTExp.Tests Require Import Common Def19FillerTargetTyping Def19FillerContextStages Def19FillerRegistry Def19FillerParameters.
From CaTTExp.Facts Require Import SharedArgumentSubstitution.

Definition inferred_success :=
  match generic_target_inference tt with inl _ => true | inr _ => false end.

Definition fixture_readback A :=
  match prepared_e_type_premise tt 1 2 with
  | j_tm _ _ expected => eqty (shared_sub_ty opaque_filler_arguments A) expected
  | _ => false
  end.

Definition rule_result_readback :=
  match rule_tm (compact_filler_registry tt) filler_context (Def19FillerContextStages.generic_first_w tt) with
  | Some (_, A) => fixture_readback A
  | None => false
  end.

Theorem verified_readback : rule_result_readback = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
