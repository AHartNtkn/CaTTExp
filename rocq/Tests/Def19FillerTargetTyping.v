From CaTTExp.Facts Require Import SharedTermSubstitution.
From CaTTExp.Tests Require Import OverStar Def19TensorShape Def19FillerClassifier Def19FillerRegistry Def19RecordedTensor Def19FillerContextStages Def19FillerParameters.
From CaTTExp.Facts Require Import KernelDecidable CompleteSubstitution SharedArgumentSubstitution.

Local Definition target_context :=
  sg_ctx Def19FillerClassifier.fullness_e ++ Def19TensorShape.terminal_family_context.

Definition generic_target_inference (_ : unit) :=
  infer_kernel_result (compact_filler_registry tt) filler_context
    (Def19FillerContextStages.generic_first_w tt).

Definition generic_target_matches_fixture (_ : unit) :=
  match generic_target_inference tt, prepared_e_type_premise tt 1 2 with
  | inl A, j_tm _ _ expected => eqty (shared_sub_ty opaque_filler_arguments A) expected
  | _, _ => false
  end.

Local Transparent recorded_first.
Theorem target_from_concrete_substitution A :
  definitions_ok (compact_filler_registry tt) ->
  derivable (compact_filler_registry tt)
    (j_tm filler_context (Def19FillerContextStages.generic_first_w tt) A) ->
  derivable (compact_filler_registry tt) (j_sub target_context opaque_filler_arguments filler_context) ->
  derivable (compact_filler_registry tt)
    (j_tm target_context (recorded_first tt) (sub_ty (at_ opaque_filler_arguments) A)).
Proof.
  intros checked template args.
  unfold recorded_first. rewrite shared_sub_tm_eq.
  exact (substitute_complete_term _ checked _ _ _ _ _ args template).
Qed.
