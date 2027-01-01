(* Both fast verdicts and exhaustion into the total checker are exercised. *)
From CaTTExp.Tests Require Import Common.
From CaTTExp.Facts Require Import KernelDecidable OrderedFastPath RegistrySound.
From CaTTExp.Checker Require Import Registry.
From CaTTExp.Facts Require Import PlacementDepthComplete NaturalityCheckComplete.

Local Definition refusal := j_tm [] (var 0) star.
Local Definition run_at :=
  check_ordered_with_fast_depth [] first_or_last_depth_b any_signature_depth_b displayed_natural_depth_b.

Local Definition stage_at :=
  check_ordered_stage [] first_or_last_depth_b any_signature_depth_b displayed_natural_depth_b.

Example fast_stage_completes_at_depth_one :
  stage_at 1 (j_ctx []) = fine /\ stage_at 1 refusal = no_rule refusal.
Proof. lazy. auto. Qed.

Example fast_stage_certifies_earlier_declarations :
  stage_at 4 (j_ctx [star; star]) = fine.
Proof. lazy. reflexivity. Qed.

Example fast_stage_exhausts_at_depth_zero :
  stage_at 0 (j_ctx []) = out_of_fuel /\ stage_at 0 refusal = out_of_fuel.
Proof. lazy. auto. Qed.

Example fast_path_verdicts :
  run_at 1 (j_ctx []) = fine /\ run_at 1 refusal = no_rule refusal.
Proof. lazy. auto. Qed.

Example exhausted_fast_path_verdicts :
  run_at 0 (j_ctx []) = fine /\ run_at 0 refusal = no_rule refusal.
Proof. lazy. auto. Qed.

Example verified_kernel_infers_a_variable :
  infer_kernel [] [star] (var 0) = Some star.
Proof. lazy. reflexivity. Qed.

Example registered_operation_infers_with_repeated_arguments :
  let args := [var 0; var 0] in
  infer_kernel_result [] [star; star] (op 2 args) =
  inl (sub_ty (at_ args) (snd (kernel_symbol 2))).
Proof. lazy. reflexivity. Qed.

Example registered_operation_refuses_an_out_of_scope_argument :
  infer_kernel_result [] [star; star] (op 2 [var 2; var 0]) =
  inr (no_rule (j_tm [star; star] (var 2) star)).
Proof. lazy. reflexivity. Qed.

Local Definition opaque_identity :=
  Opaque [star] (maps [var 0] (var 0)) (id_ob (var 0)).

Example checked_opaque_operation_infers_in_its_arity :
  check_kernel_definition [] opaque_identity = registry_ok /\
  infer_kernel_result [opaque_identity] [star] (op symbol_count [var 0]) =
  inl (maps [var 0] (var 0)).
Proof. split; lazy; reflexivity. Qed.

From CaTTExp.Tests Require Import TestCorpus VerifiedCorpus.

Example verified_substitutions : mismatched_group 13 groups = [].
Proof. lazy. reflexivity. Qed.

Example verified_malformed_substitutions : mismatched_group 14 groups = [].
Proof. lazy. reflexivity. Qed.
