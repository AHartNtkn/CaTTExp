(* Both fast verdicts and exhaustion into the total checker are exercised. *)
From CaTTExp.Tests Require Import Common.
From CaTTExp.Facts Require Import KernelDecidable OrderedFastPath.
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

From CaTTExp.Tests Require Import TestCorpus VerifiedCorpus.

Example verified_substitutions : mismatched_group 13 groups = [].
Proof. lazy. reflexivity. Qed.

Example verified_malformed_substitutions : mismatched_group 14 groups = [].
Proof. lazy. reflexivity. Qed.
