(* Decide kernel judgments with the ordered evaluator and complete side checks. *)
From CaTTExp.Checker Require Import Check.
From CaTTExp.Facts Require Import NaturalityCheckComplete OrderedFastPath PlacementDepthComplete.

Definition check_kernel (Σ : list opaque) (J : judgment) : result_ :=
  check_ordered_fast Σ first_or_last_depth_b any_signature_depth_b displayed_natural_depth_b J.

Definition check_kernel_b (Σ : list opaque) (J : judgment) : bool :=
  match check_kernel Σ J with fine => true | _ => false end.

Definition infer_kernel_result (Σ : list opaque) (Γ : list ty) (t : tm) : ty + result_ :=
  infer_ordered_fast Σ first_or_last_depth_b any_signature_depth_b displayed_natural_depth_b Γ t.

Definition infer_kernel (Σ : list opaque) (Γ : list ty) (t : tm) : option ty :=
  match infer_kernel_result Σ Γ t with inl A => Some A | inr _ => None end.

Theorem check_kernel_correct Σ J :
  definitions_ok Σ ->
  match check_kernel Σ J with
  | fine => derivable Σ J
  | no_rule _ | other_type _ _ _ | side_fails _ => ~ derivable Σ J
  | rank_blocked _ _ | out_of_fuel => False
  end.
Proof.
  intro checked.
  exact (check_ordered_fast_correct Σ first_or_last_depth_b any_signature_depth_b displayed_natural_depth_b
    first_or_last_depth_b_spec any_signature_depth_b_spec displayed_natural_depth_b_spec checked J).
Qed.

Theorem check_kernel_b_spec Σ J :
  definitions_ok Σ -> (check_kernel_b Σ J = true <-> derivable Σ J).
Proof.
  intro checked. pose proof (check_kernel_correct Σ J checked) as correct.
  unfold check_kernel_b. destruct (check_kernel Σ J); cbn in *; intuition congruence.
Qed.

Theorem infer_kernel_result_correct Σ Γ t :
  definitions_ok Σ ->
  match infer_kernel_result Σ Γ t with
  | inl A => forall B, derivable Σ (j_tm Γ t B) <-> B = A
  | inr (fine | rank_blocked _ _ | out_of_fuel) => False
  | inr _ => forall B, ~ derivable Σ (j_tm Γ t B)
  end.
Proof.
  intro checked.
  exact (infer_ordered_fast_correct Σ first_or_last_depth_b any_signature_depth_b displayed_natural_depth_b
    first_or_last_depth_b_spec any_signature_depth_b_spec displayed_natural_depth_b_spec checked Γ t).
Qed.

Theorem infer_kernel_spec Σ Γ t A :
  definitions_ok Σ -> (infer_kernel Σ Γ t = Some A <-> derivable Σ (j_tm Γ t A)).
Proof.
  intro checked. pose proof (infer_kernel_result_correct Σ Γ t checked) as correct.
  unfold infer_kernel. destruct (infer_kernel_result Σ Γ t) as [B|failure]; cbn in *.
  - rewrite (correct A). intuition congruence.
  - destruct failure; [contradiction| | | |contradiction|contradiction];
      specialize (correct A); intuition congruence.
Qed.
