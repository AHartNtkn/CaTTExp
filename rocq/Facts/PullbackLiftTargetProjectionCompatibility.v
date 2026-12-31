(* Compatibility of the chosen pullback lift target with its supplied square. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import FamilyPullbackCommaTyping FamilyPullbackLifts ProductProjectionTyping
  PullbackSquareProjectionCompatibility.

Section LiftTarget.
Context (variance : sign) (side : side) (E S X p t a o : tm).

Local Definition P := pull_sg E S X p t.
Local Definition Q := comma_sg variance side (gen P 0) S (gen P 2).
Local Definition R := comma_sg variance side E X p.
Local Definition W := gen Q 0.
Local Definition T := gen R 0.
Local Definition h := pullback_comma_map variance side E S X p t.
Local Definition b := gen R 2.
Local Definition f := gen Q 2.
Local Definition f_X := thenm W S X f t.
Local Definition comparison := cone_beta R (pullback_comma_args variance side E S X p t) 2.
Local Definition g_E := thenm W T E h a.
Local Definition square := FamilyPullbackLifts.lift_comparison W T E X h a p b f_X o comparison.

Definition pullback_lift_target_projection_compatibility_type :=
  pullback_square_projection_compatibility_type E S X p t W g_E f square.

Definition pullback_lift_target_projection_compatibility :=
  pullback_square_projection_compatibility E S X p t W g_E f square.

Theorem pullback_lift_target_projection_compatibility_typed Σ Γ :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ E star) -> derivable Σ (j_tm Γ S star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ p (mapT E X)) -> derivable Σ (j_tm Γ t (mapT S X)) ->
  derivable Σ (j_tm Γ a (mapT T E)) ->
  derivable Σ (j_tm Γ o (eqm T X (thenm T E X a p) b)) ->
  derivable Σ (j_tm Γ pullback_lift_target_projection_compatibility pullback_lift_target_projection_compatibility_type).
Proof.
  intros registry E_type S_type X_type p_type t_type a_type o_type.
  destruct (family_pullback_comma_typed Σ Γ variance side E S X p t registry E_type S_type X_type p_type t_type)
    as (W_type & T_type & f_type & b_type & h_type & _ & comparison_type).
  pose proof (thenm_typed Σ Γ W S X f t W_type S_type X_type f_type t_type) as f_X_type.
  pose proof (thenm_typed Σ Γ W T E h a W_type T_type E_type h_type a_type) as g_E_type.
  pose proof (FamilyPullbackLifts.lift_comparison_typed Σ Γ W T E X h a p b f_X o comparison
    W_type T_type E_type X_type h_type a_type p_type b_type f_X_type o_type comparison_type) as square_type.
  exact (pullback_square_projection_compatibility_typed E S X p t W g_E f square Σ Γ
    registry E_type S_type X_type p_type t_type W_type g_E_type f_type square_type).
Qed.
End LiftTarget.
