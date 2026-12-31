(* The base component and equation of the chosen pullback lift. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import FamilyPullbackCommaTyping FamilyPullbackLifts FibrationCommaFormation
  LiftBaseEquation ProductProjectionTyping PullbackFormation FibrationUnaryWhiskering.
Import ListNotations.

Local Lemma cel_eta c : Cel (hom_of c) (term c) = c.
Proof. destruct c; reflexivity. Qed.

Local Lemma post_lift_cell_hom variance side W E S a b ell p :
  hom_of (postc (celv variance side W E a b ell) S p) =
  view (arrv variance side W S (thenm W E S a p) (thenm W E S b p)).
Proof. destruct variance, side; reflexivity. Qed.

Local Lemma post_lift_cell_cel variance side W E S a b ell p :
  celv variance side W S (thenm W E S a p) (thenm W E S b p)
    (post_lift_cell variance side W E S a b ell p) =
  postc (celv variance side W E a b ell) S p.
Proof.
  unfold celv at 1. unfold post_lift_cell.
  rewrite <- (post_lift_cell_hom variance side W E S a b ell p).
  apply cel_eta.
Qed.

Local Lemma base_equation_is_lift_ty variance side W E S a b ell p f k phi :
  lift_base_equation_type variance side W S (thenm W E S a p) (thenm W E S b p) f k phi
    (post_lift_cell variance side W E S a b ell p) =
  lift_ty variance side E S p W a f phi 3 b k ell (var 0) (var 0).
Proof.
  unfold lift_base_equation_type, lift_ty.
  rewrite post_lift_cell_cel.
  reflexivity.
Qed.

Section Pullback.
Context (variance : sign) (side : side) (E S X p t a o : tm).

Local Definition P := pull_sg E S X p t.
Local Definition B := gen P 0.
Local Definition q := gen P 2.
Local Definition Q := comma_sg variance side B S q.
Local Definition W := gen Q 0.
Local Definition g := gen Q 1.
Local Definition f := gen Q 2.
Local Definition phi := gen Q 3.
Local Definition R := comma_sg variance side E X p.
Local Definition target := pullback_lift_target variance side E S X p t a o.
Local Definition target_over := pullback_lift_target_over variance side E S X p t a o.
Local Definition source_base := thenm W B S g q.
Local Definition target_base := thenm W B S target q.

Definition pullback_lift_base_arrow :=
  lift_base_arrow variance side W S source_base target_base f target_over phi.

Definition pullback_lift_base_agreement_type ell :=
  eqT (arrv variance side W S source_base target_base)
    (post_lift_cell variance side W B S g target ell q) pullback_lift_base_arrow.

Definition pullback_lift_equation ell agreement :=
  lift_base_equation variance side W S source_base target_base f target_over phi
    (post_lift_cell variance side W B S g target ell q) agreement.

Theorem pullback_lift_base_equation_typed Σ Γ :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ E star) ->
  derivable Σ (j_tm Γ S star) ->
  derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ p (mapT E X)) ->
  derivable Σ (j_tm Γ t (mapT S X)) ->
  derivable Σ (j_tm Γ a (mapT (gen R 0) E)) ->
  derivable Σ (j_tm Γ o (eqm (gen R 0) X (thenm (gen R 0) E X a p) (gen R 2))) ->
  derivable Σ (j_tm Γ pullback_lift_base_arrow (arrv variance side W S source_base target_base)) /\
  forall ell agreement,
    derivable Σ (j_tm Γ ell (arrv variance side W B g target)) ->
    derivable Σ (j_tm Γ agreement (pullback_lift_base_agreement_type ell)) ->
    derivable Σ (j_tm Γ (pullback_lift_equation ell agreement)
      (lift_ty variance side B S q W g f phi 3 target target_over ell (var 0) (var 0))).
Proof.
  intros registry total source base projection change_base lift lift_over.
  pose proof (pull_typed Σ Γ E S X p t registry total source base projection change_base) as B_type.
  destruct (pull_second_projection_and_cell_typed Σ Γ E S X p t registry total source base projection change_base)
    as [q_type _].
  destruct (fibration_comma_typed Σ Γ variance side B S q registry B_type source q_type)
    as (W_type & g_type & f_type & phi_type).
  destruct (family_pullback_lift_targets_typed Σ Γ variance side E S X p t a o registry
    total source base projection change_base lift lift_over) as (target_type & target_over_type & _).
  pose proof (thenm_typed Σ Γ W B S g q W_type B_type source g_type q_type) as source_base_type.
  pose proof (thenm_typed Σ Γ W B S target q W_type B_type source target_type q_type) as target_base_type.
  split.
  - exact (lift_base_arrow_typed Σ Γ variance side W S source_base target_base f target_over
      phi W_type source source_base_type target_base_type f_type target_over_type phi_type).
  - intros ell agreement ell_type agreement_type.
    pose proof (post_lift_cell_typed Σ Γ variance side W B S g target ell q registry
      W_type B_type source g_type target_type ell_type q_type) as projected_type.
    pose proof (lift_base_equation_typed Σ Γ variance side W S source_base target_base f target_over phi
      (post_lift_cell variance side W B S g target ell q) agreement W_type source
      source_base_type target_base_type f_type target_over_type phi_type projected_type agreement_type)
      as typed.
    unfold pullback_lift_equation.
    rewrite <- base_equation_is_lift_ty.
    exact typed.
Qed.
End Pullback.
