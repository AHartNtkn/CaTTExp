(* The normalized base arrow and square paths of a chosen pullback lift. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import DirectedArrowEquality FamilyPullbackCommaTyping FamilyPullbackLifts FibrationCommaFormation
  FibrationUnaryWhiskering LiftBaseEquation LiftBasePostcomposition LiftEndpointNormalization PullbackSquarePastingLaws
  ProductProjectionTyping PullbackArrowSquareTransport PullbackFormation PullbackLiftBaseEquation
  PullbackLiftTargetPathComparison PullbackLiftTargetProjectionCompatibility PullbackLiftTotalArrow
  PullbackSquareProjectionCompatibility Presupposition ResultTypeFormation SelfPullCellCoherences SelfPullPasteFormation SelfPullSupportingCoherences
  SphereBridgeTyping.
Import ListNotations.

Section BaseNormalization.
Context (variance : sign) (side : side) (E S X p t a o : tm).
Local Definition P := pull_sg E S X p t.
Local Definition B := gen P 0.
Local Definition e := gen P 1.
Local Definition q := gen P 2.
Local Definition Q := comma_sg variance side B S q.
Local Definition R := comma_sg variance side E X p.
Local Definition W := gen Q 0.
Local Definition T := gen R 0.
Local Definition g := gen Q 1.
Local Definition f := gen Q 2.
Local Definition phi := gen Q 3.
Local Definition target := pullback_lift_target variance side E S X p t a o.
Local Definition beta := pullback_lift_target_over variance side E S X p t a o.
Local Definition base_arrow := pullback_lift_base_arrow variance side E S X p t a o.
Local Definition leg_E k := thenm W B E k e.
Local Definition leg_S k := thenm W B S k q.
Local Definition point_E k := thenm W E X (leg_E k) p.
Local Definition point_S k := thenm W S X (leg_S k) t.
Local Definition f_X := thenm W S X f t.
Local Definition source_in := post_lift_cell variance side W S X (leg_S g) f phi t.
Local Definition e_X := thenm B E X e p.
Local Definition q_X := thenm B S X q t.
Local Definition pref_E k := thenm W B X k e_X.
Local Definition pref_S k := thenm W B X k q_X.
Local Definition square_path k :=
  three (mH W X) (point_E k) (pref_E k) (pref_S k) (point_S k)
    (assoc3 W B E X k e p) (wh W B X k e_X q_X (gen P 3)) (assoc3 W B S X k q t).

Definition pullback_lift_source_square := square_path g.
Definition pullback_lift_target_square_path := square_path target.

Definition pullback_lift_base_post_beta :=
  term (postc (Cel (Hm W S (leg_S target) f) beta) X t).

Local Definition adjusted :=
  pullback_comma_cell variance side W B E S X g e q p t (gen P 3) f phi.

Definition pullback_lift_adjusted_normalization_type :=
  lift_source_normalization_type variance side W X (point_E g) (point_S g) f_X pullback_lift_source_square source_in.

Lemma pullback_lift_adjusted_normalization_shape :
  pullback_lift_adjusted_normalization_type =
  eqT (arrv variance side W X (point_E g) f_X) adjusted
    (PullbackLiftTotalArrow.move_lift_leg variance side W X (point_S g) f_X (point_E g) f_X
      pullback_lift_source_square (reflT (mapT W X) f_X) source_in).
Proof.
  cbv [pullback_lift_adjusted_normalization_type lift_source_normalization_type adjusted pullback_comma_cell
    pullback_lift_source_square square_path three point_E point_S leg_E leg_S pref_E pref_S e_X q_X source_in].
  reflexivity.
Qed.

Definition pullback_lift_adjusted_normalization :=
  lift_source_normalization variance side W X (point_E g) (point_S g) f_X pullback_lift_source_square source_in.

Local Definition projected := post_lift_cell variance side W S X (leg_S g) (leg_S target) base_arrow t.
Local Definition normalized :=
  lift_base_arrow variance side W X (point_S g) (point_S target) f_X pullback_lift_base_post_beta source_in.
Local Definition result :=
  PullbackLiftTotalArrow.move_lift_leg variance side W X (point_S g) f_X (point_S g) (point_S target)
    (reflT (mapT W X) (point_S g)) pullback_lift_base_post_beta source_in.

Definition pullback_lift_base_normalization_type :=
  eqT (arrv variance side W X (point_S g) (point_S target)) projected result.
Definition pullback_lift_base_normalization :=
  directed_arrow_equality_chain variance side W X (point_S g) (point_S target) projected normalized result
    (lift_base_postcomposition variance side W S X (leg_S g) (leg_S target) f beta phi t)
    (lift_target_normalization variance side W X (point_S g) (point_S target) f_X pullback_lift_base_post_beta source_in).

Local Lemma square_path_typed Σ Γ k :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ B star) -> derivable Σ (j_tm Γ E star) ->
  derivable Σ (j_tm Γ S star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ k (mapT W B)) ->
  derivable Σ (j_tm Γ e (mapT B E)) -> derivable Σ (j_tm Γ q (mapT B S)) ->
  derivable Σ (j_tm Γ p (mapT E X)) -> derivable Σ (j_tm Γ t (mapT S X)) ->
  derivable Σ (j_tm Γ (gen P 3) (eqm B X e_X q_X)) ->
  derivable Σ (j_tm Γ (square_path k) (eqm W X (point_E k) (point_S k))).
Proof.
  intros registry W_type B_type E_type S_type X_type k_type e_type q_type p_type t_type square_type.
  pose proof (thenm_typed Σ Γ W B E k e W_type B_type E_type k_type e_type) as leg_E_type.
  pose proof (thenm_typed Σ Γ W B S k q W_type B_type S_type k_type q_type) as leg_S_type.
  pose proof (thenm_typed Σ Γ B E X e p B_type E_type X_type e_type p_type) as e_X_type.
  pose proof (thenm_typed Σ Γ B S X q t B_type S_type X_type q_type t_type) as q_X_type.
  unfold square_path.
  apply three_typed; try assumption.
  - exact (thenm_typed Σ Γ W E X (leg_E k) p W_type E_type X_type leg_E_type p_type).
  - exact (thenm_typed Σ Γ W B X k e_X W_type B_type X_type k_type e_X_type).
  - exact (thenm_typed Σ Γ W B X k q_X W_type B_type X_type k_type q_X_type).
  - exact (thenm_typed Σ Γ W S X (leg_S k) t W_type S_type X_type leg_S_type t_type).
  - now apply assoc3_typed.
  - now apply wh_typed.
  - now apply assoc3_typed.
Qed.

Theorem pullback_lift_base_normalization_typed Σ Γ :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ E star) -> derivable Σ (j_tm Γ S star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ p (mapT E X)) -> derivable Σ (j_tm Γ t (mapT S X)) ->
  derivable Σ (j_tm Γ a (mapT T E)) ->
  derivable Σ (j_tm Γ o (eqm T X (thenm T E X a p) (gen R 2))) ->
  derivable Σ (j_tm Γ pullback_lift_adjusted_normalization pullback_lift_adjusted_normalization_type) /\
  derivable Σ (j_tm Γ pullback_lift_base_normalization pullback_lift_base_normalization_type).
Proof.
  intros registry E_type S_type X_type p_type t_type a_type o_type.
  pose proof (pull_typed Σ Γ E S X p t registry E_type S_type X_type p_type t_type) as B_type.
  pose proof (pull_first_projection_typed Σ Γ E S X p t registry E_type S_type X_type p_type t_type) as e_type.
  destruct (pull_second_projection_and_cell_typed Σ Γ E S X p t registry E_type S_type X_type p_type t_type)
    as [q_type square_type].
  destruct (fibration_comma_typed Σ Γ variance side B S q registry B_type S_type q_type)
    as (W_type & g_type & f_type & phi_type).
  destruct (family_pullback_lift_targets_typed Σ Γ variance side E S X p t a o
    registry E_type S_type X_type p_type t_type a_type o_type) as [target_type [beta_type _]].
  pose proof (thenm_typed Σ Γ W B E g e W_type B_type E_type g_type e_type) as g_E_type.
  pose proof (thenm_typed Σ Γ W B S g q W_type B_type S_type g_type q_type) as g_S_type.
  pose proof (thenm_typed Σ Γ W B S target q W_type B_type S_type target_type q_type) as target_S_type.
  pose proof (thenm_typed Σ Γ W E X (leg_E g) p W_type E_type X_type g_E_type p_type) as g_X_type.
  pose proof (thenm_typed Σ Γ W S X (leg_S g) t W_type S_type X_type g_S_type t_type) as g_SX_type.
  pose proof (thenm_typed Σ Γ W S X (leg_S target) t W_type S_type X_type target_S_type t_type) as target_SX_type.
  pose proof (thenm_typed Σ Γ W S X f t W_type S_type X_type f_type t_type) as f_X_type.
  pose proof (post_lift_cell_typed Σ Γ variance side W S X (leg_S g) f phi t registry
    W_type S_type X_type g_S_type f_type phi_type t_type) as source_in_type.
  pose proof (sphere_post_equation_typed Σ Γ W S X (leg_S target) f beta t
    registry W_type S_type X_type target_S_type f_type beta_type t_type) as post_beta_type.
  pose proof (square_path_typed Σ Γ g registry W_type B_type E_type S_type X_type
    g_type e_type q_type p_type t_type square_type) as source_square_type.
  split.
  - exact (lift_source_normalization_typed Σ Γ variance side W X (point_E g) (point_S g) f_X
      pullback_lift_source_square source_in W_type X_type g_X_type g_SX_type f_X_type source_square_type source_in_type).
  - pose proof (lift_base_postcomposition_typed Σ Γ variance side W S X (leg_S g) (leg_S target) f beta phi t
      W_type S_type X_type g_S_type target_S_type f_type beta_type phi_type t_type) as first.
    pose proof (lift_target_normalization_typed Σ Γ variance side W X (point_S g) (point_S target) f_X
      pullback_lift_base_post_beta source_in W_type X_type g_SX_type target_SX_type f_X_type post_beta_type source_in_type) as second.
    pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry first)) as first_formed.
    pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry second)) as second_formed.
    assert (parts : forall r s, derivable Σ (j_ty Γ (eqT (arrv variance side W X (point_S g) (point_S target)) r s)) ->
      derivable Σ (j_tm Γ r (arrv variance side W X (point_S g) (point_S target))) /\
      derivable Σ (j_tm Γ s (arrv variance side W X (point_S g) (point_S target)))).
    { intros r s formed. generalize formed. destruct variance, side; intro formed'; now apply typed_cell_endpoints in formed'. }
    destruct (parts _ _ first_formed) as [projected_type normalized_type].
    destruct (parts _ _ second_formed) as [_ result_type].
    exact (directed_arrow_equality_chain_typed Σ Γ variance side W X (point_S g) (point_S target) projected normalized result _ _
      registry W_type X_type g_SX_type target_SX_type projected_type normalized_type result_type first second).
Qed.
End BaseNormalization.
