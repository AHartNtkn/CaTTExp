(* The old lift equation normalizes the total projected pullback arrow. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import FamilyPullbackCommaTyping FamilyPullbackLifts FibrationCommaFormation
  FibrationUnaryWhiskering ProductProjectionTyping PullbackFormation PullbackLiftTargetPathComparison
  PullbackLiftTotalArrow RestrictedLiftProjection.

Section TotalNormalization.
Context (variance : sign) (side : side) (E S X p t a o ell old_equation : tm).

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
Local Definition u := gen R 1.
Local Definition b := gen R 2.
Local Definition h := pullback_comma_map variance side E S X p t.
Local Definition target := pullback_lift_target variance side E S X p t a o.
Local Definition target_beta := pullback_lift_target_to_total variance side E S X p t a o.
Local Definition pE z := thenm W E X z p.
Local Definition old_p z := thenm T E X z p.
Local Definition pre_E z := thenm W T E h z.
Local Definition pre_X z := thenm W T X h z.
Local Definition g_E := thenm W B E g e.
Local Definition target_E := thenm W B E target e.
Local Definition g_X := pE g_E.
Local Definition target_X := pE target_E.
Local Definition f_X := thenm W S X f t.
Local Definition old_phi := gen R 3.
Local Definition adjusted :=
  pullback_comma_cell variance side W B E S X g e q p t (gen P 3) f (gen Q 3).
Local Definition total_arrow := pullback_lift_total_arrow variance side E S X p t a o ell.
Local Definition post := post_lift_cell variance side.
Local Definition move := PullbackLiftTotalArrow.move_lift_leg variance side.
Local Definition projected := post W E X g_E target_E total_arrow p.
Local Definition result := move W X g_X f_X g_X target_X (reflT (mapT W X) g_X)
  (pullback_lift_target_path variance side E S X p t a o) adjusted.

Definition pullback_lift_total_normalization_type :=
  eqT (arrv variance side W X g_X target_X) projected result.

Definition pullback_lift_total_normalization :=
  restricted_lift_projection variance side W E X p g_E f_X adjusted target_E a o ell old_equation target_beta.

Local Lemma restricted_lift_projection_shape :
  restricted_lift_projection_type variance side W E X p g_E f_X adjusted target_E a o ell target_beta =
  pullback_lift_total_normalization_type.
Proof.
  cbv [pullback_lift_total_normalization_type g_X target_X pE projected post result move total_arrow target_beta
    pullback_lift_total_arrow PullbackLiftTotalArrow.start PullbackLiftTotalArrow.finish
    PullbackLiftTotalArrow.arrow PullbackLiftTotalArrow.old_source PullbackLiftTotalArrow.old_target
    PullbackLiftTotalArrow.new_source PullbackLiftTotalArrow.new_target
    pullback_lift_target_path pullback_lift_target_total_post_beta PullbackLiftTargetPathComparison.target_square
    PullbackLiftTargetPathComparison.new_E PullbackLiftTargetPathComparison.old_E
    PullbackLiftTargetPathComparison.new_X PullbackLiftTargetPathComparison.old_X
    PullbackLiftTargetPathComparison.f_X PullbackLiftTargetPathComparison.beta
    pullback_comma_map pullback_comma_args pullback_comma_first_beta
    restricted_lift_projection_type RestrictedLiftProjection.g_X RestrictedLiftProjection.target_X
    RestrictedLiftProjection.pE RestrictedLiftProjection.projected RestrictedLiftProjection.post
    RestrictedLiftProjection.result RestrictedLiftProjection.move RestrictedLiftProjection.total_arrow
    RestrictedLiftProjection.pre_E RestrictedLiftProjection.pre RestrictedLiftProjection.h
    RestrictedLiftProjection.inverse_beta RestrictedLiftProjection.source_beta RestrictedLiftProjection.args
    RestrictedLiftProjection.u RestrictedLiftProjection.T RestrictedLiftProjection.R
    RestrictedLiftProjection.target_path RestrictedLiftProjection.b1 RestrictedLiftProjection.r0
    RestrictedLiftProjection.target_square RestrictedLiftProjection.b RestrictedLiftProjection.r3].
  reflexivity.
Qed.

Theorem pullback_lift_total_normalization_typed Σ Γ :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ E star) -> derivable Σ (j_tm Γ S star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ p (mapT E X)) -> derivable Σ (j_tm Γ t (mapT S X)) ->
  derivable Σ (j_tm Γ a (mapT T E)) -> derivable Σ (j_tm Γ o (eqm T X (old_p a) b)) ->
  derivable Σ (j_tm Γ ell (arrv variance side T E u a)) ->
  derivable Σ (j_tm Γ old_equation (lift_ty variance side E X p T u b old_phi 3 a o ell (var 0) (var 0))) ->
  derivable Σ (j_tm Γ pullback_lift_total_normalization pullback_lift_total_normalization_type).
Proof.
  intros registry E_type S_type X_type p_type t_type a_type o_type ell_type c_type.
  pose proof (pull_typed Σ Γ E S X p t registry E_type S_type X_type p_type t_type) as B_type.
  pose proof (pull_first_projection_typed Σ Γ E S X p t registry E_type S_type X_type p_type t_type) as e_type.
  destruct (pull_second_projection_and_cell_typed Σ Γ E S X p t registry E_type S_type X_type p_type t_type)
    as [q_type square_type].
  destruct (fibration_comma_typed Σ Γ variance side B S q registry B_type S_type q_type)
    as (W_type & g_type & f_type & phi_type).
  destruct (family_pullback_lift_targets_typed Σ Γ variance side E S X p t a o registry
    E_type S_type X_type p_type t_type a_type o_type) as [target_type [_ target_beta_type]].
  pose proof (thenm_typed Σ Γ W B E g e W_type B_type E_type g_type e_type) as g_E_type.
  pose proof (thenm_typed Σ Γ W B E target e W_type B_type E_type target_type e_type) as target_E_type.
  pose proof (thenm_typed Σ Γ W S X f t W_type S_type X_type f_type t_type) as f_X_type.
  pose proof (FamilyPullbackCommaTyping.pullback_comma_cell_typed Σ Γ variance side W B E S X g e q p t
    (gen P 3) f (gen Q 3) registry W_type B_type E_type S_type X_type g_type e_type q_type p_type t_type square_type f_type phi_type)
    as adjusted_type.
  rewrite <- restricted_lift_projection_shape.
  exact (restricted_lift_projection_typed variance side W E X p g_E f_X adjusted target_E a o ell old_equation target_beta
    Σ Γ registry E_type X_type p_type W_type g_E_type f_X_type adjusted_type target_E_type
    a_type o_type ell_type c_type target_beta_type).
Qed.
End TotalNormalization.
