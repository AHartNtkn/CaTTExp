(* The target endpoint path in the normalized pullback lift. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import FamilyPullbackCommaTyping FamilyPullbackLifts PrependMapPathComparison
  ProductProjectionTyping PullbackFormation PullbackLiftTargetPath PullbackLiftTargetProjectionCompatibility
  PullbackLiftTransportTower PullbackSquareProjectionCompatibility Presupposition ResultTypeFormation SphereBridgeTyping.

Section TargetPath.
Context (variance : sign) (side : side) (E S X p t a o : tm).
Local Definition P := pull_sg E S X p t.
Local Definition B := gen P 0.
Local Definition e := gen P 1.
Local Definition q := gen P 2.
Local Definition Q := comma_sg variance side B S q.
Local Definition R := comma_sg variance side E X p.
Local Definition W := gen Q 0.
Local Definition T := gen R 0.
Local Definition b := gen R 2.
Local Definition f := gen Q 2.
Local Definition f_X := thenm W S X f t.
Local Definition h := pullback_comma_map variance side E S X p t.
Local Definition beta := cone_beta R (pullback_comma_args variance side E S X p t) 2.
Local Definition target := pullback_lift_target variance side E S X p t a o.
Local Definition old_E := thenm W T E h a.
Local Definition new_E := thenm W B E target e.
Local Definition old_X := thenm W E X old_E p.
Local Definition new_X := thenm W E X new_E p.
Local Definition target_square := FamilyPullbackLifts.lift_comparison W T E X h a p b f_X o beta.
Local Definition target_paste := pullback_lift_target_pasted_path W T E X h a p b f_X o beta.

Definition pullback_lift_target_total_post_beta :=
  term (postc (Cel (Hm W E new_E old_E) (pullback_lift_target_to_total variance side E S X p t a o)) X p).

Definition pullback_lift_target_path :=
  PrependMapPathComparison.chain W X new_X old_X f_X pullback_lift_target_total_post_beta target_square.

Definition pullback_lift_target_path_comparison :=
  prepend_map_path_comparison W X new_X old_X f_X pullback_lift_target_total_post_beta target_square target_paste
    (pullback_lift_target_pasted_path_comparison W T E X h a p b f_X o beta).

Definition pullback_lift_target_path_comparison_type :=
  eqq W X new_X f_X
    (PullbackLiftTransportTower.target_path W X new_X old_X (thenm W T X h (thenm T E X a p))
      (thenm W T X h b) f_X pullback_lift_target_total_post_beta
      (assoc3 W T E X h a p) (wh W T X h (thenm T E X a p) b o) beta)
    pullback_lift_target_path.

Theorem pullback_lift_target_path_comparison_typed Σ Γ :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ E star) -> derivable Σ (j_tm Γ S star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ p (mapT E X)) -> derivable Σ (j_tm Γ t (mapT S X)) ->
  derivable Σ (j_tm Γ a (mapT T E)) ->
  derivable Σ (j_tm Γ o (eqm T X (thenm T E X a p) b)) ->
  derivable Σ (j_tm Γ pullback_lift_target_path (eqm W X new_X f_X)) /\
  derivable Σ (j_tm Γ pullback_lift_target_path_comparison pullback_lift_target_path_comparison_type).
Proof.
  intros registry E_type S_type X_type p_type t_type a_type o_type.
  pose proof (pull_typed Σ Γ E S X p t registry E_type S_type X_type p_type t_type) as B_type.
  pose proof (pull_first_projection_typed Σ Γ E S X p t registry E_type S_type X_type p_type t_type) as e_type.
  destruct (family_pullback_comma_typed Σ Γ variance side E S X p t registry E_type S_type X_type p_type t_type)
    as (W_type & T_type & f_type & b_type & h_type & _ & beta_type).
  destruct (family_pullback_lift_targets_typed Σ Γ variance side E S X p t a o
    registry E_type S_type X_type p_type t_type a_type o_type) as [target_type [_ total_projection_type]].
  pose proof (thenm_typed Σ Γ W B E target e W_type B_type E_type target_type e_type) as new_E_type.
  pose proof (thenm_typed Σ Γ W T E h a W_type T_type E_type h_type a_type) as old_E_type.
  pose proof (thenm_typed Σ Γ W E X new_E p W_type E_type X_type new_E_type p_type) as new_X_type.
  pose proof (thenm_typed Σ Γ W E X old_E p W_type E_type X_type old_E_type p_type) as old_X_type.
  pose proof (thenm_typed Σ Γ W S X f t W_type S_type X_type f_type t_type) as f_X_type.
  pose proof (sphere_post_equation_typed Σ Γ W E X new_E old_E
    (pullback_lift_target_to_total variance side E S X p t a o) p
    registry W_type E_type X_type new_E_type old_E_type total_projection_type p_type) as total_post_type.
  pose proof (pullback_lift_target_pasted_path_comparison_typed Σ Γ W T E X h a p b f_X o beta
    W_type T_type E_type X_type h_type a_type p_type b_type f_X_type o_type beta_type) as comparison_type.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry comparison_type)) as comparison_formed.
  apply typed_cell_endpoints in comparison_formed as [square_type paste_type].
  pose proof (prepend_map_path_comparison_typed Σ Γ W X new_X old_X f_X pullback_lift_target_total_post_beta
    target_square target_paste _ W_type X_type new_X_type old_X_type f_X_type total_post_type square_type paste_type
    comparison_type) as path_comparison.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry path_comparison)) as path_formed.
  apply typed_cell_endpoints in path_formed as [_ path_type].
  exact (conj path_type path_comparison).
Qed.
End TargetPath.
