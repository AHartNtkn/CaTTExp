(* The old lift equation normalizes the total projected pullback arrow. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ConeProjectionFormation DirectedArrowEquality LaxCommaCellComponent FamilyPullbackCommaTyping FamilyPullbackLifts FibrationCommaFormation
  FibrationUnaryWhiskering LiftArrowTransformEquations LiftBaseEquation LiftBasePrecomposition LiftBaseRecovery
  LiftEndpointNormalization Presupposition ProductProjectionTyping PullbackCommaArrowPaths PullbackCommaProjectionTransport PullbackCommaSourcePathTyping PullbackFormation
  PullbackLiftTargetPathComparison PullbackLiftTotalArrow PullbackLiftTransportTower ResultTypeFormation
  SelfPullCellCoherences SelfPullPasteFormation SelfPullSupportingCoherences SphereBridgeTyping UnaryArrowTransport UnaryMapEquations
  UnaryWhiskeringEquations.

(* Resolve the displayed endpoint names before expanding the raw maps. *)
Local Opaque thenm assoc3 wh postc glue pull_sg cone_beta reverse_map_equality.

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
Local Definition source_beta := pullback_comma_first_beta variance side E S X p t.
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
Local Definition a1 := pE (pre_E u).
Local Definition b1 := pE (pre_E a).
Local Definition a2 := pre_X (old_p u).
Local Definition b2 := pre_X (old_p a).
Local Definition b3 := pre_X b.
Local Definition old_phi := gen R 3.
Local Definition adjusted :=
  pullback_comma_cell variance side W B E S X g e q p t (gen P 3) f (gen Q 3).
Local Definition inverse_beta := reverse_map_equality W E (pre_E u) g_E source_beta.
Local Definition l0 := term (postc (Cel (Hm W E g_E (pre_E u)) inverse_beta) X p).
Local Definition r0 := pullback_lift_target_total_post_beta variance side E S X p t a o.
Local Definition l1 := assoc3 W T E X h u p.
Local Definition r1 := assoc3 W T E X h a p.
Local Definition r2 := wh W T X h (old_p a) b o.
Local Definition l2 := pullback_comma_source_path variance side E S X p t.
Local Definition r3 := cone_beta R (pullback_comma_args variance side E S X p t) 2.
Local Definition target_path := pullback_lift_target_path variance side E S X p t a o.

Local Definition pre := pre_lift_cell variance side.
Local Definition post := post_lift_cell variance side.
Local Definition move := PullbackLiftTotalArrow.move_lift_leg variance side.
Local Definition total_arrow := pullback_lift_total_arrow variance side E S X p t a o ell.
Local Definition projected := post W E X g_E target_E total_arrow p.
Local Definition old_projected := post T E X u a ell p.
Local Definition old_normalized := lift_base_arrow variance side T X (old_p u) (old_p a) b o old_phi.
Local Definition prefixed_projected := pre W T X h (old_p u) (old_p a) old_projected.
Local Definition prefixed_normalized := pre W T X h (old_p u) (old_p a) old_normalized.
Local Definition prefixed_phi := pre W T X h (old_p u) b old_phi.
Local Definition prescribed := lift_base_arrow variance side W X a2 b2 b3 r2 prefixed_phi.
Local Definition transported_phi := move W X g_X f_X a2 b3 l2 r3 adjusted.
Local Definition ra2 := reflT (mapT W X) a2.
Local Definition base_move z := move W X a2 b3 a2 b2 ra2 r2 z.
Local Definition assoc_move z := move W X a2 b2 a1 b1 l1 r1 z.
Local Definition projection_move z := move W X a1 b1 g_X target_X l0 r0 z.
Local Definition step0 := projection_move (post W E X (pre_E u) (pre_E a) (pre W T E h u a ell) p).
Local Definition step1 := projection_move (assoc_move prefixed_projected).
Local Definition step2 := projection_move (assoc_move (base_move transported_phi)).
Local Definition result := move W X g_X f_X g_X target_X (reflT (mapT W X) g_X) target_path adjusted.

Definition pullback_lift_total_normalization_type :=
  eqT (arrv variance side W X g_X target_X) projected result.

Local Definition old_comparison :=
  lift_base_recovery variance side T X (old_p u) (old_p a) b o old_phi old_projected old_equation.
Local Definition old_prefixed_comparison :=
  pre_lift_arrow_equation variance side W T X h (old_p u) (old_p a) old_projected old_normalized old_comparison.
Local Definition normalized_pre :=
  lift_base_precomposition variance side W T X h (old_p u) (old_p a) b o old_phi.
Local Definition eq_chain W X a b z w u h k := directed_arrow_equality_chain variance side W X a b z w u h k.
Local Definition eq_move W X a b A B l r z w k :=
  lift_transport_arrow_equation variance side W X a b A B l r z w k.
Local Definition eq_selected :=
  eq_chain W X a2 b2 prefixed_projected prefixed_normalized prescribed old_prefixed_comparison normalized_pre.
Local Definition eq_base_move :=
  eq_chain W X a2 b2 prefixed_projected prescribed (base_move prefixed_phi) eq_selected
    (lift_target_normalization variance side W X a2 b2 b3 r2 prefixed_phi).
Local Definition eq_comma :=
  eq_move W X a2 b3 a2 b2 ra2 r2 prefixed_phi transported_phi
    (pullback_comma_projection_transport variance side E S X p t).
Local Definition eq_base :=
  eq_chain W X a2 b2 prefixed_projected (base_move prefixed_phi) (base_move transported_phi) eq_base_move eq_comma.

Local Definition eq0 :=
  lift_moved_arrow_postcomposition variance side W E X (pre_E u) (pre_E a) g_E target_E inverse_beta target_beta
    (pre W T E h u a ell) p.
Local Definition eq1 :=
  eq_move W X a1 b1 g_X target_X l0 r0
    (post W E X (pre_E u) (pre_E a) (pre W T E h u a ell) p) (assoc_move prefixed_projected)
    (lift_arrow_whiskering_interchange variance side W T E X h u a ell p).
Local Definition eq2 :=
  eq_move W X a1 b1 g_X target_X l0 r0 (assoc_move prefixed_projected) (assoc_move (base_move transported_phi))
    (eq_move W X a2 b2 a1 b1 l1 r1 prefixed_projected (base_move transported_phi) eq_base).
Local Definition eq3 :=
  pullback_lift_transport_tower variance side W X g_X target_X a1 b1 a2 b2 b3 f_X l0 r0 l1 r1 r2 l2 r3 target_path
    (pullback_comma_source_cancellation variance side E S X p t)
    (pullback_lift_target_path_comparison variance side E S X p t a o) adjusted.
Definition pullback_lift_total_normalization :=
  eq_chain W X g_X target_X projected step2 result
    (eq_chain W X g_X target_X projected step1 step2
      (eq_chain W X g_X target_X projected step0 step1 eq0 eq1) eq2) eq3.

Local Lemma chain_typed_from_equations Sigma Gamma Y v0 v1 z w u k l :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma Y star) ->
  derivable Sigma (j_tm Gamma v0 (mapT W Y)) -> derivable Sigma (j_tm Gamma v1 (mapT W Y)) ->
  derivable Sigma (j_tm Gamma k (eqT (arrv variance side W Y v0 v1) z w)) ->
  derivable Sigma (j_tm Gamma l (eqT (arrv variance side W Y v0 v1) w u)) ->
  derivable Sigma (j_tm Gamma (eq_chain W Y v0 v1 z w u k l) (eqT (arrv variance side W Y v0 v1) z u)).
Proof.
  intros registry W_type Y_type v0_type v1_type k_type l_type.
  assert (parts : forall r s, derivable Sigma (j_ty Gamma (eqT (arrv variance side W Y v0 v1) r s)) ->
    derivable Sigma (j_tm Gamma r (arrv variance side W Y v0 v1)) /\
    derivable Sigma (j_tm Gamma s (arrv variance side W Y v0 v1))).
  { intros r s formed. generalize formed. destruct variance, side; intro formed'; now apply typed_cell_endpoints in formed'. }
  destruct (parts _ _ (Logic.proj2 (term_presupposition _ _ _ _ registry k_type))) as [z_type w_type].
  destruct (parts _ _ (Logic.proj2 (term_presupposition _ _ _ _ registry l_type))) as [_ u_type].
  exact (directed_arrow_equality_chain_typed Sigma Gamma variance side W Y v0 v1 z w u k l
    registry W_type Y_type v0_type v1_type z_type w_type u_type k_type l_type).
Qed.

Local Lemma source_path_type_shape :
  pullback_comma_source_cancellation_type variance side E S X p t =
  eqq W X g_X g_X (PullbackLiftTransportTower.start_path W X g_X a1 a2 l0 l1 l2) (reflT (mapT W X) g_X).
Proof.
  rewrite pullback_comma_source_cancellation_shape.
  cbv [PullbackLiftTransportTower.start_path PullbackCommaArrowPaths.source PullbackCommaArrowPaths.prefixed
    PullbackCommaArrowPaths.first PullbackCommaArrowPaths.beta1 g_X a1 a2 l0 l1 l2 inverse_beta source_beta
    pullback_comma_first_beta pre_E pre_X pE old_p g_E].
  reflexivity.
Qed.

Local Lemma target_path_type_shape :
  pullback_lift_target_path_comparison_type variance side E S X p t a o =
  eqq W X target_X f_X (PullbackLiftTransportTower.target_path W X target_X b1 b2 b3 f_X r0 r1 r2 r3)
    target_path.
Proof.
  cbv [pullback_lift_target_path_comparison_type target_X b1 b2 b3 f_X r0 r1 r2 r3 target_path
    old_p pE pre_E pre_X target_E].
  reflexivity.
Qed.

Local Lemma projected_step0_shape :
  lift_moved_arrow_postcomposition_type variance side W E X (pre_E u) (pre_E a) g_E target_E inverse_beta target_beta
    (pre W T E h u a ell) p =
  eqT (arrv variance side W X g_X target_X) projected step0.
Proof.
  cbv [lift_moved_arrow_postcomposition_type LiftArrowTransformEquations.move LiftArrowTransformEquations.post
    projected step0 pE g_X target_X projection_move PullbackLiftTotalArrow.pullback_lift_total_arrow
    PullbackLiftTotalArrow.start PullbackLiftTotalArrow.finish PullbackLiftTotalArrow.arrow
    PullbackLiftTotalArrow.old_source PullbackLiftTotalArrow.old_target PullbackLiftTotalArrow.new_source
    PullbackLiftTotalArrow.new_target r0 pullback_lift_target_total_post_beta l0 total_arrow a1 b1
    PullbackLiftTargetPathComparison.new_E PullbackLiftTargetPathComparison.old_E].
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
  destruct (fibration_comma_typed Σ Γ variance side E X p registry E_type X_type p_type)
    as (T_type & u_type & b_type & old_phi_type).
  destruct (family_pullback_comma_typed Σ Γ variance side E S X p t registry E_type S_type X_type p_type t_type)
    as (_ & _ & _ & _ & h_type & source_beta_type & r3_type).
  destruct (family_pullback_lift_targets_typed Σ Γ variance side E S X p t a o registry
    E_type S_type X_type p_type t_type a_type o_type) as [target_type [_ target_beta_type]].
  pose proof (thenm_typed Σ Γ W T E h u W_type T_type E_type h_type u_type) as pre_u_type.
  pose proof (thenm_typed Σ Γ W T E h a W_type T_type E_type h_type a_type) as pre_a_type.
  pose proof (thenm_typed Σ Γ W B E g e W_type B_type E_type g_type e_type) as g_E_type.
  pose proof (thenm_typed Σ Γ W B E target e W_type B_type E_type target_type e_type) as target_E_type.
  pose proof (thenm_typed Σ Γ W E X g_E p W_type E_type X_type g_E_type p_type) as g_X_type.
  pose proof (thenm_typed Σ Γ W E X target_E p W_type E_type X_type target_E_type p_type) as target_X_type.
  pose proof (thenm_typed Σ Γ W S X f t W_type S_type X_type f_type t_type) as f_X_type.
  pose proof (thenm_typed Σ Γ T E X u p T_type E_type X_type u_type p_type) as old_u_type.
  pose proof (thenm_typed Σ Γ T E X a p T_type E_type X_type a_type p_type) as old_a_type.
  pose proof (thenm_typed Σ Γ W E X (pre_E u) p W_type E_type X_type pre_u_type p_type) as a1_type.
  pose proof (thenm_typed Σ Γ W E X (pre_E a) p W_type E_type X_type pre_a_type p_type) as b1_type.
  pose proof (thenm_typed Σ Γ W T X h (old_p u) W_type T_type X_type h_type old_u_type) as a2_type.
  pose proof (thenm_typed Σ Γ W T X h (old_p a) W_type T_type X_type h_type old_a_type) as b2_type.
  pose proof (thenm_typed Σ Γ W T X h b W_type T_type X_type h_type b_type) as b3_type.
  pose proof (reverse_map_equality_typed Σ Γ W E (pre_E u) g_E source_beta W_type E_type
    pre_u_type g_E_type source_beta_type) as inverse_beta_type.
  pose proof (sphere_post_equation_typed Σ Γ W E X g_E (pre_E u) inverse_beta p registry
    W_type E_type X_type g_E_type pre_u_type inverse_beta_type p_type) as l0_type.
  pose proof (sphere_post_equation_typed Σ Γ W E X target_E (pre_E a) target_beta p registry
    W_type E_type X_type target_E_type pre_a_type target_beta_type p_type) as r0_type.
  pose proof (assoc3_typed Σ Γ W T E X h u p W_type T_type E_type X_type h_type u_type p_type) as l1_type.
  pose proof (assoc3_typed Σ Γ W T E X h a p W_type T_type E_type X_type h_type a_type p_type) as r1_type.
  pose proof (wh_typed Σ Γ W T X h (old_p a) b o registry W_type T_type X_type h_type old_a_type b_type o_type) as r2_type.
  pose proof (pre_lift_cell_typed Σ Γ variance side W T E h u a ell registry W_type T_type E_type h_type
    u_type a_type ell_type) as pre_ell_type.
  pose proof (post_lift_cell_typed Σ Γ variance side T E X u a ell p registry T_type E_type X_type
    u_type a_type ell_type p_type) as old_projected_type.
  pose proof (lift_base_arrow_typed Σ Γ variance side T X (old_p u) (old_p a) b o old_phi
    T_type X_type old_u_type old_a_type b_type o_type old_phi_type) as old_normalized_type.
  pose proof (lift_base_recover_original_typed Σ Γ variance side T E X p u a b o old_phi ell old_equation
    registry T_type E_type X_type p_type u_type a_type b_type o_type old_phi_type ell_type c_type) as recovered.
  pose proof (pre_lift_arrow_equation_typed Σ Γ variance side W T X h (old_p u) (old_p a) old_projected old_normalized old_comparison
    W_type T_type X_type h_type old_u_type old_a_type old_projected_type old_normalized_type recovered) as Epre.
  pose proof (lift_base_precomposition_typed Σ Γ variance side W T X h (old_p u) (old_p a) b o old_phi
    W_type T_type X_type h_type old_u_type old_a_type b_type o_type old_phi_type) as Eprescribed.
  pose proof (pre_lift_cell_typed Σ Γ variance side W T X h (old_p u) b old_phi registry W_type T_type X_type h_type
    old_u_type b_type old_phi_type) as prefixed_phi_type.
  pose proof (lift_target_normalization_typed Σ Γ variance side W X a2 b2 b3 r2 prefixed_phi
    W_type X_type a2_type b2_type b3_type r2_type prefixed_phi_type) as Ebase_move.
  pose proof (unary_map_refl_typed Σ Γ W X a2 W_type X_type a2_type) as ra2_type.
  pose proof (pullback_comma_prefixed_arrow_normalization_typed variance side E S X p t Σ Γ
    registry E_type S_type X_type p_type t_type) as Ecomma.
  pose proof (lift_transport_arrow_equation_typed Σ Γ variance side W X a2 b3 a2 b2 ra2 r2
    prefixed_phi transported_phi (pullback_comma_projection_transport variance side E S X p t)
    registry W_type X_type a2_type b3_type a2_type b2_type ra2_type r2_type Ecomma) as Ebase_comma.
  pose proof (chain_typed_from_equations Σ Γ X a2 b2 prefixed_projected prefixed_normalized prescribed _ _
    registry W_type X_type a2_type b2_type Epre Eprescribed) as Eselected.
  pose proof (chain_typed_from_equations Σ Γ X a2 b2 prefixed_projected prescribed (base_move prefixed_phi) _ _
    registry W_type X_type a2_type b2_type Eselected Ebase_move) as Ebase_left.
  pose proof (chain_typed_from_equations Σ Γ X a2 b2 prefixed_projected (base_move prefixed_phi) (base_move transported_phi) _ _
    registry W_type X_type a2_type b2_type Ebase_left Ebase_comma) as Ebase.
  pose proof (lift_moved_arrow_postcomposition_typed Σ Γ variance side W E X (pre_E u) (pre_E a) g_E target_E
    inverse_beta target_beta (pre W T E h u a ell) p W_type E_type X_type pre_u_type pre_a_type g_E_type target_E_type
    inverse_beta_type target_beta_type pre_ell_type p_type) as E0.
  pose proof (lift_arrow_whiskering_interchange_typed Σ Γ variance side W T E X h u a ell p
    W_type T_type E_type X_type h_type u_type a_type ell_type p_type) as Eassoc.
  rewrite lift_arrow_whiskering_interchange_shape in Eassoc.
  pose proof (lift_transport_arrow_equation_typed Σ Γ variance side W X a1 b1 g_X target_X l0 r0
    (post W E X (pre_E u) (pre_E a) (pre W T E h u a ell) p) (assoc_move prefixed_projected)
    (lift_arrow_whiskering_interchange variance side W T E X h u a ell p)
    registry W_type X_type a1_type b1_type g_X_type target_X_type l0_type r0_type Eassoc) as E1.
  pose proof (lift_transport_arrow_equation_typed Σ Γ variance side W X a2 b2 a1 b1 l1 r1
    prefixed_projected (base_move transported_phi) eq_base
    registry W_type X_type a2_type b2_type a1_type b1_type l1_type r1_type Ebase) as E2a.
  pose proof (lift_transport_arrow_equation_typed Σ Γ variance side W X a1 b1 g_X target_X l0 r0
    (assoc_move prefixed_projected) (assoc_move (base_move transported_phi))
    (eq_move W X a2 b2 a1 b1 l1 r1 prefixed_projected (base_move transported_phi) eq_base)
    registry W_type X_type a1_type b1_type g_X_type target_X_type l0_type r0_type E2a) as E2.
  destruct (pullback_lift_target_path_comparison_typed variance side E S X p t a o Σ Γ registry E_type S_type
    X_type p_type t_type a_type o_type) as [target_path_type r_eq_type].
  pose proof (pullback_comma_source_cancellation_typed variance side E S X p t Σ Γ
    registry E_type S_type X_type p_type t_type) as l_eq_type.
  rewrite source_path_type_shape in l_eq_type.
  rewrite target_path_type_shape in r_eq_type.
  pose proof (pullback_comma_source_path_typed Σ Γ variance side E S X p t registry E_type S_type X_type p_type t_type)
    as l2_type.
  pose proof (FamilyPullbackCommaTyping.pullback_comma_cell_typed Σ Γ variance side W B E S X g e q p t
    (gen P 3) f (gen Q 3) registry W_type B_type E_type S_type X_type g_type e_type q_type p_type t_type square_type f_type phi_type)
    as adjusted_type.
  pose proof (pullback_lift_transport_tower_typed Σ Γ variance side W X g_X target_X a1 b1 a2 b2 b3 f_X
    l0 r0 l1 r1 r2 l2 r3 target_path
    (pullback_comma_source_cancellation variance side E S X p t)
    (pullback_lift_target_path_comparison variance side E S X p t a o) adjusted
    registry W_type X_type g_X_type target_X_type a1_type b1_type a2_type b2_type b3_type f_X_type
    l0_type r0_type l1_type r1_type r2_type l2_type r3_type target_path_type l_eq_type r_eq_type adjusted_type) as E3.
  rewrite projected_step0_shape in E0.
  pose proof (chain_typed_from_equations Σ Γ X g_X target_X projected step0 step1 eq0 eq1
    registry W_type X_type g_X_type target_X_type E0 E1) as E01.
  pose proof (chain_typed_from_equations Σ Γ X g_X target_X projected step1 step2 (eq_chain W X g_X target_X projected step0 step1 eq0 eq1) eq2
    registry W_type X_type g_X_type target_X_type E01 E2) as E012.
  exact (chain_typed_from_equations Σ Γ X g_X target_X projected step2 result _ _
    registry W_type X_type g_X_type target_X_type E012 E3).
Qed.
End TotalNormalization.
