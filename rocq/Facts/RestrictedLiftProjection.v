(* The base equation for a selected lift restricts along a map into its comma. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import DirectedArrowEquality FamilyPullbackLifts FibrationCommaFormation
  FibrationUnaryWhiskering LiftArrowTransformEquations LiftProjectedPrecomposition
  Presupposition ProductProjectionTyping PullbackCommaArrowPaths LaxCommaProjectionTransport PrependMapPathComparison
  PullbackLiftTargetPath PullbackLiftTotalArrow PullbackLiftTransportTower ResultTypeFormation
  SelfPullCellCoherences SelfPullSupportingCoherences SphereBridgeTyping UnaryArrowTransport UnaryMapEquations.

(* Resolve the displayed endpoint names before expanding the raw maps. *)
Local Opaque thenm assoc3 wh postc glue pull_sg cone_beta reverse_map_equality.

Definition projected_lift_equation variance side W E X p g_E f_X imposed target_E arrow path :=
  let source := thenm W E X g_E p in
  let target := thenm W E X target_E p in
  eqT (arrv variance side W X source target)
    (post_lift_cell variance side W E X g_E target_E arrow p)
    (PullbackLiftTotalArrow.move_lift_leg variance side W X source f_X source target
      (reflT (mapT W X) source) path imposed).

Section RestrictedLift.
Context (variance : sign) (side : side) (W E X p g_E f_X adjusted target_E a o ell old_equation target_beta : tm).
Local Definition R := comma_sg variance side E X p.
Local Definition T := gen R 0.
Local Definition u := gen R 1.
Local Definition b := gen R 2.
Local Definition args := [adjusted; f_X; g_E; W].
Local Definition h := lft R args 0.
Local Definition source_beta := cone_beta R args 1.
Local Definition pE z := thenm W E X z p.
Local Definition old_p z := thenm T E X z p.
Local Definition pre_E z := thenm W T E h z.
Local Definition pre_X z := thenm W T X h z.
Local Definition g_X := pE g_E.
Local Definition target_X := pE target_E.
Local Definition a1 := pE (pre_E u).
Local Definition b1 := pE (pre_E a).
Local Definition a2 := pre_X (old_p u).
Local Definition b2 := pre_X (old_p a).
Local Definition b3 := pre_X b.
Local Definition old_phi := gen R 3.
Local Definition inverse_beta := reverse_map_equality W E (pre_E u) g_E source_beta.
Local Definition l0 := term (postc (Cel (Hm W E g_E (pre_E u)) inverse_beta) X p).
Local Definition r0 := term (postc (Cel (Hm W E target_E (pre_E a)) target_beta) X p).
Local Definition l1 := assoc3 W T E X h u p.
Local Definition r1 := assoc3 W T E X h a p.
Local Definition r2 := wh W T X h (old_p a) b o.
Local Definition l2 := lax_comma_cone_source_path variance side E X p W g_E f_X adjusted.
Local Definition r3 := cone_beta R args 2.
Local Definition target_square := FamilyPullbackLifts.lift_comparison W T E X h a p b f_X o r3.
Local Definition target_paste := pullback_lift_target_pasted_path W T E X h a p b f_X o r3.
Definition restricted_lift_target_path := PrependMapPathComparison.chain W X target_X b1 f_X r0 target_square.
Local Definition target_path_comparison :=
  prepend_map_path_comparison W X target_X b1 f_X r0 target_square target_paste
    (pullback_lift_target_pasted_path_comparison W T E X h a p b f_X o r3).

Local Definition pre := pre_lift_cell variance side.
Local Definition post := post_lift_cell variance side.
Local Definition move := PullbackLiftTotalArrow.move_lift_leg variance side.
Definition restricted_lift_arrow :=
  move W E (pre_E u) (pre_E a) g_E target_E inverse_beta target_beta (pre W T E h u a ell).
Local Definition projected := post W E X g_E target_E restricted_lift_arrow p.
Local Definition old_projected := post T E X u a ell p.
Local Definition prefixed_projected := pre W T X h (old_p u) (old_p a) old_projected.
Local Definition prefixed_phi := pre W T X h (old_p u) b old_phi.
Local Definition transported_phi := move W X g_X f_X a2 b3 l2 r3 adjusted.
Local Definition ra2 := reflT (mapT W X) a2.
Local Definition base_move z := move W X a2 b3 a2 b2 ra2 r2 z.
Local Definition assoc_move z := move W X a2 b2 a1 b1 l1 r1 z.
Local Definition projection_move z := move W X a1 b1 g_X target_X l0 r0 z.
Local Definition step0 := projection_move (post W E X (pre_E u) (pre_E a) (pre W T E h u a ell) p).
Local Definition step1 := projection_move (assoc_move prefixed_projected).
Local Definition step2 := projection_move (assoc_move (base_move transported_phi)).
Local Definition result := move W X g_X f_X g_X target_X (reflT (mapT W X) g_X) restricted_lift_target_path adjusted.

Definition restricted_lift_projection_type :=
  projected_lift_equation variance side W E X p g_E f_X adjusted target_E
    restricted_lift_arrow restricted_lift_target_path.

Local Definition eq_chain W X a b z w u h k := directed_arrow_equality_chain variance side W X a b z w u h k.
Local Definition eq_move W X a b A B l r z w k :=
  lift_transport_arrow_equation variance side W X a b A B l r z w k.
Local Definition eq_base_move :=
  prefixed_lift_base_normalization variance side W T E X h u a b p o old_phi ell old_equation.
Local Definition eq_comma :=
  eq_move W X a2 b3 a2 b2 ra2 r2 prefixed_phi transported_phi
    (lax_comma_projection_transport variance side E X p W g_E f_X adjusted).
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
  pullback_lift_transport_tower variance side W X g_X target_X a1 b1 a2 b2 b3 f_X l0 r0 l1 r1 r2 l2 r3 restricted_lift_target_path
    (lax_comma_cone_source_cancellation variance side E X p W g_E f_X adjusted)
    (target_path_comparison) adjusted.
Definition restricted_lift_projection :=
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

Local Lemma source_path_shape :
  lax_comma_cone_source_cancellation_type variance side E X p W g_E f_X adjusted =
  eqq W X g_X g_X (PullbackLiftTransportTower.start_path W X g_X a1 a2 l0 l1 l2)
    (reflT (mapT W X) g_X).
Proof. rewrite lax_comma_cone_source_cancellation_shape. reflexivity. Qed.

Theorem restricted_lift_projection_typed Σ Γ :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ E star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ p (mapT E X)) -> derivable Σ (j_tm Γ W star) ->
  derivable Σ (j_tm Γ g_E (mapT W E)) -> derivable Σ (j_tm Γ f_X (mapT W X)) ->
  derivable Σ (j_tm Γ adjusted (arrv variance side W X g_X f_X)) ->
  derivable Σ (j_tm Γ target_E (mapT W E)) ->
  derivable Σ (j_tm Γ a (mapT T E)) -> derivable Σ (j_tm Γ o (eqm T X (old_p a) b)) ->
  derivable Σ (j_tm Γ ell (arrv variance side T E u a)) ->
  derivable Σ (j_tm Γ old_equation (lift_ty variance side E X p T u b old_phi 3 a o ell (var 0) (var 0))) ->
  derivable Σ (j_tm Γ target_beta (eqm W E target_E (pre_E a))) ->
  derivable Σ (j_tm Γ restricted_lift_projection restricted_lift_projection_type).
Proof.
  intros registry E_type X_type p_type W_type g_E_type f_X_type adjusted_type target_E_type
    a_type o_type ell_type c_type target_beta_type.
  destruct (fibration_comma_typed Σ Γ variance side E X p registry E_type X_type p_type)
    as (T_type & u_type & b_type & old_phi_type).
  destruct (fibration_comma_lift_typed Σ Γ variance side E X p W g_E f_X adjusted registry
    E_type X_type p_type W_type g_E_type f_X_type adjusted_type) as (h_type & source_beta_type & r3_type).
  pose proof (thenm_typed Σ Γ W T E h u W_type T_type E_type h_type u_type) as pre_u_type.
  pose proof (thenm_typed Σ Γ W T E h a W_type T_type E_type h_type a_type) as pre_a_type.
  pose proof (thenm_typed Σ Γ W E X g_E p W_type E_type X_type g_E_type p_type) as g_X_type.
  pose proof (thenm_typed Σ Γ W E X target_E p W_type E_type X_type target_E_type p_type) as target_X_type.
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
  pose proof (prefixed_lift_base_normalization_typed variance side W T E X h u a b p o old_phi ell
    old_equation Σ Γ registry W_type T_type E_type X_type h_type u_type a_type b_type p_type o_type
    old_phi_type ell_type c_type) as Ebase_left.
  pose proof (unary_map_refl_typed Σ Γ W X a2 W_type X_type a2_type) as ra2_type.
  pose proof (lax_comma_cone_prefixed_arrow_normalization_typed variance side E X p W g_E f_X adjusted Σ Γ
    registry E_type X_type p_type W_type g_E_type f_X_type adjusted_type) as Ecomma.
  pose proof (lift_transport_arrow_equation_typed Σ Γ variance side W X a2 b3 a2 b2 ra2 r2
    prefixed_phi transported_phi (lax_comma_projection_transport variance side E X p W g_E f_X adjusted)
    registry W_type X_type a2_type b3_type a2_type b2_type ra2_type r2_type Ecomma) as Ebase_comma.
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
  pose proof (pullback_lift_target_pasted_path_comparison_typed Σ Γ W T E X h a p b f_X o r3
    W_type T_type E_type X_type h_type a_type p_type b_type f_X_type o_type r3_type) as pasted.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry pasted)) as formed.
  apply typed_cell_endpoints in formed as [square_type paste_type].
  pose proof (prepend_map_path_comparison_typed Σ Γ W X target_X b1 f_X r0 target_square target_paste _
    W_type X_type target_X_type b1_type f_X_type r0_type square_type paste_type pasted) as r_eq_type.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry r_eq_type)) as r_formed.
  apply typed_cell_endpoints in r_formed as [_ target_path_type].
  pose proof (lax_comma_cone_source_cancellation_typed variance side E X p W g_E f_X adjusted Σ Γ
    registry E_type X_type p_type W_type g_E_type f_X_type adjusted_type) as l_eq_type.
  rewrite source_path_shape in l_eq_type.
  pose proof (lax_comma_cone_source_path_typed variance side E X p W g_E f_X adjusted Σ Γ
    registry E_type X_type p_type W_type g_E_type f_X_type adjusted_type) as l2_type.
  pose proof (pullback_lift_transport_tower_typed Σ Γ variance side W X g_X target_X a1 b1 a2 b2 b3 f_X
    l0 r0 l1 r1 r2 l2 r3 restricted_lift_target_path
    (lax_comma_cone_source_cancellation variance side E X p W g_E f_X adjusted)
    (target_path_comparison) adjusted
    registry W_type X_type g_X_type target_X_type a1_type b1_type a2_type b2_type b3_type f_X_type
    l0_type r0_type l1_type r1_type r2_type l2_type r3_type target_path_type l_eq_type r_eq_type adjusted_type) as E3.
  pose proof (chain_typed_from_equations Σ Γ X g_X target_X projected step0 step1 eq0 eq1
    registry W_type X_type g_X_type target_X_type E0 E1) as E01.
  pose proof (chain_typed_from_equations Σ Γ X g_X target_X projected step1 step2 (eq_chain W X g_X target_X projected step0 step1 eq0 eq1) eq2
    registry W_type X_type g_X_type target_X_type E01 E2) as E012.
  exact (chain_typed_from_equations Σ Γ X g_X target_X projected step2 result _ _
    registry W_type X_type g_X_type target_X_type E012 E3).
Qed.
End RestrictedLift.
