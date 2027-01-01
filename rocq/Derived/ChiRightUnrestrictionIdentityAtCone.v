From CaTTExp.Derived Require Import ChiRightEquationTransport ChiConeStructures ChiRightConeRebase
  ChiRightUnrestriction ChiRightConeTopChange ChiRightUnrestrictionCongruence ChiRightTotalEquationExplicit
  ChiRightTotalRebase ChiRightTotalRebaseUnit ChiRightTotalEquationReflexive
  ChiRightUnrestrictionPathCongruence ChiTransportedEquationReflexivity EqualityMapCongruence
  ChiRightIdentityActualCone ChiForwardNaturality LastMapNaturality ChiRightRestrictionPoint
  ChiRestrictionEquation ChiRightConeLiftEquality ChiRightConePrecomposition ChiRightIdentityGeometry
  ChiRightIdentityJoin ChiRightIdentityOutgoing ChiRightConeTyping LastLiftTopChange.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ContractionReflexivityTyping ConeSubstitution EqualityTelescopeFormation
  FibrationUnaryWhiskering RenamingSound PasteSubstitution Presupposition ProductProjectionTyping
  ResultTypeFormation SelfPullSubstitution SourceSubstitution TermFormation UnaryMapEquations
  UnaryWhiskeringEquations CoherenceSound LiftArrowTransformEquations LaxCommaProjectionTransport
  SelfPullSupportingCoherences SphereBridgeTyping PullbackConeCenterComputation
  CylinderEvaluationPostcomposition JudgmentPresentations ResidualFormation LiftCarrierFormation
  CanonicalCylinderPostcomposition PullbackEndpointProjectionPasting PullbackLiftTotalArrow RunSound
  UnaryArrowTransport.

Section ChiRightTotalEquationBridgeProofs.
(* Read the top field transported by total-coordinate contraction as an explicit equation. *)
Import ListNotations.
Local Abbreviation w := (wk 2).
Local Abbreviation v := var.

Local Lemma equation_chain_from_paths Sigma Gamma variance side W X a b x y c d f e e' :
  let A := arrv variance side W X a b in
  let B := eqT A x y in
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma a (mapT W X)) -> derivable Sigma (j_tm Gamma b (mapT W X)) ->
  derivable Sigma (j_tm Gamma e (eqT B c d)) -> derivable Sigma (j_tm Gamma e' (eqT B d f)) ->
  derivable Sigma (j_tm Gamma (ChiTransportedEquationReflexivity.equation_chain variance side W X a b x y c d f e e')
    (eqT B c f)).
Proof.
  intros A B registry W_type X_type a_type b_type h h'.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry h)) as formed.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry h')) as formed'.
  destruct variance, side;
    destruct (typed_cell_endpoints _ _ _ _ _ _ _ formed) as (c_type & d_type);
    destruct (typed_cell_endpoints _ _ _ _ _ _ _ formed') as (_ & f_type);
    pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry d_type)) as eq_formed;
    destruct (typed_cell_endpoints _ _ _ _ _ _ _ eq_formed) as (x_type & y_type);
    lazymatch goal with
    | |- derivable _ (j_tm _ (ChiTransportedEquationReflexivity.equation_chain ?sgn ?sd _ _ _ _ _ _ _ _ _ _ _) _) =>
      exact (ChiTransportedEquationReflexivity.equation_chain_typed Sigma Gamma sgn sd W X a b x y c d f e e'
        W_type X_type a_type b_type x_type y_type c_type d_type f_type h h')
    end.
Qed.

Section Readout.
Context (variance : sign) (side : side) (E X p T u u' ell W t z m k r : tm).
Local Abbreviation A := (mapT W E).
Local Abbreviation a := (thenm W T E t u).
Local Abbreviation b := (thenm W T E t u').
Local Abbreviation prefix := (pre_lift_cell variance side W T E t u u' ell).
Local Abbreviation pref := (post_lift_cell variance side W E X a b prefix p).
Local Abbreviation m_type := (arrv variance side W E a z).
Local Abbreviation k_type := (right_cone_base_type variance side E X p T u' W t z).
Local Abbreviation r_type := (right_cone_comparison_type variance side E X p T u u' ell W t z m k).
Local Abbreviation rebased := (right_total_rebased_equation variance side E X p T u u' ell W t z m k r).
Local Abbreviation rebased_w := (right_total_rebased_equation variance side (w E) (w X) (w p) (w T) (w u) (w u')
  (w ell) (w W) (w t) (w z) (w m) (w k) (w r)).
Local Abbreviation explicit := (right_total_equation_explicit variance side W E X p a b z).
Local Abbreviation explicit_w := (right_total_equation_explicit variance side (w W) (w E) (w X) (w p) (w a) (w b) (w z)).
Local Abbreviation top := (ChiRightTotalRebase.top variance side E X p T u u' ell W t z m k).
Local Abbreviation eq_body := (ChiRightTotalRebase.motive variance side E X p T u u' ell W t z m k).
Local Abbreviation center := (ChiRightTotalRebase.at_point variance side E X p T u u' ell W t z m k r).
Local Abbreviation beta := (ChiRightTotalRebase.base_path variance side E X p T u u' ell W t z m k r).
Local Abbreviation I := (reflT A z).
Local Definition compare_motive := eqT eq_body (rebased_w (v 1) (v 0)) (explicit_w (v 1) (v 0) (w prefix) (w m) (w k) (w r)).
Local Definition compare_point :=
  ChiTransportedEquationReflexivity.equation_chain variance side W X (thenm W E X a p) (thenm W E X z p)
    (ChiRightConeRebase.image variance side W E X p a z (right_total_first_moved variance side W E a z z I m))
    (ChiRightConeRebase.composite variance side W E X p a b z pref (right_total_second_moved variance side W E X p b z z I k))
    (rebased z I) center (explicit z I prefix m k r) beta
    (explicit_total_reflexive_comparison variance side W E X p a b z prefix m k r).
Definition right_total_equation_explicit_readout B q :=
  con (ordinary_motive (ePt true 1 A z)) compare_motive compare_point [q;B].
Definition right_total_equation_explicit_readout_type B q :=
  eqT (top B q) (rebased B q) (explicit B q prefix m k r).
Local Lemma compare_motive_instance B q : (compare_motive[^ [q;B]]) = right_total_equation_explicit_readout_type B q.
Proof.
  unfold compare_motive, right_total_equation_explicit_readout_type. rewrite subst_eqT,
    ChiRightTotalRebase.motive_instance, ChiRightTotalRebase.rebased_equation_substitution,
    right_total_equation_explicit_substitution.
  now rewrite !SourceSubstitution.subst_args_cancel_wk.
Qed.

Theorem right_total_equation_explicit_readout_typed Sigma Gamma B q :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma E star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma p (mapT E X)) -> derivable Sigma (j_tm Gamma T star) ->
  derivable Sigma (j_tm Gamma u (mapT T E)) -> derivable Sigma (j_tm Gamma u' (mapT T E)) ->
  derivable Sigma (j_tm Gamma ell (arrv variance side T E u u')) ->
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma t (mapT W T)) ->
  derivable Sigma (j_tm Gamma z A) -> derivable Sigma (j_tm Gamma m m_type) ->
  derivable Sigma (j_tm Gamma k k_type) -> derivable Sigma (j_tm Gamma r r_type) ->
  derivable Sigma (j_tm Gamma B A) -> derivable Sigma (j_tm Gamma q (eqm W E z B)) ->
  derivable Sigma (j_tm Gamma (right_total_equation_explicit_readout B q) (right_total_equation_explicit_readout_type B q)).
Proof.
  intros registry E_type X_type p_type T_type u_type u'_type ell_type W_type t_type z_type m_typed k_typed r_typed B_type q_type.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry z_type)) as A_type.
  assert (gap : side_holds (s_gap Eq 1 A)) by (split; [discriminate|apply Nat.le_refl]).
  pose proof (ChiRightTotalRebase.frame_motive_typed Sigma Gamma variance side E X p T u u' ell W t z m k r
    registry E_type X_type p_type T_type u_type u'_type ell_type W_type t_type z_type m_typed k_typed r_typed)
    as eq_motive.
  pose proof (ChiRightUnrestrictionPathCongruence.maps_equality_frame_typed Sigma Gamma W E z
    registry A_type z_type gap) as (frame & new_z & path).
  set (D := equality_path_frame true 1 A z).
  set (F := D ++ Gamma).
  fold F in frame, new_z, path, eq_motive.
  pose proof (fun x C typed => weaken_typed_term_aligned Sigma Gamma D x C registry frame typed) as weaken.
  pose proof (weaken E star E_type) as e_w.
  pose proof (weaken X star X_type) as x_w.
  pose proof (weaken p (mapT E X) p_type) as p_w.
  pose proof (weaken T star T_type) as T_w.
  pose proof (weaken W star W_type) as W_w.
  pose proof (weaken t (mapT W T) t_type) as t_w.
  pose proof (weaken u (mapT T E) u_type) as u_w.
  pose proof (weaken u' (mapT T E) u'_type) as u'_w.
  pose proof (weaken ell (arrv variance side T E u u') ell_type) as ell_w.
  pose proof (weaken z A z_type) as z_w.
  pose proof (weaken m m_type m_typed) as m_w.
  pose proof (weaken k k_type k_typed) as k_w.
  pose proof (weaken r r_type r_typed) as r_w.
  assert (width : length D = 2) by reflexivity.
  rewrite width in e_w, x_w, p_w, T_w, W_w, t_w, u_w, u'_w, ell_w, z_w, m_w, k_w, r_w.
  rewrite ChiRightUnrestrictionCongruence.wk_ty_as_sub, FibrationUnaryWhiskering.whisker_type_substitution in ell_w, m_w.
  rewrite ChiRightUnrestrictionCongruence.wk_ty_as_sub, right_cone_base_type_substitution in k_w.
  rewrite ChiRightUnrestrictionCongruence.wk_ty_as_sub, right_cone_comparison_type_substitution in r_w.
  unfold MorphismTelescopeFormation.shift_variables in ell_w, m_w, k_w, r_w.
  rewrite <- !wk_as_sub in ell_w, m_w, k_w, r_w.
  assert (a_shape : w a = thenm (w W) (w T) (w E) (w t) (w u)).
  { rewrite !wk_as_sub, subst_thenm. reflexivity. }
  assert (b_shape : w b = thenm (w W) (w T) (w E) (w t) (w u')).
  { rewrite !wk_as_sub, subst_thenm. reflexivity. }
  rewrite a_shape in m_w.
  pose proof (thenm_typed Sigma F (w W) (w T) (w E) (w t) (w u) W_w T_w e_w t_w u_w) as aw.
  pose proof (thenm_typed Sigma F (w W) (w T) (w E) (w t) (w u') W_w T_w e_w t_w u'_w) as bw.
  pose proof (pre_lift_cell_typed Sigma F variance side (w W) (w T) (w E) (w t) (w u) (w u') (w ell)
    registry W_w T_w e_w t_w u_w u'_w ell_w) as prefix_w.
  assert (prefix_shape : w prefix = pre_lift_cell variance side (w W) (w T) (w E) (w t) (w u) (w u') (w ell)).
  { rewrite !wk_as_sub, UnaryWhiskeringEquations.pre_lift_cell_substitution. reflexivity. }
  assert (k_weakened : derivable Sigma (j_tm F (w k)
    (right_cone_base_type variance side (w E) (w X) (w p) (w T) (w u') (w W) (w t) (w z)))).
  { rewrite !wk_as_sub. rewrite !wk_as_sub in k_w. exact k_w. }
  assert (r_weakened : derivable Sigma (j_tm F (w r)
    (right_cone_comparison_type variance side (w E) (w X) (w p) (w T) (w u) (w u') (w ell) (w W) (w t)
      (w z) (w m) (w k)))).
  { rewrite !wk_as_sub. rewrite !wk_as_sub in r_w. exact r_w. }
  pose proof (ChiRightTotalRebase.equation_at Sigma F variance side (w E) (w X) (w p) (w T) (w u) (w u') (w ell)
    (w W) (w t) (w z) (w m) (w k) (w r) registry e_w x_w p_w T_w u_w u'_w ell_w W_w t_w z_w m_w k_weakened r_weakened
    (v 1) (v 0) new_z path) as rebased_formed.
  rewrite ChiRightEquationTransport.right_comparison_shape in r_weakened.
  pose proof (right_total_equation_explicit_typed Sigma F variance side (w W) (w E) (w X) (w p)
    (thenm (w W) (w T) (w E) (w t) (w u)) (thenm (w W) (w T) (w E) (w t) (w u'))
    (w z) (v 1) (v 0) _ (w m) (w k) (w r)
    registry W_w e_w x_w p_w aw bw z_w new_z path prefix_w m_w k_weakened r_weakened) as explicit_formed.
  unfold ChiRightTotalRebase.top in rebased_formed.
  assert (mot : derivable Sigma (j_ty F compare_motive)).
  {
    unfold compare_motive.
    rewrite a_shape, b_shape, prefix_shape.
    unfold ChiRightTotalRebase.motive. cbv zeta.
    eapply equality_type_formation_at_last_gap.
    - exact eq_motive.
    - exact rebased_formed.
    - rewrite ChiRightEquationTransport.right_comparison_shape. exact explicit_formed.
  }
  pose proof (ChiRightTotalRebase.beta_typed Sigma Gamma variance side E X p T u u' ell W t z m k r
    registry E_type X_type p_type T_type u_type u'_type ell_type W_type t_type z_type m_typed k_typed r_typed) as beta_type.
  pose proof (thenm_typed Sigma Gamma W T E t u W_type T_type E_type t_type u_type) as a_type.
  pose proof (thenm_typed Sigma Gamma W T E t u' W_type T_type E_type t_type u'_type) as b_type.
  pose proof (pre_lift_cell_typed Sigma Gamma variance side W T E t u u' ell registry W_type T_type E_type
    t_type u_type u'_type ell_type) as prefix_type.
  rewrite ChiRightEquationTransport.right_comparison_shape in r_typed.
  pose proof (explicit_total_reflexive_comparison_typed variance side W E X p a b z prefix m k r Sigma Gamma
    registry W_type E_type X_type p_type a_type b_type z_type prefix_type m_typed k_typed r_typed) as explicit_beta.
  pose proof (thenm_typed Sigma Gamma W E X a p W_type E_type X_type a_type p_type) as on_a.
  pose proof (thenm_typed Sigma Gamma W E X z p W_type E_type X_type z_type p_type) as on_z.
  unfold ChiRightTotalRebase.top in beta_type.
  rewrite ChiRightEquationTransport.right_comparison_shape in beta_type.
  assert (point : derivable Sigma (j_tm Gamma compare_point (compare_motive[^ [I;z]]))).
  {
    rewrite compare_motive_instance.
    unfold compare_point, right_total_equation_explicit_readout_type, ChiRightTotalRebase.top.
    rewrite ChiRightEquationTransport.right_comparison_shape.
    lazymatch goal with
    | |- derivable _ (j_tm _ (ChiTransportedEquationReflexivity.equation_chain ?sgn ?sd
        ?W ?X ?a ?z ?x ?y ?f ?g ?j ?e ?e') _) =>
      exact (equation_chain_from_paths Sigma Gamma sgn sd W X a z x y f g j e e'
        registry W_type X_type on_a on_z beta_type explicit_beta)
    end.
  }
  unfold right_total_equation_explicit_readout.
  rewrite <- compare_motive_instance.
  apply equality_path_eliminate_typed; try eassumption.
  - destruct variance, side; discriminate.
Qed.
End Readout.
End ChiRightTotalEquationBridgeProofs.

Section ChiRightUnrestrictionIdentityAtConeProofs.
(* Identity precomposition in the ordinary-morphism proof of right unrestriction. *)
Import ListNotations.
(* Prefer the local cone formulas to expanding shared arrow operations. *)
Local Strategy 1000 [thenm postc glue PullbackLiftTotalArrow.move_lift_leg post_lift_cell].
Local Abbreviation v := var.
Local Abbreviation post := PullbackEndpointProjectionPasting.post_path.
Local Abbreviation chain := cylinder_endpoint_chain.
Local Abbreviation inv := reverse_map_equality.

Section Center.
Context (variance : sign) (side : side) (E X p T u u' ell V h W t z m k r : tm).
Local Abbreviation H := (restricted_chi_right variance side E X p T u u' ell V h).
Local Abbreviation eA := (thenm V T E h u).
Local Abbreviation eB := (thenm V T E h u').
Local Abbreviation eL := (pre_lift_cell variance side V T E h u u' ell).
Local Abbreviation s := (thenm W V T t h).
Local Abbreviation s0 := (thenm W W T (id_ob W) s).
Local Abbreviation z0 := (thenm W W E (id_ob W) z).
Local Abbreviation qp := (unit_l W T s).
Local Abbreviation beta := (unit_l W E z).
Local Abbreviation outer := (inv W T s0 s qp).
Local Abbreviation fixed := (reflT (mapT W T) s).
Local Abbreviation explicit_precomposed_return := (ChiRightIdentityActualCone.explicit_precomposed_return variance side E X p T u u' ell V h W t z m k r).
Local Abbreviation pointwise_return := (ChiRightIdentityActualCone.pointwise_return variance side E X p T u u' ell V h W t z m k r).
Local Abbreviation actual_fields := (ChiRightIdentityActualCone.actual_fields variance side E X p T u u' ell V h W t z m k r).
Local Abbreviation returned_fields := (ChiRightIdentityActualCone.returned_fields variance side E X p T u u' ell V h W t z m k r).
Local Abbreviation m0 := (nth 2 actual_fields (v 0)).
Local Abbreviation k0 := (nth 1 actual_fields (v 0)).
Local Abbreviation r0 := (nth 0 actual_fields (v 0)).
Local Abbreviation m1 := (nth 2 returned_fields (v 0)).
Local Abbreviation k1 := (nth 1 returned_fields (v 0)).
Local Abbreviation r1 := (nth 0 returned_fields (v 0)).
Local Abbreviation first_comparison := (ChiRightIdentityActualCone.first_comparison variance side E T u V h W t z m).
Local Abbreviation second_comparison := (ChiRightIdentityActualCone.second_comparison variance side E X p T u' V h W t z k).
Local Abbreviation identity_precomposition_top := (ChiRightIdentityActualCone.identity_precomposition_top variance side E X p T u u' ell V h W t z m k r).
Local Abbreviation identity_precomposition_top_type := (ChiRightIdentityActualCone.identity_precomposition_top_type variance side E X p T u u' ell V h W t z m k r).
Local Abbreviation pointwise_top_type := (ChiRightIdentityActualCone.pointwise_top_type variance side E X p T u u' ell V h W t z m k r).
Local Definition chirightunrestrictionidentityatcone_a c := thenm W T E s c.
Local Definition d c := thenm W T E s0 c.
Local Definition f c := thenm W V E t (thenm V T E h c).
Local Definition source c := inv W E (chirightunrestrictionidentityatcone_a c) (f c) (assoc3 W V T E t h c).
Local Definition back c := post W T E c s s0 outer.
Local Definition unit c := post W T E c s s fixed.
Local Abbreviation m2 := (right_total_first_moved variance side W E (f u) z0 z beta m0).
Local Abbreviation k2 := (right_total_second_moved variance side W E X p (f u') z0 z beta k0).
Local Abbreviation right_prefix := (pre_lift_cell variance side W V E t eA eB eL).
Local Abbreviation r2 := (right_total_equation_explicit variance side W E X p (f u) (f u') z0 z beta right_prefix m0 k0 r0).

Theorem identity_precomposition_lower_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma E star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma p (mapT E X)) -> derivable Sigma (j_tm Gamma T star) ->
  derivable Sigma (j_tm Gamma u (mapT T E)) -> derivable Sigma (j_tm Gamma u' (mapT T E)) ->
  derivable Sigma (j_tm Gamma ell (arrv variance side T E u u')) ->
  derivable Sigma (j_tm Gamma V star) -> derivable Sigma (j_tm Gamma h (mapT V T)) ->
  derivable Sigma (j_tm Gamma t (mapT W V)) ->
  derivable Sigma (j_args Gamma [r;k;m;z;s;W] (sg_ctx (entries (Rsg variance side E X p T u u' ell)))) ->
  derivable Sigma (j_tm Gamma k0 (right_cone_base_type variance side E X p V eB W t z0)) ->
  derivable Sigma (j_tm Gamma first_comparison (eqT (arrv variance side W E (f u) z) m2 m1)) /\
  derivable Sigma (j_tm Gamma second_comparison (eqT (right_cone_base_type variance side E X p V eB W t z) k2 k1)).
Proof.
  intros registry E_type X_type p_type T_type u_type u'_type ell_type V_type h_type t_type fields incoming_type.
  destruct (read_right_cone Sigma Gamma variance side E X p T u u' ell W s z m k r fields) as (left & k_type & _).
  destruct (read_left_cone Sigma Gamma variance side E T u W s z m left) as (W_type & s_type & z_type & m_type).
  pose proof (object_identity_typed Sigma Gamma W W_type) as identity_type.
  pose proof (thenm_typed Sigma Gamma W W T (id_ob W) s W_type W_type T_type identity_type s_type) as s0_type.
  pose proof (thenm_typed Sigma Gamma W W E (id_ob W) z W_type W_type E_type identity_type z_type) as z0_type.
  pose proof (left_unit_typed Sigma Gamma W T s W_type T_type s_type) as qp_type.
  pose proof (unary_map_refl_typed Sigma Gamma W T s W_type T_type s_type) as fixed_type.
  pose proof (reverse_map_equality_typed Sigma Gamma W T s0 s qp W_type T_type s0_type s_type qp_type) as inv_type.
  pose proof (fun c typed => thenm_typed Sigma Gamma W T E s c W_type T_type E_type s_type typed) as a_type.
  pose proof (fun c typed => thenm_typed Sigma Gamma W T E s0 c W_type T_type E_type s0_type typed) as d_type.
  pose proof (fun c typed => thenm_typed Sigma Gamma W V E t (thenm V T E h c) W_type V_type E_type t_type
    (thenm_typed Sigma Gamma V T E h c V_type T_type E_type h_type typed)) as f_type.
  pose proof (fun c typed => reverse_map_equality_typed Sigma Gamma W E (chirightunrestrictionidentityatcone_a c) (f c) (assoc3 W V T E t h c)
    W_type E_type (a_type c typed) (f_type c typed)
    (assoc3_typed Sigma Gamma W V T E t h c W_type V_type T_type E_type t_type h_type typed)) as source_type.
  pose proof (fun c typed => sphere_post_equation_typed Sigma Gamma W T E s s0 outer c registry
    W_type T_type E_type s_type s0_type inv_type typed) as back_type.
  pose proof (fun c typed => sphere_post_equation_typed Sigma Gamma W T E s s fixed c registry
    W_type T_type E_type s_type s_type fixed_type typed) as unit_type.
  pose proof (assoc3_typed Sigma Gamma W W T E (id_ob W) s u W_type W_type T_type E_type
    identity_type s_type u_type) as alpha_type.
  pose proof (identity_join_typed Sigma Gamma W T E s u W_type T_type E_type s_type u_type) as joined.
  pose proof (back_type u u_type) as back_first.
  pose proof (unit_type u u_type) as unit_first.
  pose proof (source_type u u_type) as source_first.
  assert (first : derivable Sigma (j_tm Gamma first_comparison
    (incoming_identity_field_type W E (chirightunrestrictionidentityatcone_a u) z (chirightunrestrictionidentityatcone_a u) (d u) (f u) (ChiRightIdentityJoin.alpha W T E s u)
      (back u) (source u) (unit u) variance side m))).
  {
    unfold ChiRightIdentityActualCone.first_comparison.
    apply incoming_identity_field_typed.
    - exact W_type.
    - exact E_type.
    - exact (a_type u u_type).
    - exact z_type.
    - exact (a_type u u_type).
    - exact (d_type u u_type).
    - exact (f_type u u_type).
    - lazymatch goal with |- ?goal => exact (alpha_type <: goal) end.
    - lazymatch goal with |- ?goal => exact (back_first <: goal) end.
    - lazymatch goal with |- ?goal => exact (source_first <: goal) end.
    - lazymatch goal with |- ?goal => exact (unit_first <: goal) end.
    - lazymatch goal with |- ?goal => exact (joined <: goal) end.
    - lazymatch goal with |- ?goal => exact (m_type <: goal) end.
  }
  pose proof (assoc3_typed Sigma Gamma W W T E (id_ob W) s u' W_type W_type T_type E_type
    identity_type s_type u'_type) as alpha_second.
  pose proof (identity_join_typed Sigma Gamma W T E s u' W_type T_type E_type s_type u'_type) as joined_second.
  assert (second : derivable Sigma (j_tm Gamma second_comparison
    (identity_outgoing_comparison_type variance side W E X (chirightunrestrictionidentityatcone_a u') z (chirightunrestrictionidentityatcone_a u') (d u') (f u') p
      (ChiRightIdentityJoin.alpha W T E s u') (back u') (source u') (unit u') k))).
  {
    unfold ChiRightIdentityActualCone.second_comparison.
    apply identity_outgoing_comparison_typed.
    - exact registry.
    - exact W_type.
    - exact E_type.
    - exact X_type.
    - exact (a_type u' u'_type).
    - exact z_type.
    - exact (a_type u' u'_type).
    - exact (d_type u' u'_type).
    - exact (f_type u' u'_type).
    - exact p_type.
    - exact alpha_second.
    - exact (back_type u' u'_type).
    - exact (source_type u' u'_type).
    - exact (unit_type u' u'_type).
    - lazymatch goal with |- ?goal => exact (joined_second <: goal) end.
    - lazymatch goal with |- ?goal => exact (k_type <: goal) end.
    - lazymatch goal with |- ?goal => exact (incoming_type <: goal) end.
  }
  split.
  - unfold ChiRightIdentityActualCone.first_comparison, ChiRightIdentityActualCone.actual_fields, ChiRightIdentityActualCone.returned_fields, ChiRightIdentityActualCone.explicit_precomposed_return, ChiRightIdentityActualCone.pointwise_return,
      right_unrestriction_at_cone, right_unrestriction_at_prefix.
    cbn [nth]. unfold incoming_identity_field_type, ChiRightIdentityGeometry.m2, ChiRightIdentityGeometry.m1,
      ChiRightIdentityGeometry.m0, ChiRightIdentityGeometry.result in first.
    cbv beta iota zeta delta [right_total_first_moved ChiRightUnrestriction.m_at_t ChiRightUnrestriction.original
      ChiRightUnrestriction.indexed ChiRightUnrestriction.restricted ChiRightUnrestriction.transport ChiRightUnrestriction.back
      ChiRightUnrestriction.flat ChiRightUnrestriction.middle ChiRightUnrestriction.constant
      ChiRightIdentityGeometry.m1 ChiRightIdentityGeometry.m0 ChiRightIdentityGeometry.raw
      ChiRightIdentityGeometry.src ChiRightIdentityGeometry.dst ChiRightIdentityGeometry.fixed ChiRightIdentityGeometry.z_back
      ChiRightIdentityGeometry.a0 ChiRightIdentityGeometry.z0 ChiRightIdentityGeometry.pre_obj
      ChiRightConePrecomposition.precomposed_right_first ChiRightConePrecomposition.pulled_m
      ChiRightConePrecomposition.pulled ChiRightConePrecomposition.a ChiRestrictionEquation.restrict_m
      ChiRestrictionEquation.source ChiRestrictionEquation.target ChiRestrictionEquation.reassociate
      ChiRestrictionEquation.restrict ChiRestrictionEquation.tt_
      ChiRightIdentityActualCone.a ChiRightIdentityActualCone.d ChiRightIdentityActualCone.f
      ChiRightIdentityActualCone.back ChiRightIdentityActualCone.source ChiRightIdentityActualCone.unit
      chirightunrestrictionidentityatcone_a d f back source unit] in first |- *.
    exact first.
  - assert (incoming_shape :
      incoming_outgoing variance side W E X (chirightunrestrictionidentityatcone_a u') z (chirightunrestrictionidentityatcone_a u') (d u') (f u') p
        (ChiRightIdentityJoin.alpha W T E s u') (back u') (source u') k = k0).
    { unfold ChiRightIdentityActualCone.actual_fields, ChiRightIdentityActualCone.explicit_precomposed_return, right_unrestriction_at_cone, right_unrestriction_at_prefix.
      cbn [nth].
      cbv beta iota zeta delta [ChiRightUnrestriction.k_at_t ChiRightUnrestriction.original
        ChiRightUnrestriction.indexed ChiRightUnrestriction.restricted ChiRightUnrestriction.transport ChiRightUnrestriction.back
        ChiRightUnrestriction.flat ChiRightUnrestriction.middle ChiRightUnrestriction.constant
        ChiRightEquationTransport.moved_k ChiRightEquationTransport.on
        ChiRightIdentityOutgoing.incoming_outgoing ChiRightIdentityOutgoing.k3 ChiRightIdentityOutgoing.k2
        ChiRightIdentityOutgoing.k1 ChiRightIdentityOutgoing.l4 ChiRightIdentityOutgoing.r4 ChiRightIdentityOutgoing.l3
        ChiRightIdentityOutgoing.r3 ChiRightIdentityOutgoing.l2 ChiRightIdentityOutgoing.r2 ChiRightIdentityOutgoing.post_eq
        ChiRightIdentityGeometry.src ChiRightIdentityGeometry.fixed ChiRightIdentityGeometry.flat ChiRightIdentityGeometry.on
        ChiRightIdentityGeometry.a0 ChiRightIdentityGeometry.z0 ChiRightIdentityGeometry.pre_obj
        ChiRightConePrecomposition.precomposed_right_second ChiRightConePrecomposition.pulled_k
        ChiRightConePrecomposition.pulled_base ChiRightConePrecomposition.flat_base ChiRightConePrecomposition.nested_k
        ChiRightConePrecomposition.base ChiRightConePrecomposition.boundary ChiRightConePrecomposition.pulled ChiRightConePrecomposition.b
        ChiRestrictionEquation.restrict_k ChiRestrictionEquation.posted_reassociate ChiRestrictionEquation.final_path
        ChiRestrictionEquation.post_path ChiRestrictionEquation.projected
        ChiRestrictionEquation.source ChiRestrictionEquation.target ChiRestrictionEquation.reassociate
        ChiRestrictionEquation.restrict ChiRestrictionEquation.tt_
        chirightunrestrictionidentityatcone_a d f back source].
      reflexivity. }
    assert (returned_shape :
      ChiRightIdentityOutgoing.desired variance side W E X (chirightunrestrictionidentityatcone_a u') z (chirightunrestrictionidentityatcone_a u') (f u') p (source u') (unit u') k = k1).
    { unfold ChiRightIdentityActualCone.returned_fields, ChiRightIdentityActualCone.pointwise_return, right_unrestriction_at_cone, right_unrestriction_at_prefix.
      cbn [nth].
      cbv beta iota zeta delta [ChiRightUnrestriction.k_at_t ChiRightUnrestriction.original
        ChiRightUnrestriction.indexed ChiRightUnrestriction.restricted ChiRightUnrestriction.transport ChiRightUnrestriction.back
        ChiRightUnrestriction.flat ChiRightUnrestriction.middle ChiRightUnrestriction.constant
        ChiRightEquationTransport.moved_k ChiRightEquationTransport.on
        ChiRightIdentityOutgoing.desired ChiRightIdentityOutgoing.L ChiRightIdentityOutgoing.R ChiRightIdentityOutgoing.post_eq
        ChiRightIdentityGeometry.dst ChiRightIdentityGeometry.fixed ChiRightIdentityGeometry.on
        chirightunrestrictionidentityatcone_a f source unit].
      reflexivity. }
    unfold identity_outgoing_comparison_type, ChiRightIdentityOutgoing.chosen in second.
    rewrite incoming_shape, returned_shape in second.
    unfold right_cone_base_type.
    exact second.
Qed.
Definition identity_precomposition_moved :=
  lft H [ChiRightTotalRebase.right_total_rebased_equation variance side E X p V eA eB eL W t z0 m0 k0 r0 z beta;
    k2;m2;z;t;W] 0.
Definition identity_precomposition_moved_explicit := lft H [r2;k2;m2;z;t;W] 0.
Definition identity_precomposition_common := lft H [identity_precomposition_top;k1;m1;z;t;W] 0.

Definition identity_precomposition_return top :=
  let base := right_total_rebase_lift variance side E X p V eA eB eL W t z0 m0 k0 r0 z beta in
  let explicit := last_lift_top_change true (gap_at side) H W
    (right_cone_comparison_type variance side E X p V eA eB eL W t z m2 k2) [k2;m2;z;t;W]
    (ChiRightTotalRebase.right_total_rebased_equation variance side E X p V eA eB eL W t z0 m0 k0 r0 z beta) r2
    (right_total_equation_explicit_readout variance side E X p V eA eB eL W t z0 m0 k0 r0 z beta) in
  let lower := right_cone_rebase_lift variance side E X p V eA eB eL W t z m2 k2 r2 m1 k1 first_comparison second_comparison in
  let upper := last_lift_top_change true (gap_at side) H W
    (right_cone_comparison_type variance side E X p V eA eB eL W t z m1 k1) [k1;m1;z;t;W]
    identity_precomposition_top r1 top in
  chain W (gen H 0) explicit_precomposed_return identity_precomposition_moved pointwise_return base
    (chain W (gen H 0) identity_precomposition_moved identity_precomposition_moved_explicit pointwise_return explicit
      (chain W (gen H 0) identity_precomposition_moved_explicit identity_precomposition_common pointwise_return lower upper)).

Theorem identity_precomposition_return_data_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma E star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma p (mapT E X)) -> derivable Sigma (j_tm Gamma T star) ->
  derivable Sigma (j_tm Gamma u (mapT T E)) -> derivable Sigma (j_tm Gamma u' (mapT T E)) ->
  derivable Sigma (j_tm Gamma ell (arrv variance side T E u u')) ->
  derivable Sigma (j_tm Gamma V star) -> derivable Sigma (j_tm Gamma h (mapT V T)) ->
  derivable Sigma (j_tm Gamma t (mapT W V)) ->
  derivable Sigma (j_args Gamma [r;k;m;z;s;W] (sg_ctx (entries (Rsg variance side E X p T u u' ell)))) ->
  (derivable Sigma (j_tm Gamma identity_precomposition_top pointwise_top_type) /\
   derivable Sigma (j_tm Gamma r1 pointwise_top_type)) /\
  forall top, derivable Sigma (j_tm Gamma top identity_precomposition_top_type) ->
  derivable Sigma (j_tm Gamma (identity_precomposition_return top)
    (eqm W (gen H 0) explicit_precomposed_return pointwise_return)).
Proof.
  intros registry E_type X_type p_type T_type u_type u'_type ell_type V_type h_type t_type fields.
  destruct (read_right_cone Sigma Gamma variance side E X p T u u' ell W s z m k r fields) as (left & _).
  destruct (read_left_cone Sigma Gamma variance side E T u W s z m left) as (W_type & s_type & z_type & _).
  pose proof (object_identity_typed Sigma Gamma W W_type) as Id_type.
  pose proof (thenm_typed Sigma Gamma W W E (id_ob W) z W_type W_type E_type Id_type z_type) as z0_type.
  pose proof (left_unit_typed Sigma Gamma W E z W_type E_type z_type) as beta_type.
  pose proof (unary_map_refl_typed Sigma Gamma W T s W_type T_type s_type) as fixed_type.
  pose proof (thenm_typed Sigma Gamma V T E h u V_type T_type E_type h_type u_type) as A_type.
  pose proof (thenm_typed Sigma Gamma V T E h u' V_type T_type E_type h_type u'_type) as B_type.
  pose proof (pre_lift_cell_typed Sigma Gamma variance side V T E h u u' ell registry V_type T_type E_type h_type
    u_type u'_type ell_type) as arrow_type.
  destruct (identity_precomposition_actual_data_typed variance side E X p T u u' ell V h W t z m k r Sigma Gamma
    registry E_type X_type p_type T_type u_type u'_type ell_type V_type h_type t_type fields)
    as (actual_type & signature & fields0).
  pose proof (right_unrestriction_at_cone_typed variance side W E X p T u u' ell V h t s fixed z m k r
    Sigma Gamma registry E_type X_type p_type T_type u_type u'_type ell_type V_type h_type t_type fixed_type fields)
    as return_type.
  change (derivable Sigma (j_tm Gamma pointwise_return (mapT W (gen H 0)))) in return_type.
  assert (return_shape : pointwise_return = lft H [r1;k1;m1;z;t;W] 0).
  { unfold ChiRightIdentityActualCone.returned_fields, ChiRightIdentityActualCone.pointwise_return, right_unrestriction_at_cone, right_unrestriction_at_prefix.
    cbn [nth]. reflexivity. }
  pose proof return_type as return_rule. rewrite return_shape in return_rule.
  apply term_derivation_iff in return_rule as (ps1 & row1 & typed1).
  destruct (lift_rule_inputs _ _ _ _ _ _ _ row1 typed1) as (_ & _ & _ & fields1).
  destruct (read_right_cone Sigma Gamma variance side E X p V eA eB eL W t z0 m0 k0 r0 fields0)
    as (left0 & k0_type & r0_type).
  destruct (read_right_cone Sigma Gamma variance side E X p V eA eB eL W t z m1 k1 r1 fields1)
    as (left1 & k1_type & r1_type).
  destruct (read_left_cone Sigma Gamma variance side E V eA W t z0 m0 left0) as (_ & _ & _ & m0_type).
  destruct (read_left_cone Sigma Gamma variance side E V eA W t z m1 left1) as (_ & _ & _ & m1_type).
  pose proof (identity_precomposition_lower_typed Sigma Gamma registry E_type X_type p_type T_type u_type u'_type
    ell_type V_type h_type t_type fields k0_type) as (first & second).
  destruct (LaxCommaProjectionTransport.directed_equality_endpoints Sigma Gamma variance side W E (f u) z
    _ _ _ registry first) as (m2_type & _).
  assert (k2_type : derivable Sigma (j_tm Gamma k2 (right_cone_base_type variance side E X p V eB W t z))).
  { unfold right_cone_base_type in second |- *.
    exact (Logic.proj1 (LaxCommaProjectionTransport.directed_equality_endpoints Sigma Gamma variance side W X
      _ _ _ _ _ registry second)). }
  pose proof (right_total_rebase_lift_typed Sigma Gamma variance side E X p V eA eB eL W t z0 m0 k0 r0
    registry E_type X_type p_type V_type A_type B_type arrow_type W_type t_type z0_type m0_type k0_type r0_type
    z beta z_type beta_type) as base.
  pose proof (right_total_equation_explicit_readout_typed variance side E X p V eA eB eL W t z0 m0 k0 r0 Sigma Gamma
    z beta registry E_type X_type p_type V_type A_type B_type arrow_type W_type t_type z0_type m0_type k0_type r0_type
    z_type beta_type) as readout.
  set (r_con := right_total_rebased_equation variance side E X p V eA eB eL W t z0 m0 k0 r0 z beta).
  set (top_rebased := right_cone_comparison_type variance side E X p V eA eB eL W t z m2 k2).
  assert (readout_aligned : derivable Sigma (j_tm Gamma
    (right_total_equation_explicit_readout variance side E X p V eA eB eL W t z0 m0 k0 r0 z beta)
    (eqT top_rebased r_con r2))).
  { unfold top_rebased, r_con, right_total_equation_explicit_readout_type, ChiRightTotalRebase.top in *.
    exact readout. }
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry readout_aligned)) as readout_formed.
  assert (ends : derivable Sigma (j_tm Gamma r_con top_rebased) /\
    derivable Sigma (j_tm Gamma r2 top_rebased)).
  { unfold top_rebased in *; rewrite ChiRightEquationTransport.right_comparison_shape in *.
    destruct variance, side; exact (typed_cell_endpoints _ _ _ _ _ _ _ readout_formed). }
  destruct ends as (r_con_type & r2_type).
  pose proof (right_cone_tail_args Sigma Gamma variance side E X p V eA eB eL W t z m1 k1 left1 k1_type) as tail1.
  lazymatch type of base with derivable _ (j_tm _ ?term _) =>
    change (derivable Sigma (j_tm Gamma term (eqm W (gen H 0) explicit_precomposed_return identity_precomposition_moved))) in base end.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry base)) as base_formed.
  destruct (typed_cell_endpoints _ _ _ _ _ _ _ base_formed) as (_ & moved_type).
  assert (tail2 : derivable Sigma (j_args Gamma [k2;m2;z;t;W] (skipn 1 (sg_ctx (entries H))))).
  {
    pose proof moved_type as moved_rule.
    unfold identity_precomposition_moved in moved_rule.
    apply term_derivation_iff in moved_rule as (ps2 & row2 & typed2).
    destruct (lift_rule_inputs _ _ _ _ _ _ _ row2 typed2) as (_ & _ & _ & fields2).
    destruct (read_right_cone Sigma Gamma variance side E X p V eA eB eL W t z m2 k2 r_con fields2) as (left2 & _).
    exact (right_cone_tail_args Sigma Gamma variance side E X p V eA eB eL W t z m2 k2 left2 k2_type).
  }
  pose proof (right_cone_top_change_typed Sigma Gamma variance side E X p V eA eB eL W t z m2 k2 r_con r2 _
    registry signature tail2 (Logic.proj2 (term_presupposition _ _ _ _ registry r2_type))
    r_con_type r2_type readout_aligned) as explicit.
  pose proof (right_cone_rebase_lift_typed Sigma Gamma variance side E X p V eA eB eL W t z m2 k2 r2 m1 k1
    first_comparison second_comparison registry E_type X_type p_type V_type A_type B_type arrow_type W_type t_type
    z_type m2_type k2_type r2_type m1_type k1_type first second) as lower.
  lazymatch type of lower with derivable _ (j_tm _ ?term _) =>
    change (derivable Sigma (j_tm Gamma term (eqm W (gen H 0) identity_precomposition_moved_explicit identity_precomposition_common))) in lower end.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry lower)) as lower_formed.
  destruct (typed_cell_endpoints _ _ _ _ _ _ _ lower_formed) as (explicit_type & common_type).
  pose proof common_type as common_rule. unfold identity_precomposition_common in common_rule.
  apply term_derivation_iff in common_rule as (ps3 & row3 & typed3).
  destruct (lift_rule_inputs _ _ _ _ _ _ _ row3 typed3) as (_ & _ & _ & fields3).
  destruct (read_right_cone Sigma Gamma variance side E X p V eA eB eL W t z m1 k1 identity_precomposition_top fields3)
    as (_ & _ & common_top_type).
  split; [split; [exact common_top_type|exact r1_type]|].
  intros top top_type.
  pose proof (right_cone_top_change_typed Sigma Gamma variance side E X p V eA eB eL W t z m1 k1 identity_precomposition_top r1 top
    registry signature tail1 (Logic.proj2 (term_presupposition _ _ _ _ registry r1_type))
    common_top_type r1_type top_type) as upper.
  lazymatch type of upper with derivable _ (j_tm _ ?term _) =>
    change (derivable Sigma (j_tm Gamma term (eqm W (gen H 0) identity_precomposition_common pointwise_return))) in upper end.
  lazymatch type of explicit with derivable _ (j_tm _ ?term _) =>
    change (derivable Sigma (j_tm Gamma term (eqm W (gen H 0) identity_precomposition_moved identity_precomposition_moved_explicit))) in explicit end.
  destruct (Logic.proj1 (maps_formation_iff Sigma Gamma [W] (gen H 0))
    (Logic.proj2 (term_presupposition _ _ _ _ registry return_type))) as (_ & H_type & _).
  unfold identity_precomposition_return.
  exact (cylinder_endpoint_chain_typed Sigma Gamma W (gen H 0)
    explicit_precomposed_return identity_precomposition_moved pointwise_return _ _ W_type H_type
    actual_type moved_type return_type base
    (cylinder_endpoint_chain_typed Sigma Gamma W (gen H 0)
      identity_precomposition_moved identity_precomposition_moved_explicit pointwise_return _ _
      W_type H_type moved_type explicit_type return_type explicit
      (cylinder_endpoint_chain_typed Sigma Gamma W (gen H 0)
        identity_precomposition_moved_explicit identity_precomposition_common pointwise_return _ _
        W_type H_type explicit_type common_type return_type lower upper))).
Qed.
End Center.
End ChiRightUnrestrictionIdentityAtConeProofs.
