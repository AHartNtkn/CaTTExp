(* Read the prefix endpoint of the identity-precomposed cone equation. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CoherenceSound ContractionReflexivityTyping FibrationUnaryWhiskering
  CylinderEvaluationPostcomposition DirectedArrowEquality LiftArrowTransformEquations
  PullbackEndpointProjectionPasting PullbackLiftTotalArrow PullbackSquarePastingLaws
  CanonicalCylinderPostcomposition EqualityTelescopeFormation LaxCommaProjectionTransport Presupposition
  ProductProjectionTyping ResultTypeFormation RunSound SelfPullSupportingCoherences SphereBridgeTyping SubstitutionJudgment TermFormation UnaryArrowTransport UnaryMapEquations UnaryWhiskeringEquations.
From CaTTExp.Derived Require Import ChiRestrictionEquation ChiRightIdentityJoin
  ChiRightIdentityGeometry ChiRightIdentityPrefixBoundarySyntax ChiRightIdentityTransportAction ChiRightPrefixTransportTyping  ChiRightTotalEquationExplicit ChiRightUnrestriction LastMapNaturality.
Import ListNotations.
Local Abbreviation v := var.
Local Abbreviation move := PullbackLiftTotalArrow.move_lift_leg.
Local Abbreviation post := PullbackEndpointProjectionPasting.post_path.
Local Abbreviation inv := reverse_map_equality.
Local Abbreviation chain := cylinder_endpoint_chain.

Module Prefix := ChiRightIdentityPrefixBoundarySyntax.

(* Keep the shared maps and transport operations folded during conversion of the faces. *)
Local Strategy 1000 [thenm postc glue PullbackLiftTotalArrow.move_lift_leg
  directed_arrow_equality_chain post_lift_cell pre_lift_cell lift_transport_arrow_equation].

Section Formation.
Context (Sigma : list opaque) (Gamma : list ty) (variance : sign) (side : side)
  (W V T E X t h u u' ell p : tm).
Local Abbreviation I := (id_ob W).
Local Abbreviation s := (Prefix.s W V T t h).
Local Abbreviation s0 := (Prefix.s0 W V T t h).
Local Abbreviation a := (Prefix.a W V T E t h).
Local Abbreviation a0 := (Prefix.a0 W V T E t h).
Local Abbreviation d := (Prefix.d W V T E t h).
Local Abbreviation f := (Prefix.f W V T E t h).
Local Abbreviation alpha := (Prefix.alpha W V T E t h).
Local Abbreviation back := (Prefix.back W V T E t h).
Local Abbreviation unit := (Prefix.unit W V T E t h).
Local Abbreviation source := (Prefix.source W V T E t h).
Local Abbreviation past := (Prefix.past W V T E t h).
Local Abbreviation target := (Prefix.target W V T E t h).
Local Abbreviation joined := (Prefix.joined W V T E t h).
Local Abbreviation src_cert := (Prefix.src_cert W V T E X t h p).
Local Abbreviation on := (Prefix.on W E X p).
Local Abbreviation flat := (Prefix.flat W V T E X t h p).
Local Abbreviation fixed := (Prefix.fixed W E).
Local Abbreviation post_eq := (Prefix.post_eq W E X p).
Local Abbreviation raw := (Prefix.raw variance side W V T E X t h u u' ell p).
Local Abbreviation first := (Prefix.first variance side W V T E X t h u u' ell p).
Local Abbreviation original := (Prefix.original variance side W V T E X t h u u' ell p).
Local Abbreviation direct := (Prefix.direct variance side W V T E X t h u u' ell p).
Local Abbreviation result := (Prefix.result variance side W V T E X t h u u' ell p).
Local Abbreviation normalized := (Prefix.normalized variance side W V T E X t h u u' ell p).
Local Abbreviation arr x y := (arrv variance side W X (on x) (on y)).
Local Abbreviation ends x y :=
  (LaxCommaProjectionTransport.directed_equality_endpoints Sigma Gamma variance side W X (on x) (on y)).

Theorem identity_prefix_faces_typed :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma V star) -> derivable Sigma (j_tm Gamma T star) ->
  derivable Sigma (j_tm Gamma E star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma t (mapT W V)) -> derivable Sigma (j_tm Gamma h (mapT V T)) ->
  derivable Sigma (j_tm Gamma u (mapT T E)) -> derivable Sigma (j_tm Gamma u' (mapT T E)) ->
  derivable Sigma (j_tm Gamma ell (arrv variance side T E u u')) -> derivable Sigma (j_tm Gamma p (mapT E X)) ->
  derivable Sigma (j_tm Gamma (Prefix.change0 variance side W V T E X t h u u' ell p)
    (eqT (arr (d u) (d u')) (Prefix.normalize0 variance side W V T E X t h u u' p first)
      (Prefix.second variance side W V T E X t h u u' ell p))) /\
  derivable Sigma (j_tm Gamma (Prefix.change1 variance side W V T E X t h u u' ell p)
    (eqT (arr (f u) (f u')) (Prefix.normalize1 variance side W V T E X t h u u' p
      (Prefix.second variance side W V T E X t h u u' ell p)) result)) /\
  derivable Sigma (j_tm Gamma (Prefix.change2 variance side W V T E X t h u u' ell p)
    (eqT (arr (f u) (f u')) (Prefix.normalize2 variance side W V T E X t h u u' p result) result)) /\
  derivable Sigma (j_tm Gamma (Prefix.change_direct variance side W V T E X t h u u' ell p)
    (eqT (arr (f u) (f u')) direct result)).
Proof.
  intros registry W_type V_type T_type E_type X_type t_type h_type u_type u'_type ell_type p_type.
  pose proof (object_identity_typed Sigma Gamma W W_type) as id_type.
  pose proof (thenm_typed Sigma Gamma W V T t h W_type V_type T_type t_type h_type) as s_type.
  pose proof (thenm_typed Sigma Gamma W W T I s W_type W_type T_type id_type s_type) as s0_type.
  pose proof (fun c H => thenm_typed Sigma Gamma W T E s c W_type T_type E_type s_type H) as a_type.
  pose proof (fun c H => thenm_typed Sigma Gamma W W E I (a c) W_type W_type E_type id_type (a_type c H)) as a0_type.
  pose proof (fun c H => thenm_typed Sigma Gamma W T E s0 c W_type T_type E_type s0_type H) as d_type.
  pose proof (fun c H => thenm_typed Sigma Gamma V T E h c V_type T_type E_type h_type H) as pulled_type.
  pose proof (fun c H => thenm_typed Sigma Gamma W V E t (thenm V T E h c) W_type V_type E_type t_type
    (pulled_type c H)) as f_type.
  pose proof (fun x H => thenm_typed Sigma Gamma W E X x p W_type E_type X_type H p_type) as on_type.
  pose proof (fun x H => unary_map_refl_typed Sigma Gamma W E x W_type E_type H) as refl_type.
  pose proof (fun x y e H K J => sphere_post_equation_typed Sigma Gamma W E X x y e p registry
    W_type E_type X_type H K J p_type) as post_type.
  pose proof (fun c H => assoc3_typed Sigma Gamma W W T E I s c W_type W_type T_type E_type id_type s_type H) as alpha_type.
  pose proof (fun c H => reverse_map_equality_typed Sigma Gamma W E (a c) (f c)
    (assoc3 W V T E t h c) W_type E_type (a_type c H) (f_type c H)
    (assoc3_typed Sigma Gamma W V T E t h c W_type V_type T_type E_type t_type h_type H)) as source_type.
  pose proof (left_unit_typed Sigma Gamma W T s W_type T_type s_type) as q_type.
  pose proof (reverse_map_equality_typed Sigma Gamma W T s0 s (unit_l W T s) W_type T_type s0_type s_type q_type) as back_coord.
  pose proof (unary_map_refl_typed Sigma Gamma W T s W_type T_type s_type) as fixed_coord.
  pose proof (fun c H => sphere_post_equation_typed Sigma Gamma W T E s s0 _ c
    registry W_type T_type E_type s_type s0_type back_coord H) as back_type.
  pose proof (fun c H => sphere_post_equation_typed Sigma Gamma W T E s s _ c
    registry W_type T_type E_type s_type s_type fixed_coord H) as unit_type.
  pose proof (fun c H => cylinder_endpoint_chain_typed Sigma Gamma W E (f c) (a c) (d c) (source c) (back c)
    W_type E_type (f_type c H) (a_type c H) (d_type c H) (source_type c H) (back_type c H)) as past_type.
  pose proof (fun c H => cylinder_endpoint_chain_typed Sigma Gamma W E (f c) (a c) (a c) (source c) (unit c)
    W_type E_type (f_type c H) (a_type c H) (a_type c H) (source_type c H) (unit_type c H)) as target_type.
  pose proof (pre_lift_cell_typed Sigma Gamma variance side W T E s u u' ell registry
    W_type T_type E_type s_type u_type u'_type ell_type) as prefix_type.
  pose proof (pre_lift_cell_typed Sigma Gamma variance side W W E I (a u) (a u') _ registry
    W_type W_type E_type id_type (a_type u u_type) (a_type u' u'_type) prefix_type) as raw_prefix_type.
  pose proof (pre_lift_cell_typed Sigma Gamma variance side W T E s0 u u' ell registry
    W_type T_type E_type s0_type u_type u'_type ell_type) as observed_prefix_type.
  pose proof (pre_lift_cell_typed Sigma Gamma variance side V T E h u u' ell registry
    V_type T_type E_type h_type u_type u'_type ell_type) as restricted.
  pose proof (pre_lift_cell_typed Sigma Gamma variance side W V E t _ _ _ registry
    W_type V_type E_type t_type (pulled_type u u_type) (pulled_type u' u'_type) restricted) as final_prefix_type.
  pose proof (right_precompose_prefix_typed Sigma Gamma variance side W W T E I s u u' ell
    W_type W_type T_type E_type id_type s_type u_type u'_type ell_type) as from0.
  pose proof (ChiRightUnrestriction.prefix_readout_typed Sigma Gamma variance side W V T E t h u u' ell s0 _
    registry W_type V_type T_type E_type t_type h_type u_type u'_type ell_type s0_type back_coord) as from1.
  pose proof (ChiRightUnrestriction.prefix_readout_typed Sigma Gamma variance side W V T E t h u u' ell s _
    registry W_type V_type T_type E_type t_type h_type u_type u'_type ell_type s_type fixed_coord) as from_direct.
  pose proof (ChiRightTotalEquationExplicit.moved_prefix_same_typed Sigma Gamma variance side W E (f u) (f u') _
    W_type E_type (f_type u u_type) (f_type u' u'_type) final_prefix_type) as from2.
  unfold ChiRestrictionEquation.precompose_type in from0.
  unfold ChiRightUnrestriction.prefix_type in from1, from_direct.
  unfold ChiRightTotalEquationExplicit.moved_prefix_same_type in from2.
  pose proof (right_prefix_face_typed Sigma Gamma variance side W E X p (a0 u) (a0 u') (d u) (d u') (alpha u) (alpha u')
    _ _ (ChiRestrictionEquation.chi_precompose_comparison variance side W W T E I s u u' ell) registry W_type E_type X_type p_type (a0_type u u_type) (a0_type u' u'_type) (d_type u u_type)
    (d_type u' u'_type) (alpha_type u u_type) (alpha_type u' u'_type) raw_prefix_type observed_prefix_type ) as face0_rule.
  lazymatch type of face0_rule with ?P -> _ =>
    let checked := fresh "prefix_checked" in
    assert (checked : P) by exact from0;
    pose proof (face0_rule checked) as face0
  end.
  pose proof (right_prefix_face_typed Sigma Gamma variance side W E X p (d u) (d u') (f u) (f u') (past u) (past u')
    _ _ (ChiRightUnrestriction.prefix_readout variance side W V T E t h u u' ell s0 (inv W T s0 s (unit_l W T s))) registry W_type E_type X_type p_type (d_type u u_type) (d_type u' u'_type) (f_type u u_type)
    (f_type u' u'_type) (past_type u u_type) (past_type u' u'_type) observed_prefix_type final_prefix_type ) as face1_rule.
  lazymatch type of face1_rule with ?P -> _ =>
    let checked := fresh "prefix_checked" in
    assert (checked : P) by exact from1;
    pose proof (face1_rule checked) as face1
  end.
  pose proof (right_prefix_face_typed Sigma Gamma variance side W E X p (f u) (f u') (f u) (f u') (fixed (f u)) (fixed (f u'))
    _ _ (ChiRightTotalEquationExplicit.moved_prefix_same variance side W E (f u) (f u') (ChiRightUnrestriction.restricted_prefix variance side W V T E t h u u' ell)) registry W_type E_type X_type p_type (f_type u u_type) (f_type u' u'_type) (f_type u u_type)
    (f_type u' u'_type) (refl_type (f u) (f_type u u_type)) (refl_type (f u') (f_type u' u'_type))
    final_prefix_type final_prefix_type ) as face2_rule.
  lazymatch type of face2_rule with ?P -> _ =>
    let checked := fresh "prefix_checked" in
    assert (checked : P) by exact from2;
    pose proof (face2_rule checked) as face2
  end.
  pose proof (right_prefix_face_typed Sigma Gamma variance side W E X p (a u) (a u') (f u) (f u') (target u) (target u')
    _ _ (ChiRightUnrestriction.prefix_readout variance side W V T E t h u u' ell s (reflT (mapT W T) s)) registry W_type E_type X_type p_type (a_type u u_type) (a_type u' u'_type) (f_type u u_type)
    (f_type u' u'_type) (target_type u u_type) (target_type u' u'_type) prefix_type final_prefix_type ) as face_direct_rule.
  lazymatch type of face_direct_rule with ?P -> _ =>
    let checked := fresh "prefix_checked" in
    assert (checked : P) by exact from_direct;
    pose proof (face_direct_rule checked) as face_direct
  end.
  unfold Prefix.change0, Prefix.change1, Prefix.change2, Prefix.change_direct,
    Prefix.normalize0, Prefix.normalize1, Prefix.normalize2, Prefix.direct, Prefix.step, Prefix.path_move.
  repeat split.
  - exact face0.
  - exact face1.
  - exact face2.
  - exact face_direct.
Qed.
End Formation.
