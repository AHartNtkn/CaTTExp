(* Read the prefix endpoint of the identity-precomposed cone equation. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CoherenceSound ContractionReflexivityTyping FibrationUnaryWhiskering
  CylinderEvaluationPostcomposition DirectedArrowEquality LiftArrowTransformEquations
  PullbackEndpointProjectionPasting PullbackLiftTotalArrow PullbackSquarePastingLaws
  CanonicalCylinderPostcomposition EqualityTelescopeFormation LaxCommaProjectionTransport Presupposition
  ProductProjectionTyping ResultTypeFormation RunSound SelfPullSupportingCoherences SphereBridgeTyping SubstitutionJudgment TermFormation UnaryArrowTransport UnaryMapEquations UnaryWhiskeringEquations.
From CaTTExp.Derived Require Import ChiRestrictionEquation ChiRightIdentityJoin
  ChiRightIdentityGeometry ChiRightIdentityTransportAction ChiRightPrefixTransportTyping  ChiRightTotalEquationExplicit ChiRightUnrestriction LastMapNaturality.
Import ListNotations.

Module Syntax.
Local Abbreviation v := var.
Local Abbreviation move := PullbackLiftTotalArrow.move_lift_leg.
Local Abbreviation post := PullbackEndpointProjectionPasting.post_path.
Local Abbreviation inv := reverse_map_equality.
Local Abbreviation chain := cylinder_endpoint_chain.

Section Prefix.
Context (variance : sign) (side : side) (W V T E X t h u u' ell p : tm).
Local Abbreviation id := (id_ob W).
Local Definition s := thenm W V T t h.
Local Definition s0 := thenm W W T id s.
Local Definition a c := thenm W T E s c.
Local Definition a0 c := thenm W W E id (a c).
Local Definition d c := thenm W T E s0 c.
Local Definition f c := thenm W V E t (thenm V T E h c).
Local Definition alpha c := ChiRightIdentityJoin.alpha W T E s c.
Local Definition back c := ChiRightIdentityJoin.back W T E s c.
Local Definition unit c := ChiRightIdentityJoin.unit W T E s c.
Local Definition source c := inv W E (a c) (f c) (assoc3 W V T E t h c).
Local Definition joined c := identity_join W T E s c.
Local Definition past c := chain W E (f c) (a c) (d c) (source c) (back c).
Local Definition target c := chain W E (f c) (a c) (a c) (source c) (unit c).
Local Definition fixed x := reflT (mapT W E) x.
Local Definition on x := thenm W E X x p.
Local Definition post_eq x y q := post W E X p x y q.
Local Definition flat c := assoc3 W W E X id (a c) p.
Local Definition src_cert c := incoming_identity_source W E (a c) (a c) (d c) (f c)
  (alpha c) (back c) (source c) (unit c) (joined c) X p.
Local Abbreviation prefix := (pre_lift_cell variance side W T E s u u' ell).
Local Abbreviation raw_prefix := (pre_lift_cell variance side W W E id (a u) (a u') prefix).
Local Abbreviation observed_prefix := (pre_lift_cell variance side W T E s0 u u' ell).
Local Abbreviation final_prefix := (pre_lift_cell variance side W V E t (thenm V T E h u) (thenm V T E h u')
  (pre_lift_cell variance side V T E h u u' ell)).
Local Definition image x y q := post_lift_cell variance side W E X x y q p.
Local Definition original := image (a u) (a u') prefix.
Local Definition first := image (a0 u) (a0 u') raw_prefix.
Local Definition second := image (d u) (d u') observed_prefix.
Local Definition result := image (f u) (f u') final_prefix.
Local Definition pre_obj X x := thenm W W X id x.
Local Definition pre_original :=
  pre_lift_cell variance side W W X id (on (a u)) (on (a u')) original.
Local Definition flat_move := move variance side W X (pre_obj X (on (a u))) (pre_obj X (on (a u')))
  (on (a0 u)) (on (a0 u')) (flat u) (flat u').
Local Definition raw := flat_move pre_original.
Local Definition inter := lift_arrow_whiskering_interchange variance side W W E X id (a u) (a u') prefix p.

Local Definition step x y A B q r := move variance side W X (on x) (on y) (on A) (on B) (post_eq A x q) (post_eq B y r).
Local Definition normalize0 := step (a0 u) (a0 u') (d u) (d u') (alpha u) (alpha u').
Local Definition normalize1 := step (d u) (d u') (f u) (f u') (past u) (past u').
Local Definition normalize2 := step (f u) (f u') (f u) (f u') (fixed (f u)) (fixed (f u')).
Local Definition direct := step (a u) (a u') (f u) (f u') (target u) (target u') original.
Local Definition path_move x y A B q r old new compared :=
  ChiRestrictionEquation.prefix_comparison variance side W E X p x y A B q r old new compared.
Local Definition from_unit := ChiRestrictionEquation.chi_precompose_comparison variance side W W T E id s u u' ell.
Local Definition from_inverted := ChiRightUnrestriction.prefix_readout variance side W V T E t h u u' ell s0
  (inv W T s0 s (unit_l W T s)).
Local Definition from_reflexive := ChiRightUnrestriction.prefix_readout variance side W V T E t h u u' ell s
  (reflT (mapT W T) s).
Local Definition change0 := path_move (a0 u) (a0 u') (d u) (d u') (alpha u) (alpha u') raw_prefix observed_prefix from_unit.
Local Definition change1 := path_move (d u) (d u') (f u) (f u') (past u) (past u') observed_prefix final_prefix from_inverted.
Local Definition change2 := path_move (f u) (f u') (f u) (f u') (fixed (f u)) (fixed (f u')) final_prefix final_prefix
  (ChiRightTotalEquationExplicit.moved_prefix_same variance side W E (f u) (f u') final_prefix).
Local Definition change_direct := path_move (a u) (a u') (f u) (f u') (target u) (target u') prefix final_prefix from_reflexive.
Local Abbreviation cat A B := (directed_arrow_equality_chain variance side W X (on A) (on B)).
Local Definition p0 := advance_prefix_path variance side W X (on (a0 u)) (on (a0 u'))
  (on (d u)) (on (d u')) (post_eq (d u) (a0 u) (alpha u)) (post_eq (d u') (a0 u') (alpha u'))
  raw first second (directed_arrow_equality_reverse variance side W X (on (a0 u)) (on (a0 u')) first raw inter) change0.
Local Definition p1 := advance_prefix_path variance side W X (on (d u)) (on (d u'))
  (on (f u)) (on (f u')) (post_eq (f u) (d u) (past u)) (post_eq (f u') (d u') (past u'))
  (normalize0 raw) second result p0 change1.
Local Definition normalized := normalize2 (normalize1 (normalize0 raw)).
Local Definition p2 := advance_prefix_path variance side W X (on (f u)) (on (f u'))
  (on (f u)) (on (f u')) (post_eq (f u) (f u) (fixed (f u))) (post_eq (f u') (f u') (fixed (f u')))
  (normalize1 (normalize0 raw)) result result p1 change2.
Local Definition actor := identity_transport_arrow variance side W X (on (a u)) (on (a u'))
  (on (a0 u)) (on (a0 u')) (on (d u)) (on (d u')) (on (f u)) (on (f u')) (on (f u)) (on (f u'))
  (flat u) (flat u')
  (post_eq (d u) (a0 u) (alpha u)) (post_eq (d u') (a0 u') (alpha u'))
  (post_eq (f u) (d u) (past u)) (post_eq (f u') (d u') (past u'))
  (post_eq (f u) (f u) (fixed (f u))) (post_eq (f u') (f u') (fixed (f u')))
  (post_eq (f u) (a u) (target u)) (post_eq (f u') (a u') (target u'))
  (src_cert u) (src_cert u') original.
Definition identity_prefix_boundary_type :=
  eqT (eqT (arrv variance side W X (on (f u)) (on (f u'))) normalized result)
    p2 (cat (f u) (f u') normalized direct result actor change_direct).
Lemma identity_prefix_geometry_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma V star) ->
  derivable Sigma (j_tm Gamma T star) -> derivable Sigma (j_tm Gamma E star) ->
  derivable Sigma (j_tm Gamma t (mapT W V)) -> derivable Sigma (j_tm Gamma h (mapT V T)) ->
  derivable Sigma (j_tm Gamma id (mapT W W)) /\
  derivable Sigma (j_tm Gamma s (mapT W T)) /\
  derivable Sigma (j_tm Gamma s0 (mapT W T)) /\
  derivable Sigma (j_tm Gamma (reverse_map_equality W T s0 s (unit_l W T s)) (eqm W T s s0)) /\
  derivable Sigma (j_tm Gamma (reflT (mapT W T) s) (eqm W T s s)) /\
  (forall c, derivable Sigma (j_tm Gamma c (mapT T E)) -> derivable Sigma (j_tm Gamma (thenm V T E h c) (mapT V E))) /\
  (forall c, derivable Sigma (j_tm Gamma c (mapT T E)) -> derivable Sigma (j_tm Gamma (a c) (mapT W E))) /\
  (forall c, derivable Sigma (j_tm Gamma c (mapT T E)) -> derivable Sigma (j_tm Gamma (a0 c) (mapT W E))) /\
  (forall c, derivable Sigma (j_tm Gamma c (mapT T E)) -> derivable Sigma (j_tm Gamma (d c) (mapT W E))) /\
  (forall c, derivable Sigma (j_tm Gamma c (mapT T E)) -> derivable Sigma (j_tm Gamma (f c) (mapT W E))) /\
  (forall c, derivable Sigma (j_tm Gamma c (mapT T E)) -> derivable Sigma (j_tm Gamma (alpha c) (eqm W E (d c) (a0 c)))) /\
  (forall c, derivable Sigma (j_tm Gamma c (mapT T E)) -> derivable Sigma (j_tm Gamma (source c) (eqm W E (f c) (a c)))) /\
  (forall c, derivable Sigma (j_tm Gamma c (mapT T E)) -> derivable Sigma (j_tm Gamma (back c) (eqm W E (a c) (d c)))) /\
  (forall c, derivable Sigma (j_tm Gamma c (mapT T E)) -> derivable Sigma (j_tm Gamma (unit c) (eqm W E (a c) (a c)))) /\
  (forall c, derivable Sigma (j_tm Gamma c (mapT T E)) -> derivable Sigma (j_tm Gamma (past c) (eqm W E (f c) (d c)))) /\
  (forall c, derivable Sigma (j_tm Gamma c (mapT T E)) -> derivable Sigma (j_tm Gamma (target c) (eqm W E (f c) (a c)))) /\
  (forall c, derivable Sigma (j_tm Gamma c (mapT T E)) -> derivable Sigma
    (j_tm Gamma (joined c) (join_type W E (a c) (a c) (d c) (alpha c) (back c) (unit c)))).
Proof.
  intros registry W_type V_type T_type E_type t_type h_type.
  pose proof (object_identity_typed Sigma Gamma W W_type) as id_type.
  pose proof (thenm_typed Sigma Gamma W V T t h W_type V_type T_type t_type h_type) as s_type.
  pose proof (thenm_typed Sigma Gamma W W T id s W_type W_type T_type id_type s_type) as s0_type.
  pose proof (fun c H => thenm_typed Sigma Gamma W T E s c W_type T_type E_type s_type H) as a_type.
  pose proof (fun c H => thenm_typed Sigma Gamma W W E id (a c) W_type W_type E_type id_type (a_type c H)) as a0_type.
  pose proof (fun c H => thenm_typed Sigma Gamma W T E s0 c W_type T_type E_type s0_type H) as d_type.
  pose proof (fun c H => thenm_typed Sigma Gamma V T E h c V_type T_type E_type h_type H) as pulled_type.
  pose proof (fun c H => thenm_typed Sigma Gamma W V E t (thenm V T E h c) W_type V_type E_type t_type
    (pulled_type c H)) as f_type.
  pose proof (fun c H => assoc3_typed Sigma Gamma W W T E id s c W_type W_type T_type E_type id_type s_type H) as alpha_type.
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
  pose proof (fun c H => identity_join_typed Sigma Gamma W T E s c W_type T_type E_type s_type H) as joined_type.
  repeat split; assumption.
Qed.

End Prefix.

Local Definition parameters variance side :=
  [star;star;star;star;star; mapT (v 0) (v 1);mapT (v 1) (v 2);
   mapT (v 2) (v 3);mapT (v 2) (v 3);arrv variance side (v 2) (v 3) (v 7) (v 8);
   mapT (v 3) (v 4)].
Local Definition template variance side := lower_ty 11
  (identity_prefix_boundary_type variance side (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) (v 9) (v 10)).
Definition identity_prefix_boundary variance side W V T E X t h u u' ell p :=
  coh (tel_ctx (parameters variance side)) (template variance side) [p;ell;u';u;h;t;X;E;T;V;W].

Local Lemma template_coherent variance side : side_holds
  (s_coherent (tel_ctx (parameters variance side)) (template variance side)).
Proof. apply (coherent_b_sound 110). destruct variance, side; vm_compute; reflexivity. Qed.

End Syntax.
Include Syntax.

Module PrefixFaces.
Local Abbreviation v := var.
Local Abbreviation move := PullbackLiftTotalArrow.move_lift_leg.
Local Abbreviation post := PullbackEndpointProjectionPasting.post_path.
Local Abbreviation inv := reverse_map_equality.
Local Abbreviation chain := cylinder_endpoint_chain.

Module Prefix := Syntax.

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
  destruct (Prefix.identity_prefix_geometry_typed W V T E t h Sigma Gamma
    registry W_type V_type T_type E_type t_type h_type)
    as (id_type & s_type & s0_type & back_coord & fixed_coord & pulled_type &
      a_type & a0_type & d_type & f_type & alpha_type & source_type & back_type & unit_type &
      past_type & target_type & joined_type).
  pose proof (fun x H => thenm_typed Sigma Gamma W E X x p W_type E_type X_type H p_type) as on_type.
  pose proof (fun x H => unary_map_refl_typed Sigma Gamma W E x W_type E_type H) as refl_type.
  pose proof (fun x y e H K J => sphere_post_equation_typed Sigma Gamma W E X x y e p registry
    W_type E_type X_type H K J p_type) as post_type.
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
End PrefixFaces.
