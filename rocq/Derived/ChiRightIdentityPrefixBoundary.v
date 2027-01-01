(* Read the prefix endpoint of the identity-precomposed cone equation. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import TypedRenaming CoherenceSound ContractionReflexivityTyping FibrationUnaryWhiskering
  CylinderEvaluationPostcomposition DirectedArrowEquality LiftArrowTransformEquations
  PullbackEndpointProjectionPasting PullbackLiftTotalArrow PullbackSquarePastingLaws
  CanonicalCylinderPostcomposition EqualityTelescopeFormation LaxCommaProjectionTransport Presupposition
  ProductProjectionTyping ResultTypeFormation RunSound SelfPullSupportingCoherences SphereBridgeTyping
  SubstitutionJudgment TermFormation UnaryArrowTransport UnaryMapEquations UnaryWhiskeringEquations.
From CaTTExp.Derived Require Import ChiRestrictionEquation ChiRightIdentityJoin ChiRightIdentityGeometry
  ChiRightIdentityPrefixBoundarySyntax ChiRightIdentityTransportAction ChiRightIdentityPrefixFaces
  ChiRightPrefixTransportTyping ChiRightTotalEquationExplicit ChiRightUnrestriction LastMapNaturality.
Import ListNotations.
(* Prefer the local comparison definitions when checking the instantiated template. *)
Local Strategy 1000 [thenm postc glue].

Local Abbreviation v := var.
Local Abbreviation move := PullbackLiftTotalArrow.move_lift_leg.
Local Abbreviation post := PullbackEndpointProjectionPasting.post_path.
Local Abbreviation inv := reverse_map_equality.
Local Abbreviation chain := cylinder_endpoint_chain.

Module Prefix := ChiRightIdentityPrefixBoundarySyntax.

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
Local Abbreviation second := (Prefix.second variance side W V T E X t h u u' ell p).
Local Abbreviation original := (Prefix.original variance side W V T E X t h u u' ell p).
Local Abbreviation direct := (Prefix.direct variance side W V T E X t h u u' ell p).
Local Abbreviation result := (Prefix.result variance side W V T E X t h u u' ell p).
Local Abbreviation normalized := (Prefix.normalized variance side W V T E X t h u u' ell p).
Local Abbreviation arr x y := (arrv variance side W X (on x) (on y)).
Local Abbreviation ends x y :=
  (LaxCommaProjectionTransport.directed_equality_endpoints Sigma Gamma variance side W X (on x) (on y)).

Theorem prefix_boundary_formed :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma V star) -> derivable Sigma (j_tm Gamma T star) ->
  derivable Sigma (j_tm Gamma E star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma t (mapT W V)) -> derivable Sigma (j_tm Gamma h (mapT V T)) ->
  derivable Sigma (j_tm Gamma u (mapT T E)) -> derivable Sigma (j_tm Gamma u' (mapT T E)) ->
  derivable Sigma (j_tm Gamma ell (arrv variance side T E u u')) -> derivable Sigma (j_tm Gamma p (mapT E X)) ->
  derivable Sigma (j_ty Gamma (identity_prefix_boundary_type variance side W V T E X t h u u' ell p)).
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
  pose proof (fun c H => identity_join_typed Sigma Gamma W T E s c W_type T_type E_type s_type H) as joined_type.
  pose proof (fun c H => incoming_identity_source_typed Sigma Gamma W E X (a c) (a c) (d c) (f c) p
    (alpha c) (back c) (source c) (unit c) (joined c) W_type E_type X_type (a_type c H) (a_type c H)
    (d_type c H) (f_type c H) p_type (alpha_type c H) (back_type c H) (source_type c H) (unit_type c H)
    (joined_type c H)) as cert.
  pose proof (pre_lift_cell_typed Sigma Gamma variance side W T E s u u' ell registry
    W_type T_type E_type s_type u_type u'_type ell_type) as prefix_type.
  destruct (identity_prefix_faces_typed Sigma Gamma variance side W V T E X t h u u' ell p
    registry W_type V_type T_type E_type X_type t_type h_type u_type u'_type ell_type p_type)
    as (face0 & face1 & face2_fixed & face_direct_fixed).
  pose proof (lift_arrow_whiskering_interchange_typed Sigma Gamma variance side W W E X I (a u) (a u') _ p
    W_type W_type E_type X_type id_type (a_type u u_type) (a_type u' u'_type) prefix_type p_type) as interchange.
  assert (inter_type : derivable Sigma (j_tm Gamma (Prefix.inter variance side W V T E X t h u u' ell p)
    (eqT (arr (a0 u) (a0 u')) first raw))).
  { unfold lift_arrow_whiskering_interchange_type in interchange.
    destruct variance, side; lazymatch goal with |- ?G => exact (interchange <: G) end. }
  destruct (ends (a0 u) (a0 u') _ _ _ registry inter_type) as (first_type & raw_type).
  pose proof (directed_arrow_refl_typed Sigma Gamma variance side W X (on (a0 u)) (on (a0 u')) first registry first_type) as first_refl.
  pose proof (LaxCommaProjectionTransport.chain_typed Sigma Gamma variance side W X (on (a0 u)) (on (a0 u'))
    first raw first _ _ W_type X_type (on_type _ (a0_type u u_type)) (on_type _ (a0_type u' u'_type))
    first_type raw_type first_type inter_type first_refl) as before.
  pose proof (fun a b A B l r x y z e q H K G J L R E_type Q_type =>
    advance_prefix_path_typed Sigma Gamma variance side W X (on a) (on b) (on A) (on B) (post_eq A a l) (post_eq B b r)
      x y z e q registry W_type X_type (on_type a H) (on_type b K) (on_type A G) (on_type B J)
      (post_type A a l G H L) (post_type B b r J K R) E_type Q_type) as advance.
  pose proof (advance (a0 u) (a0 u') (d u) (d u') (alpha u) (alpha u') _ _ _ _ _
    (a0_type u u_type) (a0_type u' u'_type) (d_type u u_type) (d_type u' u'_type)
    (alpha_type u u_type) (alpha_type u' u'_type) before face0) as p0_raw.
  assert (p0_type : derivable Sigma (j_tm Gamma (Prefix.p0 variance side W V T E X t h u u' ell p)
    (eqT (arr (d u) (d u')) (Prefix.normalize0 variance side W V T E X t h u u' p raw)
      second))).
  { unfold Prefix.p0. exact p0_raw. }
  pose proof (advance (d u) (d u') (f u) (f u') (past u) (past u') _ _ _ _ _
    (d_type u u_type) (d_type u' u'_type) (f_type u u_type) (f_type u' u'_type)
    (past_type u u_type) (past_type u' u'_type) p0_type face1) as p1_raw.
  assert (p1_type : derivable Sigma (j_tm Gamma (Prefix.p1 variance side W V T E X t h u u' ell p)
    (eqT (arr (f u) (f u')) (Prefix.normalize1 variance side W V T E X t h u u' p
      (Prefix.normalize0 variance side W V T E X t h u u' p raw)) result))).
  { unfold Prefix.p1. exact p1_raw. }
  assert (p2_type : derivable Sigma (j_tm Gamma (Prefix.p2 variance side W V T E X t h u u' ell p)
    (eqT (arr (f u) (f u')) normalized result))).
  {
    abstract (unfold Prefix.p2, normalized, Prefix.normalize2, Prefix.step;
    exact (advance (f u) (f u') (f u) (f u') (fixed (f u)) (fixed (f u')) _ _ _ _ _
      (f_type u u_type) (f_type u' u'_type) (f_type u u_type) (f_type u' u'_type)
      (refl_type (f u) (f_type u u_type)) (refl_type (f u') (f_type u' u'_type)) p1_type face2_fixed)).
  }
  pose proof (post_lift_cell_typed Sigma Gamma variance side W E X (a u) (a u') _ p registry
    W_type E_type X_type (a_type u u_type) (a_type u' u'_type) prefix_type p_type) as orig_type.
  pose proof (identity_transport_arrow_typed Sigma Gamma variance side W X (on (a u)) (on (a u'))
    (on (a0 u)) (on (a0 u')) (on (d u)) (on (d u')) (on (f u)) (on (f u')) (on (f u)) (on (f u'))
    (flat u) (flat u') (post_eq (d u) (a0 u) (alpha u)) (post_eq (d u') (a0 u') (alpha u'))
    (post_eq (f u) (d u) (past u)) (post_eq (f u') (d u') (past u'))
    (post_eq (f u) (f u) (fixed (f u))) (post_eq (f u') (f u') (fixed (f u')))
    (post_eq (f u) (a u) (target u)) (post_eq (f u') (a u') (target u')) (src_cert u) (src_cert u') original
    W_type X_type (on_type _ (a_type u u_type)) (on_type _ (a_type u' u'_type))
    (on_type _ (a0_type u u_type)) (on_type _ (a0_type u' u'_type))
    (on_type _ (d_type u u_type)) (on_type _ (d_type u' u'_type))
    (on_type _ (f_type u u_type)) (on_type _ (f_type u' u'_type))
    (on_type _ (f_type u u_type)) (on_type _ (f_type u' u'_type))
    (assoc3_typed Sigma Gamma W W E X I (a u) p W_type W_type E_type X_type id_type (a_type u u_type) p_type)
    (assoc3_typed Sigma Gamma W W E X I (a u') p W_type W_type E_type X_type id_type (a_type u' u'_type) p_type)
    (post_type _ _ _ (d_type u u_type) (a0_type u u_type) (alpha_type u u_type))
    (post_type _ _ _ (d_type u' u'_type) (a0_type u' u'_type) (alpha_type u' u'_type))
    (post_type _ _ _ (f_type u u_type) (d_type u u_type) (past_type u u_type))
    (post_type _ _ _ (f_type u' u'_type) (d_type u' u'_type) (past_type u' u'_type))
    (post_type _ _ _ (f_type u u_type) (f_type u u_type) (refl_type _ (f_type u u_type)))
    (post_type _ _ _ (f_type u' u'_type) (f_type u' u'_type) (refl_type _ (f_type u' u'_type)))
    (post_type _ _ _ (f_type u u_type) (a_type u u_type) (target_type u u_type))
    (post_type _ _ _ (f_type u' u'_type) (a_type u' u'_type) (target_type u' u'_type))
    orig_type) as actor_check.
  assert (actor_type : derivable Sigma (j_tm Gamma (Prefix.actor variance side W V T E X t h u u' ell p)
    (eqT (arr (f u) (f u')) normalized direct))).
  {
    pose proof (cert u u_type) as source_cert.
    pose proof (cert u' u'_type) as target_cert.
    unfold Prefix.actor.
    eapply actor_check.
    all: unfold incoming_identity_source_type, ChiRightIdentityGeometry.longer_l,
      ChiRightIdentityGeometry.l2, ChiRightIdentityGeometry.l3, ChiRightIdentityGeometry.l4,
      ChiRightIdentityGeometry.l5, ChiRightIdentityGeometry.L, ChiRightIdentityGeometry.on,
      ChiRightIdentityGeometry.post_eq, ChiRightIdentityGeometry.flat, ChiRightIdentityGeometry.a0,
      ChiRightIdentityGeometry.pre_obj, ChiRightIdentityGeometry.src, ChiRightIdentityGeometry.dst,
      ChiRightIdentityGeometry.fixed in source_cert, target_cert.
    - unfold ChiRightIdentityTransportAction.source_route. lazymatch goal with |- ?G => exact (source_cert <: G) end.
    - unfold ChiRightIdentityTransportAction.target_route. lazymatch goal with |- ?G => exact (target_cert <: G) end.

  }
  destruct (ends (f u) (f u') normalized direct _ registry actor_type) as (normalized_type & direct_type).
  destruct (ends (f u) (f u') direct result _ registry face_direct_fixed) as (_ & result_type).
  pose proof (directed_arrow_equality_chain_typed Sigma Gamma variance side W X (on (f u)) (on (f u'))
    normalized direct result _ _ registry W_type X_type (on_type _ (f_type u u_type)) (on_type _ (f_type u' u'_type))
    normalized_type direct_type result_type actor_type face_direct_fixed) as direct_path_type.
  unfold identity_prefix_boundary_type.
  apply equality_type_formation_at_last_gap.
  - exact (Logic.proj2 (term_presupposition _ _ _ _ registry direct_path_type)).
  - exact p2_type.
  - exact direct_path_type.
Qed.
End Formation.

Local Lemma prefix_boundary_template_formed variance side :
  derivable [] (j_ty (tel_ctx (Prefix.parameters variance side)) (Prefix.template variance side)).
Proof.
  set (D := tel_ctx (Prefix.parameters variance side)).
  assert (empty : derivable [] (j_ctx [])) by (eapply derive; [apply r_empty|constructor]).
  assert (formed : derivable [] (j_ctx D)).
  { apply (run_sound [] 100 [] _ empty). destruct variance, side; vm_compute; reflexivity. }
  assert (shape : Prefix.template variance side =
    identity_prefix_boundary_type variance side (v 10) (v 9) (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0)).
  { destruct variance, side; lazymatch goal with |- ?lhs = ?rhs => exact (eq_refl lhs <: lhs = rhs) end. }
  rewrite shape.
  apply prefix_boundary_formed.
  1: constructor.
  all: lazymatch goal with |- derivable [] (j_tm ?G (var ?i) _) =>
    pose proof (variable_derivable [] G i _ formed eq_refl) as located;
    first [exact located | destruct variance, side; exact located]
  end.
Qed.
Local Lemma prefix_boundary_instantiation variance side W V T E X t h u u' ell p :
  (Prefix.template variance side)[^[p;ell;u';u;h;t;X;E;T;V;W]] =
    identity_prefix_boundary_type variance side W V T E X t h u u' ell p.
Proof.
  destruct variance, side; lazymatch goal with |- ?lhs = ?rhs => exact (eq_refl lhs <: lhs = rhs) end.
Qed.

Theorem identity_prefix_boundary_typed Sigma Gamma variance side W V T E X t h u u' ell p :
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma V star) -> derivable Sigma (j_tm Gamma T star) ->
  derivable Sigma (j_tm Gamma E star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma t (mapT W V)) -> derivable Sigma (j_tm Gamma h (mapT V T)) ->
  derivable Sigma (j_tm Gamma u (mapT T E)) -> derivable Sigma (j_tm Gamma u' (mapT T E)) ->
  derivable Sigma (j_tm Gamma ell (arrv variance side T E u u')) -> derivable Sigma (j_tm Gamma p (mapT E X)) ->
  derivable Sigma (j_tm Gamma (identity_prefix_boundary variance side W V T E X t h u u' ell p)
    (identity_prefix_boundary_type variance side W V T E X t h u u' ell p)).
Proof.
  intros W_type V_type T_type E_type X_type t_type h_type u_type u'_type ell_type p_type.
  set (args := [p;ell;u';u;h;t;X;E;T;V;W]).
  rewrite <- (prefix_boundary_instantiation variance side W V T E X t h u u' ell p).
  unfold identity_prefix_boundary. fold args.
  pose proof (derivable_registry_extension [] Sigma _ (prefix_boundary_template_formed variance side)) as formed.
  apply reflexivity_apply_coherence.
  - exact formed.
  - apply Prefix.template_coherent.
  - apply substitution_iff. split; [exact (type_context _ _ _ formed)|].
    unfold args, Prefix.parameters.
    destruct variance, side; repeat (apply arguments_ext_iff; split; [|assumption]);
      apply arguments_empty_iff; exact (term_context _ _ _ _ W_type).
Qed.
