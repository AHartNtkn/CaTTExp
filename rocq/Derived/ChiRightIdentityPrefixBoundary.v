From CaTTExp.Facts Require Import GenericTemplateInstantiation ConeSubstitution NamedTermSubstitution
  PasteSubstitution SelfPullSubstitution SelfPullDataSubstitution PullbackConeBaseNaturality.
From CaTTExp.Derived Require Import ChiRestrictionTermSubstitution ChiRightUnrestrictionCongruence.
(* Read the prefix endpoint of the identity-precomposed cone equation. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import TypedRenaming CoherenceSound ContractionReflexivityTyping FibrationUnaryWhiskering
  CylinderEvaluationPostcomposition DirectedArrowEquality LiftArrowTransformEquations
  PullbackEndpointProjectionPasting PullbackLiftTotalArrow PullbackSquarePastingLaws
  CanonicalCylinderPostcomposition EqualityTelescopeFormation LaxCommaProjectionTransport Presupposition
  ProductProjectionTyping ResultTypeFormation RunSound SelfPullSupportingCoherences SphereBridgeTyping
  SubstitutionJudgment TermFormation UnaryArrowTransport UnaryMapEquations UnaryWhiskeringEquations.
From CaTTExp.Derived Require Import ChiRestrictionEquation ChiRightIdentityJoin ChiRightIdentityGeometry
  ChiRightIdentityPrefixBoundarySyntax ChiRightIdentityTransportAction
  ChiRightPrefixTransportTyping ChiRightTotalEquationExplicit ChiRightUnrestriction LastMapNaturality.
Import ListNotations.
Import ChiRightIdentityPrefixBoundarySyntax.PrefixFaces.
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

Local Lemma prefix_source_route_shape c :
  incoming_identity_source_type W E (a c) (a c) (d c) (f c)
    (alpha c) (back c) (source c) (unit c) X p =
  eqq W X (on (f c)) (on (a c))
    (ChiRightIdentityTransportAction.source_route W X
      (on (a c)) (on (a0 c)) (on (d c)) (on (f c)) (on (f c))
      (flat c) (post_eq (d c) (a0 c) (alpha c))
      (post_eq (f c) (d c) (past c)) (post_eq (f c) (f c) (fixed (f c))))
    (post_eq (f c) (a c) (target c)).
Proof.
  unfold incoming_identity_source_type, ChiRightIdentityGeometry.longer_l,
    ChiRightIdentityGeometry.l2, ChiRightIdentityGeometry.l3, ChiRightIdentityGeometry.l4,
    ChiRightIdentityGeometry.l5, ChiRightIdentityGeometry.L, ChiRightIdentityGeometry.on,
    ChiRightIdentityGeometry.post_eq, ChiRightIdentityGeometry.flat, ChiRightIdentityGeometry.a0,
    ChiRightIdentityGeometry.pre_obj, ChiRightIdentityGeometry.src, ChiRightIdentityGeometry.dst,
    ChiRightIdentityGeometry.fixed, ChiRightIdentityTransportAction.source_route,
    Prefix.on, Prefix.post_eq, Prefix.flat, Prefix.a0, Prefix.past, Prefix.target, Prefix.fixed.
  reflexivity.
Qed.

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
  destruct (Prefix.identity_prefix_geometry_typed W V T E t h Sigma Gamma
    registry W_type V_type T_type E_type t_type h_type)
    as (id_type & s_type & s0_type & back_coord & fixed_coord & pulled_type &
      a_type & a0_type & d_type & f_type & alpha_type & source_type & back_type & unit_type &
      past_type & target_type & joined_type).
  pose proof (fun x H => thenm_typed Sigma Gamma W E X x p W_type E_type X_type H p_type) as on_type.
  pose proof (fun x H => unary_map_refl_typed Sigma Gamma W E x W_type E_type H) as refl_type.
  pose proof (fun x y e H K J => sphere_post_equation_typed Sigma Gamma W E X x y e p registry
    W_type E_type X_type H K J p_type) as post_type.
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
  { rewrite lift_arrow_whiskering_interchange_shape in interchange.
    unfold Prefix.inter, Prefix.first, Prefix.image, Prefix.raw, Prefix.flat_move,
      Prefix.pre_original, Prefix.pre_obj, Prefix.original, Prefix.flat, Prefix.on, Prefix.a0.
    exact interchange. }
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
    - now rewrite <- prefix_source_route_shape.
    - change ChiRightIdentityTransportAction.target_route with ChiRightIdentityTransportAction.source_route.
      now rewrite <- prefix_source_route_shape.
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

Local Lemma boundary_post_substitution rho W E X p a b h :
  sub rho (post W E X p a b h) =
  post (sub rho W) (sub rho E) (sub rho X) (sub rho p) (sub rho a) (sub rho b) (sub rho h).
Proof. apply PullbackConeBaseNaturality.unary_post_path_substitution. Qed.

Local Lemma boundary_chain_substitution rho W X a b c h k :
  sub rho (chain W X a b c h k) =
  chain (sub rho W) (sub rho X) (sub rho a) (sub rho b) (sub rho c) (sub rho h) (sub rho k).
Proof. unfold cylinder_endpoint_chain. rewrite subst_glue, subst_mH. reflexivity. Qed.

Local Lemma boundary_interchange_substitution rho variance side W U E X h a b z p :
  sub rho (lift_arrow_whiskering_interchange variance side W U E X h a b z p) =
  lift_arrow_whiskering_interchange variance side (sub rho W) (sub rho U) (sub rho E) (sub rho X)
    (sub rho h) (sub rho a) (sub rho b) (sub rho z) (sub rho p).
Proof. destruct variance; reflexivity. Qed.

Local Lemma boundary_coh_substitution rho D A args :
  sub rho (coh D A args) = coh D A (sub_args rho args).
Proof. reflexivity. Qed.

Local Lemma boundary_advance_substitution rho variance side W X a b A B l r x y z e changed :
  sub rho (advance_prefix_path variance side W X a b A B l r x y z e changed) =
  advance_prefix_path variance side (sub rho W) (sub rho X) (sub rho a) (sub rho b)
    (sub rho A) (sub rho B) (sub rho l) (sub rho r) (sub rho x) (sub rho y) (sub rho z)
    (sub rho e) (sub rho changed).
Proof.
  unfold advance_prefix_path. cbv zeta.
  now rewrite arrow_chain_substitution, !move_arrow_substitution, equation_transport_substitution.
Qed.

(* Follow the syntax of each boundary expression with substitution and
   congruence lemmas. This keeps the expanded pasting out of kernel conversion. *)
Local Ltac boundary_substitute step :=
  lazymatch goal with
  | |- ?lhs = ?rhs =>
    tryif constr_eq lhs rhs then reflexivity else
    lazymatch lhs with
      | sub _ (thenm _ _ _ _ _) => etransitivity; [apply subst_thenm|boundary_substitute step]
      | sub _ (id_ob _) => etransitivity; [apply subst_identity|boundary_substitute step]
      | sub _ (assoc3 _ _ _ _ _ _ _) => etransitivity; [apply SelfPullDataSubstitution.subst_assoc3|boundary_substitute step]
      | sub _ (unit_l _ _ _) => etransitivity; [apply subst_unit_l|boundary_substitute step]
      | sub _ (reflT _ _) => etransitivity; [apply subst_reflT|boundary_substitute step]
      | sub _ (post _ _ _ _ _ _ _) => etransitivity; [apply boundary_post_substitution|boundary_substitute step]
      | sub _ (chain _ _ _ _ _ _ _) => etransitivity; [apply boundary_chain_substitution|boundary_substitute step]
      | sub _ (inv _ _ _ _ _) => etransitivity; [apply reverse_map_equality_substitution|boundary_substitute step]
      | sub _ (move _ _ _ _ _ _ _ _ _ _ _) => etransitivity; [apply move_arrow_substitution|boundary_substitute step]
      | sub _ (post_lift_cell _ _ _ _ _ _ _ _ _) =>
        etransitivity; [apply UnaryWhiskeringEquations.post_lift_cell_substitution|boundary_substitute step]
      | sub _ (pre_lift_cell _ _ _ _ _ _ _ _ _) =>
        etransitivity; [apply UnaryWhiskeringEquations.pre_lift_cell_substitution|boundary_substitute step]
      | sub _ (lift_arrow_whiskering_interchange _ _ _ _ _ _ _ _ _ _ _) =>
        etransitivity; [apply boundary_interchange_substitution|boundary_substitute step]
      | sub _ (lift_transport_arrow_equation _ _ _ _ _ _ _ _ _ _ _ _ _) =>
        etransitivity; [apply equation_transport_substitution|boundary_substitute step]
      | sub _ (directed_arrow_equality_reverse _ _ _ _ _ _ _ _ _) =>
        etransitivity; [apply arrow_reverse_substitution|boundary_substitute step]
      | sub _ (directed_arrow_equality_chain _ _ _ _ _ _ _ _ _ _ _) =>
        etransitivity; [apply arrow_chain_substitution|boundary_substitute step]
      | sub_ty _ (eqT _ _ _) => etransitivity; [apply subst_eqT|boundary_substitute step]
      | sub_ty _ (arrv _ _ _ _ _ _) =>
        etransitivity; [apply FibrationUnaryWhiskering.whisker_type_substitution|boundary_substitute step]
      | sub_ty _ (mapT _ _) => etransitivity; [apply SelfPullSubstitution.subst_mapT|boundary_substitute step]
      | sub _ (gencoh _ _ _) => etransitivity; [apply subst_gencoh|cbn [sub_args map]; boundary_substitute step]
      | sub _ (coh _ _ _) => etransitivity; [apply boundary_coh_substitution|cbn [sub_args map]; boundary_substitute step]
      | _ =>
        tryif let rule := step lhs in idtac then
          let rule := step lhs in etransitivity; [apply rule|boundary_substitute step]
        else lazymatch lhs with
        | sub _ _ => fail 1 "Missing term substitution for" lhs
        | sub_ty _ _ => fail 1 "Missing type substitution for" lhs
        | ?fn ?arg =>
          lazymatch rhs with
          | ?gn ?arg' =>
            let F := type of fn in
            let A := type of arg in
            let B := type of lhs in
            refine (@f_equal2 F A B (fun f x => f x) fn gn arg arg' _ _);
            boundary_substitute step
          end
        end
      end
  end.

Local Lemma prefix_src_cert_substitution rho W V T E X t h p c :
  sub rho (Prefix.src_cert W V T E X t h p c) =
    Prefix.src_cert (sub rho W) (sub rho V) (sub rho T) (sub rho E) (sub rho X) (sub rho t) (sub rho h) (sub rho p)
    (sub rho c).
Proof.
  cbv beta iota zeta delta [Prefix.src_cert Prefix.alpha Prefix.back Prefix.unit Prefix.source Prefix.joined Prefix.a
    Prefix.d Prefix.f Prefix.s0 Prefix.s ChiRightIdentityJoin.alpha ChiRightIdentityJoin.back
    ChiRightIdentityJoin.unit ChiRightIdentityJoin.s0 incoming_identity_source identity_join].
  rewrite !boundary_coh_substitution. cbn [sub_args map].
  boundary_substitute ltac:(fun term => lazymatch term with | O => constr:(eq_refl) end).
Qed.

Local Lemma prefix_raw_substitution rho variance side W V T E X t h u u' ell p :
  sub rho (Prefix.raw variance side W V T E X t h u u' ell p) =
    Prefix.raw variance side (sub rho W) (sub rho V) (sub rho T) (sub rho E) (sub rho X) (sub rho t) (sub rho h)
    (sub rho u) (sub rho u') (sub rho ell) (sub rho p).
Proof.
  cbv beta iota zeta delta [Prefix.raw Prefix.flat_move Prefix.pre_obj Prefix.pre_original Prefix.original
    Prefix.image Prefix.flat Prefix.on Prefix.a0 Prefix.a Prefix.s].
  boundary_substitute ltac:(fun term => lazymatch term with | O => constr:(eq_refl) end).
Qed.

Local Lemma prefix_actor_substitution rho variance side W V T E X t h u u' ell p :
  sub rho (Prefix.actor variance side W V T E X t h u u' ell p) =
    Prefix.actor variance side (sub rho W) (sub rho V) (sub rho T) (sub rho E) (sub rho X) (sub rho t) (sub rho h)
    (sub rho u) (sub rho u') (sub rho ell) (sub rho p).
Proof.
  cbv beta iota zeta delta [Prefix.actor Prefix.original Prefix.image Prefix.post_eq Prefix.on Prefix.flat
    Prefix.alpha Prefix.past Prefix.target Prefix.fixed Prefix.a0 Prefix.a Prefix.d Prefix.f Prefix.s0 Prefix.s
    Prefix.source Prefix.back Prefix.unit ChiRightIdentityJoin.alpha ChiRightIdentityJoin.back
    ChiRightIdentityJoin.unit ChiRightIdentityJoin.s0].
  cbv beta iota zeta delta [identity_transport_arrow].
  rewrite !boundary_coh_substitution. cbn [sub_args map].
  boundary_substitute ltac:(fun term =>
    lazymatch term with
    | sub _ (Prefix.src_cert _ _ _ _ _ _ _ _ _) => constr:(prefix_src_cert_substitution)
    end).
Qed.

Local Lemma prefix_change0_substitution rho variance side W V T E X t h u u' ell p :
  sub rho (Prefix.change0 variance side W V T E X t h u u' ell p) =
    Prefix.change0 variance side (sub rho W) (sub rho V) (sub rho T) (sub rho E) (sub rho X) (sub rho t) (sub rho
    h) (sub rho u) (sub rho u') (sub rho ell) (sub rho p).
Proof.
  cbv beta iota zeta delta [Prefix.change0 Prefix.path_move Prefix.from_unit Prefix.from_inverted
    Prefix.from_reflexive Prefix.alpha Prefix.past Prefix.target Prefix.fixed Prefix.a0 Prefix.a Prefix.d Prefix.f
    Prefix.s0 Prefix.s Prefix.source Prefix.back Prefix.unit ChiRightIdentityJoin.alpha ChiRightIdentityJoin.back
    ChiRightIdentityJoin.unit ChiRightIdentityJoin.s0].
  cbv beta iota zeta delta [ChiRestrictionEquation.chi_precompose_comparison].
  boundary_substitute ltac:(fun term =>
    lazymatch term with
        | sub _ (ChiRestrictionEquation.prefix_comparison _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) =>
    constr:(ChiRestrictionTermSubstitution.prefix_transport_substitution)
    end).
Qed.

Local Lemma prefix_change1_substitution rho variance side W V T E X t h u u' ell p :
  sub rho (Prefix.change1 variance side W V T E X t h u u' ell p) =
    Prefix.change1 variance side (sub rho W) (sub rho V) (sub rho T) (sub rho E) (sub rho X) (sub rho t) (sub rho
    h) (sub rho u) (sub rho u') (sub rho ell) (sub rho p).
Proof.
  cbv beta iota zeta delta [Prefix.change1 Prefix.path_move Prefix.from_unit Prefix.from_inverted
    Prefix.from_reflexive Prefix.alpha Prefix.past Prefix.target Prefix.fixed Prefix.a0 Prefix.a Prefix.d Prefix.f
    Prefix.s0 Prefix.s Prefix.source Prefix.back Prefix.unit ChiRightIdentityJoin.alpha ChiRightIdentityJoin.back
    ChiRightIdentityJoin.unit ChiRightIdentityJoin.s0].
  cbv beta iota zeta delta [ChiRestrictionEquation.chi_precompose_comparison].
  boundary_substitute ltac:(fun term =>
    lazymatch term with
        | sub _ (ChiRestrictionEquation.prefix_comparison _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) =>
    constr:(ChiRestrictionTermSubstitution.prefix_transport_substitution)
        | sub _ (ChiRightUnrestriction.prefix_readout _ _ _ _ _ _ _ _ _ _ _ _ _) =>
    constr:(ChiRightUnrestrictionCongruence.prefix_readout_substitution)
    end).
Qed.

Local Lemma prefix_change2_substitution rho variance side W V T E X t h u u' ell p :
  sub rho (Prefix.change2 variance side W V T E X t h u u' ell p) =
    Prefix.change2 variance side (sub rho W) (sub rho V) (sub rho T) (sub rho E) (sub rho X) (sub rho t) (sub rho
    h) (sub rho u) (sub rho u') (sub rho ell) (sub rho p).
Proof.
  cbv beta iota zeta delta [Prefix.change2 Prefix.path_move Prefix.from_unit Prefix.from_inverted
    Prefix.from_reflexive Prefix.alpha Prefix.past Prefix.target Prefix.fixed Prefix.a0 Prefix.a Prefix.d Prefix.f
    Prefix.s0 Prefix.s Prefix.source Prefix.back Prefix.unit ChiRightIdentityJoin.alpha ChiRightIdentityJoin.back
    ChiRightIdentityJoin.unit ChiRightIdentityJoin.s0].
  cbv beta iota zeta delta [ChiRestrictionEquation.chi_precompose_comparison].
  boundary_substitute ltac:(fun term =>
    lazymatch term with
        | sub _ (ChiRestrictionEquation.prefix_comparison _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) =>
    constr:(ChiRestrictionTermSubstitution.prefix_transport_substitution)
        | sub _ (ChiRightTotalEquationExplicit.moved_prefix_same _ _ _ _ _ _ _) =>
    constr:(ChiRightTotalEquationExplicit.moved_prefix_same_substitution)
    end).
Qed.

Local Lemma prefix_change_direct_substitution rho variance side W V T E X t h u u' ell p :
  sub rho (Prefix.change_direct variance side W V T E X t h u u' ell p) =
    Prefix.change_direct variance side (sub rho W) (sub rho V) (sub rho T) (sub rho E) (sub rho X) (sub rho t) (sub
    rho h) (sub rho u) (sub rho u') (sub rho ell) (sub rho p).
Proof.
  cbv beta iota zeta delta [Prefix.change_direct Prefix.path_move Prefix.from_unit Prefix.from_inverted
    Prefix.from_reflexive Prefix.alpha Prefix.past Prefix.target Prefix.fixed Prefix.a0 Prefix.a Prefix.d Prefix.f
    Prefix.s0 Prefix.s Prefix.source Prefix.back Prefix.unit ChiRightIdentityJoin.alpha ChiRightIdentityJoin.back
    ChiRightIdentityJoin.unit ChiRightIdentityJoin.s0].
  cbv beta iota zeta delta [ChiRestrictionEquation.chi_precompose_comparison].
  boundary_substitute ltac:(fun term =>
    lazymatch term with
        | sub _ (ChiRestrictionEquation.prefix_comparison _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) =>
    constr:(ChiRestrictionTermSubstitution.prefix_transport_substitution)
        | sub _ (ChiRightUnrestriction.prefix_readout _ _ _ _ _ _ _ _ _ _ _ _ _) =>
    constr:(ChiRightUnrestrictionCongruence.prefix_readout_substitution)
    end).
Qed.

Local Lemma prefix_p0_substitution rho variance side W V T E X t h u u' ell p :
  sub rho (Prefix.p0 variance side W V T E X t h u u' ell p) =
    Prefix.p0 variance side (sub rho W) (sub rho V) (sub rho T) (sub rho E) (sub rho X) (sub rho t) (sub rho h)
    (sub rho u) (sub rho u') (sub rho ell) (sub rho p).
Proof.
  cbv beta iota zeta delta [Prefix.p0 Prefix.normalized Prefix.normalize0 Prefix.normalize1 Prefix.normalize2
    Prefix.direct Prefix.step Prefix.inter Prefix.first Prefix.second Prefix.result Prefix.original Prefix.image
    Prefix.post_eq Prefix.flat Prefix.alpha Prefix.past Prefix.target Prefix.fixed Prefix.on Prefix.a0 Prefix.a
    Prefix.d Prefix.f Prefix.s0 Prefix.s Prefix.source Prefix.back Prefix.unit ChiRightIdentityJoin.alpha
    ChiRightIdentityJoin.back ChiRightIdentityJoin.unit ChiRightIdentityJoin.s0].
  boundary_substitute ltac:(fun term =>
    lazymatch term with
    | sub _ (advance_prefix_path _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) => constr:(boundary_advance_substitution)
    | sub _ (Prefix.raw _ _ _ _ _ _ _ _ _ _ _ _ _) => constr:(prefix_raw_substitution)
    | sub _ (Prefix.change0 _ _ _ _ _ _ _ _ _ _ _ _ _) => constr:(prefix_change0_substitution)
    end).
Qed.

Local Lemma prefix_p1_substitution rho variance side W V T E X t h u u' ell p :
  sub rho (Prefix.p1 variance side W V T E X t h u u' ell p) =
    Prefix.p1 variance side (sub rho W) (sub rho V) (sub rho T) (sub rho E) (sub rho X) (sub rho t) (sub rho h)
    (sub rho u) (sub rho u') (sub rho ell) (sub rho p).
Proof.
  cbv beta iota zeta delta [Prefix.p1 Prefix.normalized Prefix.normalize0 Prefix.normalize1 Prefix.normalize2
    Prefix.direct Prefix.step Prefix.inter Prefix.first Prefix.second Prefix.result Prefix.original Prefix.image
    Prefix.post_eq Prefix.flat Prefix.alpha Prefix.past Prefix.target Prefix.fixed Prefix.on Prefix.a0 Prefix.a
    Prefix.d Prefix.f Prefix.s0 Prefix.s Prefix.source Prefix.back Prefix.unit ChiRightIdentityJoin.alpha
    ChiRightIdentityJoin.back ChiRightIdentityJoin.unit ChiRightIdentityJoin.s0].
  boundary_substitute ltac:(fun term =>
    lazymatch term with
    | sub _ (advance_prefix_path _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) => constr:(boundary_advance_substitution)
    | sub _ (Prefix.raw _ _ _ _ _ _ _ _ _ _ _ _ _) => constr:(prefix_raw_substitution)
    | sub _ (Prefix.change1 _ _ _ _ _ _ _ _ _ _ _ _ _) => constr:(prefix_change1_substitution)
    | sub _ (Prefix.p0 _ _ _ _ _ _ _ _ _ _ _ _ _) => constr:(prefix_p0_substitution)
    end).
Qed.

Local Lemma prefix_p2_substitution rho variance side W V T E X t h u u' ell p :
  sub rho (Prefix.p2 variance side W V T E X t h u u' ell p) =
    Prefix.p2 variance side (sub rho W) (sub rho V) (sub rho T) (sub rho E) (sub rho X) (sub rho t) (sub rho h)
    (sub rho u) (sub rho u') (sub rho ell) (sub rho p).
Proof.
  cbv beta iota zeta delta [Prefix.p2 Prefix.normalized Prefix.normalize0 Prefix.normalize1 Prefix.normalize2
    Prefix.direct Prefix.step Prefix.inter Prefix.first Prefix.second Prefix.result Prefix.original Prefix.image
    Prefix.post_eq Prefix.flat Prefix.alpha Prefix.past Prefix.target Prefix.fixed Prefix.on Prefix.a0 Prefix.a
    Prefix.d Prefix.f Prefix.s0 Prefix.s Prefix.source Prefix.back Prefix.unit ChiRightIdentityJoin.alpha
    ChiRightIdentityJoin.back ChiRightIdentityJoin.unit ChiRightIdentityJoin.s0].
  boundary_substitute ltac:(fun term =>
    lazymatch term with
    | sub _ (advance_prefix_path _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) => constr:(boundary_advance_substitution)
    | sub _ (Prefix.raw _ _ _ _ _ _ _ _ _ _ _ _ _) => constr:(prefix_raw_substitution)
    | sub _ (Prefix.change2 _ _ _ _ _ _ _ _ _ _ _ _ _) => constr:(prefix_change2_substitution)
    | sub _ (Prefix.p1 _ _ _ _ _ _ _ _ _ _ _ _ _) => constr:(prefix_p1_substitution)
    end).
Qed.

Local Lemma prefix_identity_prefix_boundary_type_substitution rho variance side W V T E X t h u u' ell p :
  sub_ty rho (identity_prefix_boundary_type variance side W V T E X t h u u' ell p) =
    identity_prefix_boundary_type variance side (sub rho W) (sub rho V) (sub rho T) (sub rho E) (sub rho X) (sub
    rho t) (sub rho h) (sub rho u) (sub rho u') (sub rho ell) (sub rho p).
Proof.
  cbv beta iota zeta delta [identity_prefix_boundary_type Prefix.normalized Prefix.normalize0 Prefix.normalize1
    Prefix.normalize2 Prefix.direct Prefix.step Prefix.inter Prefix.first Prefix.second Prefix.result
    Prefix.original Prefix.image Prefix.post_eq Prefix.flat Prefix.alpha Prefix.past Prefix.target Prefix.fixed
    Prefix.on Prefix.a0 Prefix.a Prefix.d Prefix.f Prefix.s0 Prefix.s Prefix.source Prefix.back Prefix.unit
    ChiRightIdentityJoin.alpha ChiRightIdentityJoin.back ChiRightIdentityJoin.unit ChiRightIdentityJoin.s0].
  boundary_substitute ltac:(fun term =>
    lazymatch term with
    | sub _ (Prefix.raw _ _ _ _ _ _ _ _ _ _ _ _ _) => constr:(prefix_raw_substitution)
    | sub _ (Prefix.actor _ _ _ _ _ _ _ _ _ _ _ _ _) => constr:(prefix_actor_substitution)
    | sub _ (Prefix.change_direct _ _ _ _ _ _ _ _ _ _ _ _ _) => constr:(prefix_change_direct_substitution)
    | sub _ (Prefix.p2 _ _ _ _ _ _ _ _ _ _ _ _ _) => constr:(prefix_p2_substitution)
    end).
Qed.

Local Lemma prefix_boundary_instantiation variance side W V T E X t h u u' ell p :
  (Prefix.template variance side)[^[p;ell;u';u;h;t;X;E;T;V;W]] =
    identity_prefix_boundary_type variance side W V T E X t h u u' ell p.
Proof.
  unfold Prefix.template.
  change [p;ell;u';u;h;t;X;E;T;V;W] with (rev [W;V;T;E;X;t;h;u;u';ell;p]).
  rewrite (template_lower_instance [W;V;T;E;X;t;h;u;u';ell;p]).
  rewrite prefix_identity_prefix_boundary_type_substitution.
  reflexivity.
Qed.

Local Lemma prefix_boundary_template_formed variance side :
  derivable [] (j_ty (tel_ctx (Prefix.parameters variance side)) (Prefix.template variance side)).
Proof.
  set (D := tel_ctx (Prefix.parameters variance side)).
  assert (empty : derivable [] (j_ctx [])) by (eapply derive; [apply r_empty|constructor]).
  assert (formed : derivable [] (j_ctx D)).
  { apply (run_sound [] 100 [] _ empty). destruct variance, side; vm_compute; reflexivity. }
  assert (shape : Prefix.template variance side =
    identity_prefix_boundary_type variance side (v 10) (v 9) (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0)).
  { transitivity ((Prefix.template variance side)[^ids 11]).
    - symmetry. apply ChiRightIdentityTransportAction.lowered_template_identity.
    - apply prefix_boundary_instantiation. }
  rewrite shape.
  apply prefix_boundary_formed.
  1: constructor.
  all: lazymatch goal with |- derivable [] (j_tm ?G (var ?i) _) =>
    pose proof (variable_derivable [] G i _ formed eq_refl) as located;
    first [exact located | destruct variance, side; exact located]
  end.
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
