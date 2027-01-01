(* The outgoing field comparison at identity precomposition. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CanonicalCylinderPostcomposition ContractionReflexivityTyping
  CylinderEvaluationPostcomposition DirectedArrowEquality FibrationUnaryWhiskering ProductProjectionTyping
  LaxCommaProjectionTransport LiftArrowTransformEquations PullbackEndpointProjectionPasting
  PullbackLiftTotalArrow SelfPullSupportingCoherences SphereBridgeTyping PullbackConeCenterComputation
  UnaryArrowTransport UnaryMapEquations DirectedEndpointTransportLaws.
From CaTTExp.Derived Require Import LastMapNaturality ChiRightIdentityGeometry
  ChiRightIdentityTransportAction ChiRightTotalEquationExplicit ChiRightTotalRebaseUnit.

Section Outgoing.
Context (variance : sign) (side : side) (W E X p b z B q k : tm).
Local Definition on x := thenm W E X x p.
Local Definition old := ChiRightTotalEquationExplicit.k_moved_with_post variance side W E X p b z B q k.
Local Definition new := right_total_second_moved variance side W E X p b z B q k.
Local Definition comparison := ChiRightTotalEquationExplicit.k_comparison variance side W E X p b z B q k.
Theorem right_total_outgoing_comparison_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma E star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma p (mapT E X)) -> derivable Sigma (j_tm Gamma b (mapT W E)) ->
  derivable Sigma (j_tm Gamma z (mapT W E)) -> derivable Sigma (j_tm Gamma B (mapT W E)) ->
  derivable Sigma (j_tm Gamma q (eqm W E z B)) ->
  derivable Sigma (j_tm Gamma k (arrv variance side W X (on b) (on z))) ->
  derivable Sigma (j_tm Gamma comparison (eqT (arrv variance side W X (on b) (on B)) old new)).
Proof.
  intros registry W_type E_type X_type p_type b_type z_type B_type q_type k_type.
  pose proof (fun x H => thenm_typed Sigma Gamma W E X x p W_type E_type X_type H p_type) as projected.
  pose proof (unary_map_refl_typed Sigma Gamma W E b W_type E_type b_type) as b_refl.
  pose proof (reverse_map_equality_typed Sigma Gamma W E z B q W_type E_type z_type B_type q_type) as q_back.
  pose proof (sphere_post_equation_typed Sigma Gamma W E X b b
    (reflT (mapT W E) b) p registry W_type E_type X_type b_type b_type b_refl p_type) as at_b.
  pose proof (sphere_post_equation_typed Sigma Gamma W E X B z
    (reverse_map_equality W E z B q) p registry W_type E_type X_type B_type z_type q_back p_type) as at_z.
  pose proof (unary_map_refl_typed Sigma Gamma W X (on b) W_type X_type (projected b b_type)) as at_b_refl.
  pose proof (PullbackConeCenterComputation.post_refl_typed Sigma Gamma W E X p b
    W_type E_type X_type p_type b_type) as at_b_compare.
  pose proof (LiftArrowTransformEquations.map_path_refl_typed Sigma Gamma W X (on B) (on z)
    _ registry at_z) as at_z_compare.
  pose proof (directed_arrow_refl_typed Sigma Gamma variance side W X (on b) (on z) k registry k_type) as k_refl.
  exact (directed_endpoint_transport_congruence_typed Sigma Gamma variance side W X (on b) (on z) (on b) (on B)
    _ _ _ _ k k _ _ _ W_type X_type (projected b b_type) (projected z z_type) (projected b b_type) (projected B B_type)
    at_b at_z at_b_refl at_z k_type k_type at_b_compare at_z_compare k_refl).
Qed.
End Outgoing.

Section Outgoing.
Context (variance : sign) (side : side) (W E X a z b d f p alpha back source unit joined k : tm).
Local Abbreviation I := (id_ob W).
Local Abbreviation pr Y := (ChiRightIdentityGeometry.pre_obj W Y).
Local Abbreviation a0 := (pr E a).
Local Abbreviation z0 := (pr E z).
Local Abbreviation beta := (unit_l W E z).
Local Abbreviation z_back := (ChiRightIdentityGeometry.z_back W E z).
Local Abbreviation fixed := (ChiRightIdentityGeometry.fixed W E).
Local Abbreviation src := (ChiRightIdentityGeometry.src W E b d f back source).
Local Abbreviation dst := (ChiRightIdentityGeometry.dst W E a b f source unit).
Local Abbreviation on := (ChiRightIdentityGeometry.on W E X p).
Local Abbreviation flat := (ChiRightIdentityGeometry.flat W E X p).
Local Definition post_eq a b h := PullbackEndpointProjectionPasting.post_path W E X p a b h.
Local Definition l2 := flat a.
Local Definition r2 := flat z.
Local Definition l3 := post_eq d a0 alpha.
Local Definition r3 := post_eq z0 z0 (fixed z0).
Local Definition l4 := post_eq f d src.
Local Definition r4 := r3.
Local Definition l5 := post_eq f f (fixed f).
Local Definition r5 := post_eq z z0 z_back.
Local Definition L := post_eq f a dst.
Local Definition R := post_eq z z (fixed z).
Local Definition source_eq := incoming_identity_source W E a b d f alpha back source unit joined X p.
Local Definition total_eq := incoming_identity_target W E X z p.
Local Abbreviation move := (PullbackLiftTotalArrow.move_lift_leg variance side W X).
Local Definition k1 := pre_lift_cell variance side W W X I (on a) (on z) k.
Local Definition k2 := move (pr X (on a)) (pr X (on z)) (on a0) (on z0) l2 r2 k1.
Local Definition k3 := move (on a0) (on z0) (on d) (on z0) l3 r3 k2.
Definition incoming_outgoing := move (on d) (on z0) (on f) (on z0) l4 r4 k3.
Local Definition raw := ChiRightTotalEquationExplicit.k_moved_with_post variance side W E X p f z0 z beta incoming_outgoing.
Local Definition chosen := right_total_second_moved variance side W E X p f z0 z beta incoming_outgoing.
Local Definition desired := move (on a) (on z) (on f) (on z) L R k.
Local Definition correction := ChiRightTotalEquationExplicit.k_comparison variance side W E X p f z0 z beta incoming_outgoing.
Local Definition actor := identity_transport_arrow variance side W X (on a) (on z)
  (on a0) (on z0) (on d) (on z0) (on f) (on z0) (on f) (on z)
  l2 r2 l3 r3 l4 r4 l5 r5 L R source_eq total_eq k.
Definition identity_geometry_equation y e :=
  identity_transport_equation variance side W X (on a) (on z)
    (on a0) (on z0) (on d) (on z0) (on f) (on z0) (on f) (on z)
    l2 r2 l3 r3 l4 r4 l5 r5 L R source_eq total_eq k y e.
Definition identity_geometry_equation_type y e :=
  identity_transport_equation_type variance side W X (on a) (on z)
    (on a0) (on z0) (on d) (on z0) (on f) (on z0) (on f) (on z)
    l2 r2 l3 r3 l4 r4 l5 r5 L R source_eq total_eq k y e.
Definition identity_outgoing_comparison :=
  directed_arrow_equality_chain variance side W X (on f) (on z) chosen raw desired
    (directed_arrow_equality_reverse variance side W X (on f) (on z) raw chosen correction) actor.
Definition identity_outgoing_comparison_type := eqT (arrv variance side W X (on f) (on z)) chosen desired.

Local Lemma source_route_shape :
  incoming_identity_source_type W E a b d f alpha back source unit X p =
  eqq W X (on f) (on a)
    (ChiRightIdentityTransportAction.source_route W X (on a) (on a0) (on d) (on f) (on f) l2 l3 l4 l5) L.
Proof.
  unfold incoming_identity_source_type, ChiRightIdentityGeometry.longer_l,
    ChiRightIdentityGeometry.l2, ChiRightIdentityGeometry.l3, ChiRightIdentityGeometry.l4,
    ChiRightIdentityGeometry.l5, ChiRightIdentityGeometry.L, ChiRightIdentityGeometry.post_eq,
    ChiRightIdentityGeometry.a0, ChiRightIdentityTransportAction.source_route, l2, l3, l4, l5, L, post_eq.
  reflexivity.
Qed.

Local Lemma target_route_shape :
  incoming_identity_target_type W E z X p =
  eqq W X (on z) (on z)
    (ChiRightIdentityTransportAction.target_route W X (on z) (on z0) (on z0) (on z0) (on z) r2 r3 r4 r5) R.
Proof.
  unfold incoming_identity_target_type, ChiRightIdentityGeometry.longer_r,
    ChiRightIdentityGeometry.r2, ChiRightIdentityGeometry.r4, ChiRightIdentityGeometry.r3,
    ChiRightIdentityGeometry.r5, ChiRightIdentityGeometry.R, ChiRightIdentityGeometry.post_eq,
    ChiRightIdentityGeometry.z0, ChiRightIdentityTransportAction.target_route, r2, r4, r3, r5, R, post_eq.
  reflexivity.
Qed.

Local Lemma actor_type_shape :
  identity_transport_arrow_type variance side W X (on a) (on z)
    (on a0) (on z0) (on d) (on z0) (on f) (on z0) (on f) (on z)
    l2 r2 l3 r3 l4 r4 l5 r5 L R k = eqT (arrv variance side W X (on f) (on z)) raw desired.
Proof.
  unfold identity_transport_arrow_type, ChiRightIdentityTransportAction.raw,
    ChiRightIdentityTransportAction.canonical, raw, desired, ChiRightTotalEquationExplicit.k_moved_with_post,
    incoming_outgoing, k1, k2, k3, ChiRightTotalEquationExplicit.k_source,
    ChiRightTotalEquationExplicit.k_target, ChiRightTotalEquationExplicit.on,
    ChiRightTotalEquationExplicit.pB, ChiRightTotalEquationExplicit.pZ, l5, r5, post_eq.
  reflexivity.
Qed.

Theorem identity_geometry_action_rules_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma E star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma a (mapT W E)) -> derivable Sigma (j_tm Gamma z (mapT W E)) ->
  derivable Sigma (j_tm Gamma b (mapT W E)) -> derivable Sigma (j_tm Gamma d (mapT W E)) ->
  derivable Sigma (j_tm Gamma f (mapT W E)) -> derivable Sigma (j_tm Gamma p (mapT E X)) ->
  derivable Sigma (j_tm Gamma alpha (eqm W E d a0)) ->
  derivable Sigma (j_tm Gamma back (eqm W E b d)) -> derivable Sigma (j_tm Gamma source (eqm W E f b)) ->
  derivable Sigma (j_tm Gamma unit (eqm W E b a)) -> derivable Sigma (j_tm Gamma joined (join_type W E a b d alpha back unit)) ->
  derivable Sigma (j_tm Gamma k (arrv variance side W X (on a) (on z))) ->
  derivable Sigma (j_tm Gamma actor (eqT (arrv variance side W X (on f) (on z)) raw desired)) /\
  forall y e,
    derivable Sigma (j_tm Gamma y (arrv variance side W X (on a) (on z))) ->
    derivable Sigma (j_tm Gamma e (eqT (arrv variance side W X (on a) (on z)) k y)) ->
    derivable Sigma (j_tm Gamma (identity_geometry_equation y e) (identity_geometry_equation_type y e)).
Proof.
  intros registry W_type E_type X_type a_type z_type b_type d_type f_type p_type
    alpha_type back_type source_type unit_type joined_type k_type.
  pose proof (object_identity_typed Sigma Gamma W W_type) as identity.
  pose proof (fun x H => thenm_typed Sigma Gamma W W E I x W_type W_type E_type identity H) as pre_type.
  pose proof (fun x H => thenm_typed Sigma Gamma W E X x p W_type E_type X_type H p_type) as on_type.
  pose proof (fun x H => unary_map_refl_typed Sigma Gamma W E x W_type E_type H) as refl_type.
  pose proof (fun x y e H K J => sphere_post_equation_typed Sigma Gamma W E X x y e p
    registry W_type E_type X_type H K J p_type) as post_type.
  pose proof (fun x H => assoc3_typed Sigma Gamma W W E X I x p
    W_type W_type E_type X_type identity H p_type) as flat_type.
  pose proof (cylinder_endpoint_chain_typed Sigma Gamma W E f b d source back
    W_type E_type f_type b_type d_type source_type back_type) as src_type.
  pose proof (cylinder_endpoint_chain_typed Sigma Gamma W E f b a source unit
    W_type E_type f_type b_type a_type source_type unit_type) as dst_type.
  pose proof (left_unit_typed Sigma Gamma W E z W_type E_type z_type) as beta_type.
  pose proof (reverse_map_equality_typed Sigma Gamma W E z0 z beta W_type E_type (pre_type z z_type) z_type beta_type) as z_inv.
  pose proof (incoming_identity_source_typed Sigma Gamma W E X a b d f p alpha back source unit joined W_type E_type
    X_type a_type b_type d_type f_type p_type alpha_type back_type source_type unit_type joined_type) as source_comp.
  pose proof (incoming_identity_target_typed Sigma Gamma W E X z p W_type E_type X_type z_type p_type) as target_comp.
  rewrite source_route_shape in source_comp.
  rewrite target_route_shape in target_comp.
  pose proof (identity_transport_arrow_typed Sigma Gamma variance side W X (on a) (on z)
    (on a0) (on z0) (on d) (on z0) (on f) (on z0) (on f) (on z) l2 r2 l3 r3 l4 r4 l5 r5 L R
    source_eq total_eq k) as transport.
  assert (act_check : derivable Sigma (j_tm Gamma actor
    (identity_transport_arrow_type variance side W X (on a) (on z)
      (on a0) (on z0) (on d) (on z0) (on f) (on z0) (on f) (on z)
      l2 r2 l3 r3 l4 r4 l5 r5 L R k))).
  {
    unfold actor.
    apply transport.
    - exact W_type.
    - exact X_type.
    - exact (on_type a a_type).
    - exact (on_type z z_type).
    - exact (on_type a0 (pre_type a a_type)).
    - exact (on_type z0 (pre_type z z_type)).
    - exact (on_type d d_type).
    - exact (on_type z0 (pre_type z z_type)).
    - exact (on_type f f_type).
    - exact (on_type z0 (pre_type z z_type)).
    - exact (on_type f f_type).
    - exact (on_type z z_type).
    - exact (flat_type a a_type).
    - exact (flat_type z z_type).
    - exact (post_type d a0 alpha d_type (pre_type a a_type) alpha_type).
    - exact (post_type z0 z0 (fixed z0) (pre_type z z_type) (pre_type z z_type) (refl_type z0 (pre_type z z_type))).
    - exact (post_type f d src f_type d_type src_type).
    - exact (post_type z0 z0 (fixed z0) (pre_type z z_type) (pre_type z z_type) (refl_type z0 (pre_type z z_type))).
    - exact (post_type f f (fixed f) f_type f_type (refl_type f f_type)).
    - exact (post_type z z0 z_back z_type (pre_type z z_type) z_inv).
    - exact (post_type f a dst f_type a_type dst_type).
    - exact (post_type z z (fixed z) z_type z_type (refl_type z z_type)).
    - exact k_type.
    - exact source_comp.
    - exact target_comp.
  }
  assert (act : derivable Sigma (j_tm Gamma actor (eqT (arrv variance side W X (on f) (on z)) raw desired))).
  { now rewrite <- actor_type_shape. }
  split; [exact act|].
  intros y e y_type e_type.
  pose proof (identity_transport_equation_typed Sigma Gamma variance side W X (on a) (on z)
    (on a0) (on z0) (on d) (on z0) (on f) (on z0) (on f) (on z)
    l2 r2 l3 r3 l4 r4 l5 r5 L R source_eq total_eq k y e) as act_equation.
  unfold identity_geometry_equation, identity_geometry_equation_type.
  apply act_equation.
  - exact W_type.
  - exact X_type.
  - exact (on_type a a_type).
  - exact (on_type z z_type).
  - exact (on_type a0 (pre_type a a_type)).
  - exact (on_type z0 (pre_type z z_type)).
  - exact (on_type d d_type).
  - exact (on_type z0 (pre_type z z_type)).
  - exact (on_type f f_type).
  - exact (on_type z0 (pre_type z z_type)).
  - exact (on_type f f_type).
  - exact (on_type z z_type).
  - exact (flat_type a a_type).
  - exact (flat_type z z_type).
  - exact (post_type d a0 alpha d_type (pre_type a a_type) alpha_type).
  - exact (post_type z0 z0 (fixed z0) (pre_type z z_type) (pre_type z z_type) (refl_type z0 (pre_type z z_type))).
  - exact (post_type f d src f_type d_type src_type).
  - exact (post_type z0 z0 (fixed z0) (pre_type z z_type) (pre_type z z_type) (refl_type z0 (pre_type z z_type))).
  - exact (post_type f f (fixed f) f_type f_type (refl_type f f_type)).
  - exact (post_type z z0 z_back z_type (pre_type z z_type) z_inv).
  - exact (post_type f a dst f_type a_type dst_type).
  - exact (post_type z z (fixed z) z_type z_type (refl_type z z_type)).
  - exact k_type.
  - exact source_comp.
  - exact target_comp.
  - exact y_type.
  - exact e_type.
Qed.

Theorem identity_geometry_action_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma E star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma a (mapT W E)) -> derivable Sigma (j_tm Gamma z (mapT W E)) ->
  derivable Sigma (j_tm Gamma b (mapT W E)) -> derivable Sigma (j_tm Gamma d (mapT W E)) ->
  derivable Sigma (j_tm Gamma f (mapT W E)) -> derivable Sigma (j_tm Gamma p (mapT E X)) ->
  derivable Sigma (j_tm Gamma alpha (eqm W E d a0)) ->
  derivable Sigma (j_tm Gamma back (eqm W E b d)) -> derivable Sigma (j_tm Gamma source (eqm W E f b)) ->
  derivable Sigma (j_tm Gamma unit (eqm W E b a)) -> derivable Sigma (j_tm Gamma joined (join_type W E a b d alpha back unit)) ->
  derivable Sigma (j_tm Gamma k (arrv variance side W X (on a) (on z))) ->
  derivable Sigma (j_tm Gamma actor (eqT (arrv variance side W X (on f) (on z)) raw desired)).
Proof.
  intros registry W_type E_type X_type a_type z_type b_type d_type f_type p_type
    alpha_type back_type source_type unit_type joined_type k_type.
  exact (Logic.proj1 (identity_geometry_action_rules_typed Sigma Gamma registry W_type E_type X_type a_type z_type
    b_type d_type f_type p_type alpha_type back_type source_type unit_type joined_type k_type)).
Qed.


Theorem identity_outgoing_comparison_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma E star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma a (mapT W E)) -> derivable Sigma (j_tm Gamma z (mapT W E)) ->
  derivable Sigma (j_tm Gamma b (mapT W E)) -> derivable Sigma (j_tm Gamma d (mapT W E)) ->
  derivable Sigma (j_tm Gamma f (mapT W E)) -> derivable Sigma (j_tm Gamma p (mapT E X)) ->
  derivable Sigma (j_tm Gamma alpha (eqm W E d a0)) ->
  derivable Sigma (j_tm Gamma back (eqm W E b d)) -> derivable Sigma (j_tm Gamma source (eqm W E f b)) ->
  derivable Sigma (j_tm Gamma unit (eqm W E b a)) -> derivable Sigma (j_tm Gamma joined (join_type W E a b d alpha back unit)) ->
  derivable Sigma (j_tm Gamma k (arrv variance side W X (on a) (on z))) ->
  derivable Sigma (j_tm Gamma incoming_outgoing (arrv variance side W X (on f) (on z0))) ->
  derivable Sigma (j_tm Gamma identity_outgoing_comparison identity_outgoing_comparison_type).
Proof.
  intros registry W_type E_type X_type a_type z_type b_type d_type f_type p_type
    alpha_type back_type source_type unit_type joined_type k_type input_type.
  pose proof (identity_geometry_action_typed Sigma Gamma registry W_type E_type X_type a_type z_type b_type
    d_type f_type p_type alpha_type back_type source_type unit_type joined_type k_type) as act.
  pose proof (object_identity_typed Sigma Gamma W W_type) as identity.
  pose proof (thenm_typed Sigma Gamma W W E I z W_type W_type E_type identity z_type) as z0_type.
  pose proof (fun x H => thenm_typed Sigma Gamma W E X x p W_type E_type X_type H p_type) as on_type.
  pose proof (left_unit_typed Sigma Gamma W E z W_type E_type z_type) as beta_type.
  pose proof (right_total_outgoing_comparison_typed variance side W E X p f z0 z beta incoming_outgoing Sigma Gamma
    registry W_type E_type X_type p_type f_type z0_type z_type beta_type input_type) as fix_post.
  destruct (LaxCommaProjectionTransport.directed_equality_endpoints Sigma Gamma variance side W X (on f) (on z)
    raw chosen correction registry fix_post) as (raw_type & chosen_type).
  destruct (LaxCommaProjectionTransport.directed_equality_endpoints Sigma Gamma variance side W X (on f) (on z)
    raw desired actor registry act) as (_ & desired_type).
  pose proof (directed_arrow_refl_typed Sigma Gamma variance side W X (on f) (on z) raw registry raw_type) as raw_refl.
  pose proof (LaxCommaProjectionTransport.chain_typed Sigma Gamma variance side W X (on f) (on z) raw chosen raw
    correction _ W_type X_type (on_type f f_type) (on_type z z_type) raw_type chosen_type raw_type fix_post raw_refl) as reverse_fix.
  exact (directed_arrow_equality_chain_typed Sigma Gamma variance side W X (on f) (on z) chosen raw desired
    _ actor registry W_type X_type (on_type f f_type) (on_type z z_type) chosen_type raw_type desired_type reverse_fix act).
Qed.
End Outgoing.
