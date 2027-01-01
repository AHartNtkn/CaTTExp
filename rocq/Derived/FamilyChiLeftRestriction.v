(* Restriction of the left χ cone and of the right-cone fields at the pullback comma map. *)
From Stdlib Require Import Lia.
From CaTTExp.Kernel Require Import Judgments.
Import ListNotations.
From CaTTExp.Facts Require Import FamilyPullbackCommaTyping FamilyPullbackLifts FibrationCommaFormation
  ContractionReflexivityTyping CylinderEvaluationPostcomposition FibrationPremiseTyping FibrationUnaryWhiskering JudgmentPresentations LiftCarrierFormation
  ProductProjectionTyping PullbackConeComparison PullbackEndpointProjectionPasting ResidualFormation ResultTypeFormation UnaryArrowTransport.
From CaTTExp.Derived Require Import ChiConeAction ChiConeStructures ChiForwardNaturality ChiLeftInverse ChiLeftRestriction ChiPullbackSection ChiRestrictionBoundary ChiRestrictionEquation ChiRestrictionLastInstance ChiCoordinateEdgePasting ChiCoordinateRouteCongruence ChiForwardCoordinateNaturality ChiLeftCanonicalCoordinate ChiLeftCoordinates ChiRestrictionCoordinates ChiRightCoordinate ChiRightCoordinatePostcomposition ChiRightRestrictionCoordinateNaturality ChiRightRestriction ChiRightRestrictionNaturality ChiRightRestrictionPoint FibrationCommaTyping LastMapNaturality LastRelativeMapEquations RelativeMapPathEquations.
From CaTTExp.Derived Require Import ChiRightCarrierProjections.
Import ChiRightConeCarrierComparison ChiRightCarrierCoordinateProjection ChiRightTopCoordinateProjection.

Section Restriction.
Context (variance : sign) (side : side) (S X t : tm) (G : list tm).
Local Definition E := part_of G 0.
Local Definition p := part_of G 1.
Local Definition a := part_of G 2.
Local Definition ell := part_of G 4.
Local Definition P := pull_sg E S X p t.
Local Definition T := comma variance side E X p 0.
Local Definition u := comma variance side E X p 1.
Local Definition V := comma variance side (gen P 0) S (gen P 2) 0.
Local Definition h := pullback_comma_map variance side E S X p t.
Local Definition L := restricted_chi_left variance side E T a V h.
Local Definition W := gen L 0.
Local Definition f := gen L 1.
Local Definition z := gen L 2.
Local Definition w := gen L 3.
Local Definition f_old := thenm W V T f h.
Local Definition w_old := restrict_m variance side E T a V h W f z w.

Definition restricted_family_chi_left := W.
Definition family_chi_left_restriction := chi_left_restriction variance side E T a V h.
Definition family_chi_restriction_m :=
  chi_restriction_m_witness variance side E X p T u a ell V h W f z w.
Definition family_chi_restriction_k :=
  chi_restriction_k_witness variance side E X p T u a ell V h W f z w.

Definition family_chi_restriction_last :=
  chi_restriction_last_witness variance side E X p T u a ell V h W f z w.

Definition family_chi_left_composite :=
  chi_left_lift_naturality variance side E X p T u a ell W f_old z w_old.

Local Definition old_m := restricted_right_m variance side E X p T u a ell V h W f z w.
Local Definition old_k := restricted_right_k variance side E X p T u a ell V h W f z w.
Local Definition old_r := restricted_right_r variance side E X p T u a ell V h W f z w.
Local Definition new_m := original_right_m variance side E X p T u a ell V h W f z w.
Local Definition new_k := original_right_k variance side E X p T u a ell V h W f z w.
Local Definition new_r := original_right_r variance side E X p T u a ell V h W f z w.
Local Definition R := Rsg variance side E X p T u a ell.

Definition family_chi_restriction_carrier :=
  right_cone_carrier_comparison variance side E X p T u a ell W f_old z old_m old_k old_r new_m new_k new_r
    family_chi_restriction_m family_chi_restriction_k family_chi_restriction_last.

Definition family_chi_restriction_carrier_coordinate :=
  right_cone_carrier_coordinate_projection variance side E X p T u a ell W f_old z old_m old_k old_r new_m new_k new_r
    family_chi_restriction_m family_chi_restriction_k family_chi_restriction_last.
Definition family_chi_restriction_carrier_coordinate_type :=
  right_cone_carrier_coordinate_projection_type variance side E X p T u a ell W f_old z old_m old_k old_r new_m new_k new_r
    family_chi_restriction_m family_chi_restriction_k family_chi_restriction_last.

Local Lemma original_lift_shape :
  chi_cone_lift variance side E X p T u a ell W f_old z w_old = lft R [new_r; new_k; new_m; z; f_old; W] 0.
Proof.
  unfold new_r, new_k, new_m, original_right_m, original_right_k, original_right_r,
    ChiRestrictionLastInstance.original_image, ChiRestrictionBoundary.original_image, chi_cone_lift.
  unfold ChiRestrictionBoundary.moved_outgoing, ChiRestrictionBoundary.composite, w_old, f_old.
  unfold chi_cone_arguments. reflexivity.
Qed.

Local Definition restricted_image := ChiRestrictionBoundary.restricted_image variance side E X p T u a ell V h W f z w.
Local Definition Q := restricted_chi_right variance side E X p T u a ell V h.
Definition family_restricted_chi := chi variance side E X p V (thenm V T E h u) (thenm V T E h a)
  (pre_lift_cell variance side V T E h u a ell).
Local Definition right_composite := thenm W (gen Q 0) (gen R 0) family_restricted_chi
  (chi_right_restriction variance side E X p T u a ell V h).
Local Definition image_m := nth 2 restricted_image (var 0).
Local Definition image_k := nth 1 restricted_image (var 0).
Local Definition image_r := nth 0 restricted_image (var 0).
Local Definition image_fields := [image_r; image_k; image_m; z; f; W].
Local Definition left_fields := [w_old; z; f_old; W].
Local Definition old_coordinate :=
  right_coordinate_beta variance side E X p T u a ell W f_old z old_m old_k old_r.
Local Definition new_coordinate :=
  right_coordinate_beta variance side E X p T u a ell W f_old z new_m new_k new_r.
Local Definition right_relative_coordinate :=
  natural_last_map Q image_fields (gens Q) (lifts Q image_fields 6) T
    (ChiRightRestrictionCoordinateNaturality.coordinate T V h).
Local Definition left_relative_coordinate :=
  natural_last_map (Lsg variance side T E a) left_fields (gens (Lsg variance side T E a))
    (lifts (Lsg variance side T E a) left_fields 4) T (var 2).
Local Lemma right_composite_shape :
  right_restriction_composite variance side E X p T u a ell V h W f z
    (nth 2 restricted_image (var 0)) (nth 1 restricted_image (var 0)) (nth 0 restricted_image (var 0)) = right_composite.
Proof.
  unfold right_restriction_composite, right_composite, family_restricted_chi. rewrite chi_at_generators.
  unfold chi_cone_lift, restricted_image, ChiRestrictionBoundary.restricted_image, ChiRestrictionBoundary.restricted_end,
    ChiRestrictionBoundary.restricted_arrow, W, f, z, w, L, restricted_chi_left, Q, restricted_chi_right.
  unfold chi_cone_arguments. reflexivity.
Qed.
Local Definition left_composite := thenm W (gen (Lsg variance side T E a) 0) (gen R 0)
  (chi_left_restriction variance side E T a V h) (chi variance side E X p T u a ell).
Local Definition right_point := right_restriction_at_cone variance side E X p T u a ell V h W f z
  (nth 2 restricted_image (var 0)) (nth 1 restricted_image (var 0)) (nth 0 restricted_image (var 0)).
Local Lemma right_point_shape : right_point = lft R [old_r; old_k; old_m; z; f_old; W] 0.
Proof.
  unfold right_point, right_restriction_at_cone, old_r, old_k, old_m, restricted_right_r, restricted_right_k,
    restricted_right_m, ChiRestrictionLastInstance.restricted_image, f_old. reflexivity.
Qed.
Local Definition left_point := chi_cone_lift variance side E X p T u a ell W f_old z w_old.
Local Definition right_naturality := right_restriction_lift_naturality variance side E X p T u a ell V h W f z
  (nth 2 restricted_image (var 0)) (nth 1 restricted_image (var 0)) (nth 0 restricted_image (var 0)).
Local Lemma restricted_chi_image :
  family_restricted_chi = lft Q image_fields 0.
Proof.
  unfold family_restricted_chi. rewrite chi_at_generators.
  change (chi_cone_lift variance side E X p V (thenm V T E h u) (thenm V T E h a)
    (pre_lift_cell variance side V T E h u a ell) W f z w = lft Q image_fields 0).
  unfold chi_cone_lift, image_fields, image_m, image_k, image_r, restricted_image, Q,
    ChiRestrictionBoundary.restricted_image, ChiRestrictionBoundary.restricted_end,
    ChiRestrictionBoundary.restricted_arrow, restricted_chi_right, ChiRestrictionEquation.restrict, ChiRestrictionEquation.arrow.
  cbn [chi_cone_arguments nth]. reflexivity.
Qed.

Definition family_chi_right_restriction_coordinate_naturality :=
  right_restriction_coordinate_naturality variance side E X p T u a ell V h W f z image_m image_k image_r.
Definition family_chi_right_restriction_coordinate_naturality_type :=
  relative_map_equation_naturality_type W (gen Q 0) (gen R 0) T family_restricted_chi (gen R 1)
    right_point (chi_right_restriction variance side E X p T u a ell V h)
    f_old (thenm (gen Q 0) V T (gen Q 1) h) old_coordinate
    (chi_restriction_first_coordinate variance side E X p T u a ell V h) right_naturality right_relative_coordinate.
Definition family_chi_left_restriction_coordinate_naturality :=
  chi_left_lift_coordinate_naturality variance side E X p T u a ell W f_old z w_old.
Definition family_chi_left_restriction_coordinate_naturality_type :=
  relative_map_equation_naturality_type W (gen (Lsg variance side T E a) 0) (gen R 0) T
    family_chi_left_restriction (gen R 1) left_point (chi variance side E X p T u a ell)
    f_old (gen (Lsg variance side T E a) 1) new_coordinate
    (chi_first_coordinate variance side E X p T u a ell) family_chi_left_composite left_relative_coordinate.

Local Definition right_restrict := chi_right_restriction variance side E X p T u a ell V h.
Local Definition right_first := chi_restriction_first_coordinate variance side E X p T u a ell V h.
Local Definition restricted_coordinate := thenm (gen Q 0) V T (gen Q 1) h.
Local Definition restricted_chi_projection :=
  chi_first_coordinate variance side E X p V (thenm V T E h u) (thenm V T E h a)
    (pre_lift_cell variance side V T E h u a ell).
Local Lemma restricted_chi_projection_shape :
  restricted_chi_projection = natural_last_map Q image_fields (gens Q) (lifts Q image_fields 6) V (var 4).
Proof.
  assert (arguments : chi_arguments variance side E X p V (thenm V T E h u) (thenm V T E h a)
      (pre_lift_cell variance side V T E h u a ell) = image_fields).
  { pose proof restricted_chi_image as lifted.
    unfold family_restricted_chi in lifted. rewrite chi_is_lift in lifted.
    exact (f_equal (fun term => match term with lft _ inputs _ => inputs | _ => [] end) lifted). }
  unfold restricted_chi_projection, chi_first_coordinate, ChiRestrictionCoordinates.image.
  rewrite arguments. unfold right_coordinate_beta, image_fields. reflexivity.
Qed.

Local Definition right_canonical_projection :=
  post_chi_coordinate W (gen Q 0) V T family_restricted_chi (gen Q 1) h f restricted_chi_projection.
Local Definition right_projection_agreement :=
  chi_right_coordinate_postcomposition variance side E X p V (thenm V T E h u) (thenm V T E h a)
    (pre_lift_cell variance side V T E h u a ell) W T h f z image_m image_k image_r.
Local Definition right_canonical_route :=
  relative_map_equation_right W (gen Q 0) (gen R 0) T family_restricted_chi (gen R 1)
    right_restrict f_old restricted_coordinate right_first right_canonical_projection.
Local Definition right_canonical_naturality :=
  relative_coordinate_change W (gen Q 0) (gen R 0) T family_restricted_chi (gen R 1) right_point right_restrict
    f_old restricted_coordinate old_coordinate right_first right_naturality right_relative_coordinate right_canonical_projection
    family_chi_right_restriction_coordinate_naturality right_projection_agreement.
Local Definition left_coordinate_route :=
  relative_map_equation_right W (gen (Lsg variance side T E a) 0) (gen R 0) T family_chi_left_restriction (gen R 1)
    (chi variance side E X p T u a ell) f_old (gen (Lsg variance side T E a) 1)
    (chi_first_coordinate variance side E X p T u a ell) left_relative_coordinate.

Local Definition original_left := gen (Lsg variance side T E a) 0.
Local Definition original_left_coordinate := gen (Lsg variance side T E a) 1.
Local Definition original_chi := chi variance side E X p T u a ell.
Local Definition first_projection := gen R 1.
Local Definition left_route_start := thenm W (gen R 0) T left_composite first_projection.
Local Definition nested_left_coordinate := thenm original_left (gen R 0) T original_chi first_projection.
Local Definition left_route_middle := thenm W original_left T family_chi_left_restriction nested_left_coordinate.
Local Definition left_lift_coordinate := thenm W original_left T family_chi_left_restriction original_left_coordinate.
Local Definition left_coordinate_association :=
  assoc3 W original_left (gen R 0) T family_chi_left_restriction original_chi first_projection.
Local Definition left_coordinate_whiskering :=
  wh W original_left T family_chi_left_restriction nested_left_coordinate original_left_coordinate
    (chi_first_coordinate variance side E X p T u a ell).
Local Definition left_canonical_projection := left_coordinate_beta variance side E T a true W f_old z w_old.
Local Definition left_projection_agreement :=
  left_canonical_coordinate_comparison variance side E T a W f_old z w_old.
Local Definition left_canonical_route :=
  chain_three_maps W T left_route_start left_route_middle left_lift_coordinate f_old
    left_coordinate_association left_coordinate_whiskering left_canonical_projection.
Local Definition left_route_agreement :=
  chi_coordinate_route_congruence W T left_route_start left_route_middle left_lift_coordinate f_old
    left_coordinate_association left_coordinate_whiskering left_relative_coordinate left_canonical_projection left_projection_agreement.
Local Definition left_coordinate_paste :=
  cylinder_endpoint_chain W T left_route_start (thenm W (gen R 0) T left_point first_projection) f_old
    (PullbackEndpointProjectionPasting.post_path W (gen R 0) T first_projection left_composite left_point family_chi_left_composite)
    new_coordinate.
Local Definition left_canonical_naturality :=
  PullbackConeComparison.square_chain W T left_route_start f_old left_coordinate_paste left_coordinate_route left_canonical_route
    family_chi_left_restriction_coordinate_naturality left_route_agreement.

Definition family_chi_supplied_coordinate_bridge :=
  chi_coordinate_bridge W (gen R 0) T (gen R 1) right_composite left_composite f_old
    right_canonical_route left_canonical_route.

Definition family_chi_supplied_coordinate_bridge_comparison :=
  chi_coordinate_edge_pasting W (gen R 0) T (gen R 1) right_composite right_point left_point left_composite f_old
    right_naturality family_chi_restriction_carrier family_chi_left_composite old_coordinate new_coordinate
    right_canonical_route left_canonical_route right_canonical_naturality
    family_chi_restriction_carrier_coordinate left_canonical_naturality.

Definition family_chi_supplied_coordinate_bridge_comparison_type :=
  chi_coordinate_edge_pasting_type W (gen R 0) T (gen R 1) right_composite right_point left_point left_composite f_old
    right_naturality family_chi_restriction_carrier family_chi_left_composite right_canonical_route left_canonical_route.

Definition family_chi_restriction_square :=
  chain_three_maps W (gen R 0) right_composite right_point left_point left_composite
    right_naturality family_chi_restriction_carrier
    (reverse_map_equality W (gen R 0) left_composite left_point family_chi_left_composite).

Local Opaque thenm cylinder_endpoint_chain.
Local Lemma family_chi_left_restriction_and_coordinate_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma S star) ->
  derivable Sigma (j_tm Gamma t (mapT S X)) ->
  Forall (derivable Sigma) (families_ok Gamma [Fibration X variance side G]) ->
  derivable Sigma (j_tm Gamma family_chi_left_restriction
    (mapT restricted_family_chi_left (chosen_chi_left variance side X G))) /\
  derivable Sigma (j_tm Gamma family_chi_left_composite
    (eqm W (chosen_chi_right variance side X G)
      (thenm W (chosen_chi_left variance side X G) (chosen_chi_right variance side X G)
        family_chi_left_restriction (chosen_chi_forward variance side X G))
      (chi_cone_lift variance side E X p T u a ell W f_old z w_old))) /\
  derivable Sigma (j_tm Gamma family_chi_restriction_m
    (right_restriction_m_comparison_type variance side E X p T u a ell V h W f z w)) /\
  derivable Sigma (j_tm Gamma family_chi_restriction_k
    (right_restriction_k_comparison_type variance side E X p T u a ell V h W f z w)) /\
  derivable Sigma (j_tm Gamma family_chi_restriction_last
    (right_restriction_last_comparison_type variance side E X p T u a ell V h W f z w)) /\
  derivable Sigma (j_tm Gamma family_chi_restriction_carrier
    (eqm W (gen R 0) (lft R [old_r; old_k; old_m; z; f_old; W] 0)
      (chi_cone_lift variance side E X p T u a ell W f_old z w_old))) /\
  derivable Sigma (j_tm Gamma family_restricted_chi (mapT W (gen Q 0))) /\
  derivable Sigma (j_tm Gamma family_chi_restriction_carrier_coordinate family_chi_restriction_carrier_coordinate_type) /\
  derivable Sigma (j_tm Gamma family_chi_right_restriction_coordinate_naturality
    family_chi_right_restriction_coordinate_naturality_type) /\
  derivable Sigma (j_tm Gamma family_chi_left_restriction_coordinate_naturality
    family_chi_left_restriction_coordinate_naturality_type) /\
  derivable Sigma (j_tm Gamma family_chi_supplied_coordinate_bridge_comparison
    family_chi_supplied_coordinate_bridge_comparison_type) /\
  derivable Sigma (j_tm Gamma family_chi_restriction_square (eqm W (gen R 0) right_composite left_composite)).
Proof.
  intros registry X_type S_type t_type family.
  pose proof (fun k => fibration_part_typed Sigma Gamma X variance side G k family) as part_type.
  pose proof (part_type 0 ltac:(cbv; lia)) as E_type.
  pose proof (part_type 1 ltac:(cbv; lia)) as p_type.
  pose proof (part_type 2 ltac:(cbv; lia)) as a_type.
  pose proof (part_type 4 ltac:(cbv; lia)) as ell_type.
  destruct (fibration_comma_typed Sigma Gamma variance side E X p registry E_type X_type p_type)
    as (T_type & u_type & _ & _).
  destruct (family_pullback_comma_typed Sigma Gamma variance side E S X p t registry
    E_type S_type X_type p_type t_type) as (V_type & _ & _ & _ & h_type & _).
  pose proof (chi_left_restriction_typed Sigma Gamma variance side E T a V h
    registry E_type T_type a_type V_type h_type) as left_typed.
  split; [exact left_typed|].
  assert (left_args : derivable Sigma (j_args Gamma [w_old; z; f_old; W] (sg_ctx (entries (Lsg variance side T E a))))).
  { set (original := Lsg variance side T E a).
    change (derivable Sigma (j_tm Gamma (lft original [w_old; z; f_old; W] 0) (mapT W (gen original 0))))
      in left_typed.
    apply term_derivation_iff in left_typed as (ps & row & premises).
    destruct (lift_rule_inputs _ _ _ _ _ _ _ row premises) as (_ & _ & _ & args). exact args. }
  pose proof (chi_left_lift_naturality_typed Sigma Gamma variance side E X p T u a ell W f_old z w_old
    registry E_type X_type p_type T_type u_type a_type ell_type left_args) as left_natural.
  split.
  - exact left_natural.
  - pose proof (thenm_typed Sigma Gamma V T E h a V_type T_type E_type h_type a_type) as restricted_a.
    destruct (lax_comma_generators_typed Sigma Gamma variance side V E (thenm V T E h a)
      registry V_type E_type restricted_a) as (W_type & f_type & z_type & w_type).
    destruct (chi_restriction_boundaries_typed Sigma Gamma variance side E X p T u a ell V h W f z w
      registry E_type X_type p_type T_type u_type a_type ell_type V_type h_type W_type f_type z_type w_type)
      as (m_path & k_path).
    split; [exact m_path|]. split; [exact k_path|].
    pose proof (chi_restriction_last_typed variance side E X p T u a ell V h W f z w Sigma Gamma
      registry E_type X_type p_type T_type u_type a_type ell_type V_type h_type W_type f_type z_type w_type) as final_path.
    split; [exact final_path|].
    rewrite right_restriction_last_comparison_shape in final_path.
    pose proof (thenm_typed Sigma Gamma V T E h u V_type T_type E_type h_type u_type) as restricted_u.
    pose proof (pre_lift_cell_typed Sigma Gamma variance side V T E h u a ell
      registry V_type T_type E_type h_type u_type a_type ell_type) as restricted_ell.
    pose proof (chi_cone_lift_typed Sigma Gamma variance side E X p V (thenm V T E h u) (thenm V T E h a)
      (pre_lift_cell variance side V T E h u a ell) W f z w registry E_type X_type p_type V_type
      restricted_u restricted_a restricted_ell W_type f_type z_type w_type) as restricted_lift.
    pose proof restricted_lift as restricted_map.
    unfold chi_cone_lift in restricted_lift.
    apply term_derivation_iff in restricted_lift as (ps & row & premises).
    destruct (lift_rule_inputs _ _ _ _ _ _ _ row premises) as (_ & _ & _ & restricted_args).
    pose proof (chi_right_restriction_point_typed Sigma Gamma variance side E X p T u a ell V h W f z
      (nth 2 (ChiRestrictionBoundary.restricted_image variance side E X p T u a ell V h W f z w) (var 0))
      (nth 1 (ChiRestrictionBoundary.restricted_image variance side E X p T u a ell V h W f z w) (var 0))
      (nth 0 (ChiRestrictionBoundary.restricted_image variance side E X p T u a ell V h W f z w) (var 0))
      registry E_type X_type p_type T_type u_type a_type ell_type V_type h_type restricted_args) as old_args.
    cbv zeta in old_args.
    change (derivable Sigma (j_args Gamma [old_r; old_k; old_m; z; f_old; W] (sg_ctx (entries R)))) in old_args.
    destruct (read_right_cone Sigma Gamma variance side E X p T u a ell W f_old z old_m old_k old_r old_args)
      as (old_source & old_k_type & old_r_type).
    destruct (read_left_cone Sigma Gamma variance side E T a W f_old z w_old left_args)
      as (_ & f_old_type & _ & w_old_type).
    pose proof (chi_cone_lift_typed Sigma Gamma variance side E X p T u a ell W f_old z w_old
      registry E_type X_type p_type T_type u_type a_type ell_type W_type f_old_type z_type w_old_type) as original_image.
    unfold chi_cone_lift in original_image.
    apply term_derivation_iff in original_image as (ps' & row' & premises').
    destruct (lift_rule_inputs _ _ _ _ _ _ _ row' premises') as (_ & _ & _ & original_args).
    destruct (read_right_cone Sigma Gamma variance side E X p T u a ell W f_old z new_m new_k new_r original_args)
      as (new_source & new_k_type & _).
    change (derivable Sigma (j_tm Gamma family_chi_restriction_m
      (eqT (arrv variance side W E (thenm W T E f_old u) z) old_m new_m))) in m_path.
    change (derivable Sigma (j_tm Gamma family_chi_restriction_k
      (eqT (ChiConeStructures.right_cone_base_type variance side E X p T a W f_old z) old_k new_k))) in k_path.
    pose proof (right_cone_carrier_comparison_typed variance side E X p T u a ell W f_old z old_m old_k old_r
      new_m new_k new_r family_chi_restriction_m family_chi_restriction_k family_chi_restriction_last Sigma Gamma
      registry E_type X_type p_type T_type u_type a_type ell_type old_source old_k_type old_r_type
      new_source new_k_type m_path k_path final_path) as carrier.
    change (derivable Sigma (j_tm Gamma family_chi_restriction_carrier
      (eqm W (gen R 0) (lft R [old_r; old_k; old_m; z; f_old; W] 0)
        (lft R [new_r; new_k; new_m; z; f_old; W] 0)))) in carrier.
    rewrite <- original_lift_shape in carrier.
    split; [exact carrier|].
    split.
    { unfold family_restricted_chi. rewrite chi_at_generators. exact restricted_map. }
    pose proof (right_cone_carrier_coordinate_projection_typed variance side E X p T u a ell W f_old z old_m old_k old_r
      new_m new_k new_r family_chi_restriction_m family_chi_restriction_k family_chi_restriction_last Sigma Gamma
      registry E_type X_type p_type T_type u_type a_type ell_type old_source old_k_type old_r_type
      new_source new_k_type m_path k_path final_path) as carrier_coordinate.
    pose proof (right_restriction_coordinate_naturality_typed variance side E X p T u a ell V h Sigma Gamma
      W f z image_m image_k image_r registry E_type X_type p_type T_type u_type a_type ell_type V_type h_type
      restricted_args) as right_coordinates.
    assert (right_projected : derivable Sigma (j_tm Gamma family_chi_right_restriction_coordinate_naturality
        family_chi_right_restriction_coordinate_naturality_type)).
    { unfold family_chi_right_restriction_coordinate_naturality_type.
      rewrite restricted_chi_image.
      unfold right_restriction_coordinate_naturality_type in right_coordinates. exact right_coordinates. }
    pose proof (chi_left_lift_coordinate_naturality_typed variance side E X p T u a ell Sigma Gamma W f_old z w_old
      registry E_type X_type p_type T_type u_type a_type ell_type left_args) as left_coordinates.
    split; [exact carrier_coordinate|].
    split; [exact right_projected|].
    assert (left_projected : derivable Sigma (j_tm Gamma family_chi_left_restriction_coordinate_naturality
        family_chi_left_restriction_coordinate_naturality_type)) by exact left_coordinates.
    split; [exact left_projected|].
    rewrite <- right_point_shape in carrier.
    pose proof (right_restriction_lift_naturality_typed variance side E X p T u a ell V h Sigma Gamma W f z
      (nth 2 restricted_image (var 0)) (nth 1 restricted_image (var 0)) (nth 0 restricted_image (var 0))
      registry E_type X_type p_type T_type u_type a_type ell_type V_type h_type restricted_args) as right_natural.
    rewrite right_composite_shape in right_natural.
    change (derivable Sigma (j_tm Gamma right_naturality (eqm W (gen R 0) right_composite right_point))) in right_natural.
    change (derivable Sigma (j_tm Gamma family_chi_left_composite (eqm W (gen R 0) left_composite left_point))) in left_natural.
    pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry right_natural)) as right_eq.
    pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry left_natural)) as left_eq.
    destruct (reflexivity_cell_premises _ _ _ _ _ _ _ right_eq) as (map_formed & right_type & right_point_type & _).
    destruct (reflexivity_cell_premises _ _ _ _ _ _ _ left_eq) as (_ & left_type & left_point_type & _).
    destruct (Logic.proj1 (maps_formation_iff Sigma Gamma [W] (gen R 0)) map_formed) as (_ & R_type & _).
    split.
    { destruct (chi_restriction_coordinates_typed variance side E X p T u a ell V h Sigma Gamma registry
        E_type X_type p_type T_type u_type a_type ell_type V_type h_type) as (_ & pi_type & _).
      pose proof (right_coordinate_beta_from_lift_typed Sigma Gamma variance side E X p T u a ell
        W f_old z old_m old_k old_r registry T_type right_point_type) as beta_old.
      pose proof (right_coordinate_beta_from_lift_typed Sigma Gamma variance side E X p T u a ell
        W f_old z new_m new_k new_r registry T_type left_point_type) as beta_new.
      change (derivable Sigma (j_tm Gamma family_chi_left_restriction_coordinate_naturality
        (map_path_projection_type W (gen R 0) T (gen R 1) left_composite left_point f_old
          left_coordinate_route new_coordinate family_chi_left_composite))) in left_projected.
      change (derivable Sigma (j_tm Gamma family_chi_restriction_carrier_coordinate
        (map_path_projection_type W (gen R 0) T (gen R 1) right_point left_point f_old
          old_coordinate new_coordinate family_chi_restriction_carrier))) in carrier_coordinate.
      destruct (chi_right_structure Sigma Gamma variance side E X p V (thenm V T E h u) (thenm V T E h a)
        (pre_lift_cell variance side V T E h u a ell) registry E_type X_type p_type V_type restricted_u restricted_a
        restricted_ell) as (restricted_signed & _).
      pose proof (chi_right_coordinate_postcomposition_typed variance side E X p V (thenm V T E h u)
        (thenm V T E h a) (pre_lift_cell variance side V T E h u a ell) W T h f z image_m image_k image_r
        Sigma Gamma registry restricted_signed V_type T_type h_type restricted_args) as right_agreement.
      assert (right_canonical_ends : derivable Sigma (j_tm Gamma right_projection_agreement
        (eqq W T (thenm W (gen Q 0) T family_restricted_chi restricted_coordinate) f_old
          right_relative_coordinate right_canonical_projection))).
      { unfold right_canonical_projection.
        rewrite !restricted_chi_image, restricted_chi_projection_shape. exact right_agreement. }
      pose proof (relative_coordinate_change_typed W (gen Q 0) (gen R 0) T family_restricted_chi (gen R 1) right_point
        right_restrict f_old restricted_coordinate old_coordinate right_first right_naturality right_relative_coordinate
        right_canonical_projection family_chi_right_restriction_coordinate_naturality right_projection_agreement
        Sigma Gamma registry W_type T_type right_projected right_canonical_ends) as canonical_right.
      pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry canonical_right)) as right_formed.
      pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry left_projected)) as left_formed.
      destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ right_formed) as (_ & _ & right_route & _).
      destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ left_formed) as (_ & _ & left_route & _).
      change (derivable Sigma (j_tm Gamma right_canonical_route
        (eqm W T (thenm W (gen R 0) T right_composite (gen R 1)) f_old))) in right_route.
      change (derivable Sigma (j_tm Gamma left_coordinate_route
        (eqm W T (thenm W (gen R 0) T left_composite (gen R 1)) f_old))) in left_route.
      pose proof (left_canonical_coordinate_comparison_typed Sigma Gamma variance side E T a W f_old z w_old
        registry E_type T_type a_type left_args) as projection_agreement.
      pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry projection_agreement)) as canonical_formed.
      destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ canonical_formed) as (_ & _ & canonical_projection & _).
      pose proof (chi_coordinate_route_congruence_typed Sigma Gamma W T left_route_start left_route_middle
        left_lift_coordinate f_old left_coordinate_association left_coordinate_whiskering left_relative_coordinate
        left_canonical_projection left_projection_agreement W_type T_type left_route canonical_projection
        projection_agreement) as route_agreement.
      pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry route_agreement)) as route_formed.
      destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ route_formed) as (_ & _ & canonical_route & _).
      destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ left_formed) as (left_map & itinerary & _ & _).
      destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ left_map) as (_ & left_start & _ & _).
      pose proof (PullbackConeComparison.square_chain_typed Sigma Gamma W T left_route_start f_old
        left_coordinate_paste left_coordinate_route left_canonical_route family_chi_left_restriction_coordinate_naturality
        left_route_agreement W_type T_type left_start f_old_type itinerary left_route canonical_route left_projected route_agreement)
        as canonical_left.
      exact (chi_coordinate_edge_pasting_typed Sigma Gamma W (gen R 0) T (gen R 1)
        right_composite right_point left_point left_composite f_old right_naturality family_chi_restriction_carrier
        family_chi_left_composite old_coordinate new_coordinate right_canonical_route left_canonical_route
        right_canonical_naturality family_chi_restriction_carrier_coordinate
        left_canonical_naturality W_type R_type T_type pi_type right_type right_point_type
        left_point_type left_type f_old_type right_natural carrier left_natural beta_old beta_new right_route canonical_route
        canonical_right carrier_coordinate canonical_left). }
    pose proof (reverse_map_equality_typed Sigma Gamma W (gen R 0) left_composite left_point family_chi_left_composite
      W_type R_type left_type left_point_type left_natural) as left_reverse.
    exact (chain_three_maps_typed Sigma Gamma W (gen R 0) right_composite right_point left_point left_composite
      right_naturality family_chi_restriction_carrier _ W_type R_type right_type right_point_type left_point_type left_type
      right_natural carrier left_reverse).
Qed.

Theorem family_chi_left_restriction_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma S star) ->
  derivable Sigma (j_tm Gamma t (mapT S X)) ->
  Forall (derivable Sigma) (families_ok Gamma [Fibration X variance side G]) ->
  derivable Sigma (j_tm Gamma family_chi_left_restriction
    (mapT restricted_family_chi_left (chosen_chi_left variance side X G))) /\
  derivable Sigma (j_tm Gamma family_chi_left_composite
    (eqm W (chosen_chi_right variance side X G)
      (thenm W (chosen_chi_left variance side X G) (chosen_chi_right variance side X G)
        family_chi_left_restriction (chosen_chi_forward variance side X G))
      (chi_cone_lift variance side E X p T u a ell W f_old z w_old))) /\
  derivable Sigma (j_tm Gamma family_chi_restriction_m
    (right_restriction_m_comparison_type variance side E X p T u a ell V h W f z w)) /\
  derivable Sigma (j_tm Gamma family_chi_restriction_k
    (right_restriction_k_comparison_type variance side E X p T u a ell V h W f z w)) /\
  derivable Sigma (j_tm Gamma family_chi_restriction_last
    (right_restriction_last_comparison_type variance side E X p T u a ell V h W f z w)) /\
  derivable Sigma (j_tm Gamma family_chi_restriction_carrier
    (eqm W (gen R 0) (lft R [old_r; old_k; old_m; z; f_old; W] 0)
      (chi_cone_lift variance side E X p T u a ell W f_old z w_old))) /\
  derivable Sigma (j_tm Gamma family_restricted_chi (mapT W (gen Q 0))) /\
  derivable Sigma (j_tm Gamma family_chi_restriction_square (eqm W (gen R 0) right_composite left_composite)).
Proof.
  intros registry X_type S_type t_type family.
  destruct (family_chi_left_restriction_and_coordinate_typed Sigma Gamma registry X_type S_type t_type family)
    as (left & composite & m_path & k_path & last & carrier & chi_typed & _ & _ & _ & _ & square).
  repeat split; assumption.
Qed.

Theorem family_chi_restriction_carrier_coordinate_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma S star) ->
  derivable Sigma (j_tm Gamma t (mapT S X)) ->
  Forall (derivable Sigma) (families_ok Gamma [Fibration X variance side G]) ->
  derivable Sigma (j_tm Gamma family_chi_restriction_carrier_coordinate family_chi_restriction_carrier_coordinate_type).
Proof.
  intros registry X_type S_type t_type family.
  destruct (family_chi_left_restriction_and_coordinate_typed Sigma Gamma registry X_type S_type t_type family)
    as (_ & _ & _ & _ & _ & _ & _ & coordinate & _).
  exact coordinate.
Qed.

Theorem family_chi_restriction_outer_coordinates_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma S star) ->
  derivable Sigma (j_tm Gamma t (mapT S X)) ->
  Forall (derivable Sigma) (families_ok Gamma [Fibration X variance side G]) ->
  derivable Sigma (j_tm Gamma family_chi_right_restriction_coordinate_naturality
    family_chi_right_restriction_coordinate_naturality_type) /\
  derivable Sigma (j_tm Gamma family_chi_left_restriction_coordinate_naturality
    family_chi_left_restriction_coordinate_naturality_type).
Proof.
  intros registry X_type S_type t_type family.
  destruct (family_chi_left_restriction_and_coordinate_typed Sigma Gamma registry X_type S_type t_type family)
    as (_ & _ & _ & _ & _ & _ & _ & _ & right_coordinate & left_coordinate & _).
  exact (conj right_coordinate left_coordinate).
Qed.

Theorem family_chi_supplied_coordinate_bridge_comparison_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma S star) ->
  derivable Sigma (j_tm Gamma t (mapT S X)) ->
  Forall (derivable Sigma) (families_ok Gamma [Fibration X variance side G]) ->
  derivable Sigma (j_tm Gamma family_chi_supplied_coordinate_bridge_comparison
    family_chi_supplied_coordinate_bridge_comparison_type).
Proof.
  intros registry X_type S_type t_type family.
  destruct (family_chi_left_restriction_and_coordinate_typed Sigma Gamma registry X_type S_type t_type family)
    as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & bridge & _).
  exact bridge.
Qed.
End Restriction.
