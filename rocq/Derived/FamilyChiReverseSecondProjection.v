(* The reverse-then-forward χ composite has the original left projection. *)
From Stdlib Require Import Lia.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ContractionReflexivityTyping FamilyPullbackCommaTyping FibrationCommaFormation FibrationPremiseTyping
  FibrationUnaryWhiskering LiftCarrierFormation ProductProjectionTyping PullbackLiftTotalArrow ResultTypeFormation
  SelfPullCellCoherences SelfPullSupportingCoherences TermFormation UnaryArrowTransport UnaryMapEquations.
From CaTTExp.Derived Require Import ChiCommaProjectionCompatibility ChiCommaMorphismEndpoints ChiCommaReturn ChiForwardNaturality ChiLeftInverse ChiLeftRestriction ChiLeftRestrictionNaturality ChiRestrictionEquation ChiReverseLeftArrow ChiRightKNormalization FamilyChiTriangleCoordinates FibrationCommaTyping.
From CaTTExp.Derived Require Import ChiCommaProjectionTerm FamilyChiRestrictionCones FamilyChiTriangleArrows.
Import ChiCommaProjectionReadout FamilyChiRestrictionCone FamilyChiRestrictionReverse FamilyChiTriangleArrow.
Import ListNotations.

Section SecondProjection.
Context (variance : sign) (side : side) (S X t : tm) (G : list tm).
Local Abbreviation E := (part_of G 0).
Local Abbreviation p := (part_of G 1).
Local Abbreviation a := (part_of G 2).
Local Abbreviation T := (FamilyChiTriangleCoordinates.T variance side X G).
Local Abbreviation V := (FamilyChiTriangleCoordinates.V variance side S X t G).
Local Abbreviation h := (FamilyChiTriangleCoordinates.h variance side S X t G).
Local Abbreviation L := (FamilyChiTriangleCoordinates.L variance side X G).
Local Abbreviation U := (gen L 0).
Local Abbreviation J := (FamilyChiTriangleCoordinates.J variance side S X t G).
Local Abbreviation W := (gen J 0).
Local Abbreviation A := (FamilyChiTriangleCoordinates.A variance side S X t G).
Local Abbreviation Q := (FamilyChiTriangleCoordinates.Q variance side S X t G).
Local Abbreviation f := (FamilyChiTriangleCoordinates.forward variance side S X t G).
Local Abbreviation b := (FamilyChiTriangleCoordinates.backward variance side S X t G).
Local Abbreviation r := (FamilyChiTriangleCoordinates.restrict_left variance side S X t G).
Local Abbreviation t_R := (FamilyChiTriangleCoordinates.reverse_t variance side S X t G).
Local Abbreviation z := (FamilyChiTriangleCoordinates.reverse_z variance side S X t G).
Local Abbreviation w := (FamilyChiTriangleCoordinates.reverse_w variance side S X t G).
Local Abbreviation d := (gen Q 2).
Local Abbreviation loc := (FamilyChiRestrictionReverse.t_T variance side S X t G).
Local Abbreviation rs := (FamilyChiRestrictionReverse.restricted_start variance side S X t G).
Local Abbreviation ns := (FamilyChiRestrictionReverse.nested_start variance side S X t G).
Local Abbreviation w_d := (FamilyChiRestrictionReverse.original_arrow variance side S X t G).
Local Abbreviation coord := (family_chi_coordinate_comparison variance side S X t G).
Local Definition point_coordinate := thenm A V T t_R h.
Local Definition restored_arrow := restrict_m variance side E T a V h A t_R z w.
Local Definition point_lift := chi_left_restricted_lift variance side E T a V h A t_R z w.
Local Definition beta_point := reverse_map_equality A T point_coordinate loc coord.
Local Definition beta_total := reflT (mapT A E) z.
Local Definition reassociate_source := assoc3 A V T E t_R h a.
Local Definition reassociate_old := assoc3 A U T E d (gen L 1) a.
Local Definition point_arrow_comparison :=
  chi_reverse_left_arrow variance side A T E a point_coordinate loc rs ns z coord reassociate_source reassociate_old w_d.
Local Definition point_comparison :=
  chi_comma_cone_to_map variance side T E a A point_coordinate z restored_arrow d beta_point beta_total point_arrow_comparison.
Local Definition left_composite := family_chi_reverse_through_left variance side S X t G.

Definition family_chi_reverse_then_forward := thenm A W A b f.
Definition family_chi_reverse_second_projection :=
  chain_three_maps A U (thenm A A U family_chi_reverse_then_forward d) (thenm A W U b (thenm W A U f d))
    left_composite d
    (assoc3 A W A U b f d)
    (wh A W U b (thenm W A U f d) r (family_chi_restriction_second_projection variance side S X t G))
    (ChiRightKNormalization.pair_map_comparison A U left_composite point_lift d
      (chi_left_restriction_naturality variance side E T a V h A t_R z w) point_comparison).

Local Opaque thenm assoc3 wh postc glue cone_beta.

Local Lemma reverse_source_shape :
  FamilyChiRestrictionReverse.source_path variance side S X t G =
    ChiReverseLeftArrow.first A T E a point_coordinate loc rs ns coord reassociate_source reassociate_old.
Proof.
  unfold FamilyChiRestrictionReverse.source_path, FamilyChiRestrictionReverse.start_path, FamilyChiRestrictionReverse.end_path,
    FamilyChiRestrictionReverse.original_start, FamilyChiRestrictionReverse.through_T, ChiReverseLeftArrow.first,
    ChiReverseLeftArrow.reverse_source, ChiReverseLeftArrow.right.
  reflexivity.
Qed.

Local Lemma reverse_arrow_shape :
  w = ChiReverseLeftArrow.partial variance side A T E a point_coordinate loc rs ns z
    coord reassociate_source reassociate_old w_d.
Proof.
  unfold FamilyChiTriangleCoordinates.reverse_w, FamilyChiRestrictionReverse.restricted_arrow,
    ChiReverseLeftArrow.partial, ChiReverseLeftArrow.r.
  now rewrite reverse_source_shape.
Qed.

Local Lemma restored_arrow_shape :
  restored_arrow = ChiReverseLeftArrow.restored variance side A T E a point_coordinate loc rs ns z
    coord reassociate_source reassociate_old w_d.
Proof.
  unfold restored_arrow, restrict_m, ChiRestrictionEquation.source, ChiRestrictionEquation.target,
    ChiRestrictionEquation.restrict, ChiRestrictionEquation.tt_, ChiRestrictionEquation.reassociate,
    ChiReverseLeftArrow.restored, ChiReverseLeftArrow.src, ChiReverseLeftArrow.left, ChiReverseLeftArrow.r.
  now rewrite reverse_arrow_shape.
Qed.

Local Lemma point_arrow_type :
  ChiCommaReturn.directed_cone_type variance side T E a A point_coordinate z restored_arrow d beta_point beta_total =
  chi_reverse_left_arrow_type variance side A T E a point_coordinate loc rs ns z coord reassociate_source reassociate_old w_d.
Proof.
  rewrite restored_arrow_shape.
  unfold chi_reverse_left_arrow_type, ChiCommaReturn.directed_cone_type, ChiCommaReturn.restricted_arrow,
    ChiCommaReturn.start, ChiCommaReturn.finish, ChiCommaReturn.new_source, ChiCommaReturn.source_of_generator,
    ChiCommaReturn.new_target, ChiCommaReturn.old_source, chi_comma_source_back, ChiReverseLeftArrow.direct,
    ChiReverseLeftArrow.src, ChiReverseLeftArrow.point, ChiReverseLeftArrow.reversed_r, ChiReverseLeftArrow.r,
    ChiReverseLeftArrow.point_source, ChiReverseLeftArrow.left, ChiReverseLeftArrow.right.
  unfold beta_point, beta_total, FamilyChiTriangleCoordinates.reverse_z,
    FamilyChiRestrictionReverse.z, FamilyChiRestrictionReverse.t_T, FamilyChiRestrictionReverse.nested_start,
    FamilyChiRestrictionReverse.original_arrow, FamilyChiRestrictionReverse.L0, FamilyChiRestrictionReverse.d,
    FamilyChiRestrictionReverse.W, FamilyChiRestrictionReverse.L, FamilyChiRestrictionReverse.Q,
    FamilyChiRestrictionReverse.T, FamilyChiRestrictionReverse.E, FamilyChiRestrictionReverse.p,
    FamilyChiRestrictionReverse.a, FamilyChiTriangleCoordinates.L, FamilyChiTriangleCoordinates.A,
    FamilyChiTriangleCoordinates.Q, FamilyChiTriangleCoordinates.T, FamilyChiTriangleCoordinates.E,
    FamilyChiTriangleCoordinates.p, FamilyChiTriangleCoordinates.a.
  reflexivity.
Qed.

Definition reverse_point_projection :=
  chi_comma_first_projection variance side T E a A point_coordinate z restored_arrow d
    beta_point beta_total point_arrow_comparison.

Definition reverse_point_projection_type :=
  comma_first_projection_type variance side T E a A point_coordinate z restored_arrow d
    beta_point beta_total point_arrow_comparison.

Theorem family_chi_reverse_projections_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma S star) ->
  derivable Sigma (j_tm Gamma t (mapT S X)) ->
  Forall (derivable Sigma) (families_ok Gamma [Fibration X variance side G]) ->
  derivable Sigma (j_tm Gamma family_chi_reverse_second_projection
    (eqm A U (thenm A A U family_chi_reverse_then_forward d) d)) /\
  derivable Sigma (j_tm Gamma reverse_point_projection reverse_point_projection_type).
Proof.
  intros registry X_type S_type t_type family.
  pose proof (fun i => fibration_part_typed Sigma Gamma X variance side G i family) as parts.
  pose proof (parts 0 ltac:(cbv; lia)) as E_type.
  pose proof (parts 1 ltac:(cbv; lia)) as p_type.
  pose proof (parts 2 ltac:(cbv; lia)) as a_type.
  destruct (fibration_comma_typed Sigma Gamma variance side E X p registry E_type X_type p_type) as (T_type & _).
  destruct (family_pullback_comma_typed Sigma Gamma variance side E S X p t registry
    E_type S_type X_type p_type t_type) as (V_type & _ & _ & _ & h_type & _).
  destruct (FamilyChiTriangleArrow.triangle_inputs_typed variance side S X t G Sigma Gamma registry X_type S_type t_type family)
    as (_ & _ & W_type & A_type & endpoint_type & _ & _ & _ & f_type & b_type).
  destruct (family_chi_restriction_reverse_input_typed variance side S X t G Sigma Gamma registry X_type S_type t_type family)
    as [U_type d_type old_source_type z_L_type w_L_type reverse_source_type].
  destruct (family_chi_restriction_reverse_typed variance side S X t G Sigma Gamma registry X_type S_type t_type family)
    as (coordinate_type & _).
  pose proof b_type as lift.
  change (derivable Sigma (j_tm Gamma (lft J [w; z; t_R; A] 0) (mapT A W))) in lift.
  apply term_derivation_iff in lift as (ps & row & premises).
  destruct (lift_rule_inputs _ _ _ _ _ _ _ row premises) as (_ & _ & _ & fields).
  destruct (read_left_cone Sigma Gamma variance side E V (FamilyChiTriangleCoordinates.endpoint variance side S X t G)
    A t_R z w fields) as (_ & t_R_type & z_type & w_type).
  destruct (lax_comma_generators_typed Sigma Gamma variance side T E a registry T_type E_type a_type)
    as (_ & t_L_type & _ & _).
  pose proof (chi_left_restriction_naturality_typed Sigma Gamma variance side E T a V h A t_R z w registry
    E_type T_type a_type V_type h_type fields) as natural.
  pose proof (thenm_typed Sigma Gamma A V T t_R h A_type V_type T_type t_R_type h_type) as point_coordinate_type.
  pose proof (thenm_typed Sigma Gamma A U T d (gen L 1) A_type U_type T_type d_type t_L_type) as loc_type.
  pose proof (thenm_typed Sigma Gamma A V E t_R (FamilyChiTriangleCoordinates.endpoint variance side S X t G)
    A_type V_type E_type t_R_type endpoint_type) as rs_type.
  pose proof (thenm_typed Sigma Gamma A U E d (thenm U T E (gen L 1) a) A_type U_type E_type d_type old_source_type) as ns_type.
  pose proof (thenm_typed Sigma Gamma A T E point_coordinate a A_type T_type E_type point_coordinate_type a_type)
    as point_source_type.
  pose proof (assoc3_typed Sigma Gamma A V T E t_R h a A_type V_type T_type E_type t_R_type h_type a_type) as src_assoc.
  pose proof (assoc3_typed Sigma Gamma A U T E d (gen L 1) a A_type U_type T_type E_type d_type t_L_type a_type) as old_assoc.
  pose proof (unary_map_refl_typed Sigma Gamma A E z A_type E_type z_type) as total_beta_type.
  pose proof (pre_lift_cell_typed Sigma Gamma variance side A U E d (thenm U T E (gen L 1) a) (gen L 2) (gen L 3)
    registry A_type U_type E_type d_type old_source_type z_L_type w_L_type) as w_d_type.
  pose proof (PullbackLiftTotalArrow.move_lift_leg_typed Sigma Gamma variance side A E rs z (thenm A T E point_coordinate a)
    z reassociate_source beta_total w A_type E_type rs_type z_type point_source_type z_type src_assoc total_beta_type w_type)
    as restored_type.
  pose proof (chi_reverse_left_arrow_typed variance side A T E a point_coordinate loc rs ns z
    coord reassociate_source reassociate_old w_d Sigma Gamma registry A_type T_type E_type a_type
    point_coordinate_type loc_type rs_type ns_type z_type coordinate_type src_assoc old_assoc reverse_source_type w_d_type)
    as arrow_agreement.
  rewrite <- point_arrow_type in arrow_agreement.
  pose proof (reverse_map_equality_typed Sigma Gamma A T point_coordinate loc coord A_type T_type
    point_coordinate_type loc_type coordinate_type) as point_beta_type.
  pose proof (chi_comma_cone_to_map_typed variance side T E a A point_coordinate z restored_arrow d
    beta_point beta_total point_arrow_comparison Sigma Gamma registry T_type E_type a_type A_type point_coordinate_type
    z_type restored_type d_type point_beta_type total_beta_type arrow_agreement) as from_point.
  split; [|exact (chi_comma_first_projection_typed variance side T E a A point_coordinate z restored_arrow d
    beta_point beta_total point_arrow_comparison Sigma Gamma registry T_type E_type a_type A_type point_coordinate_type
    z_type restored_type d_type point_beta_type total_beta_type arrow_agreement)].
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry natural)) as natural_formed.
  destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ natural_formed) as (_ & left_type & point_type & _).
  pose proof (ChiRightKNormalization.pair_map_comparison_typed Sigma Gamma A U left_composite point_lift d _ _
    A_type U_type left_type point_type d_type natural from_point) as reverse_left.
  destruct (family_chi_restriction_cone_typed variance side S X t G Sigma Gamma
    registry X_type S_type t_type family) as (_ & _ & second_projection).
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry second_projection)) as projection_formed.
  destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ projection_formed) as (_ & through_forward_type & r_type & _).
  pose proof (thenm_typed Sigma Gamma A W A b f A_type W_type A_type b_type f_type) as composite_type.
  pose proof (thenm_typed Sigma Gamma A A U family_chi_reverse_then_forward d A_type A_type U_type composite_type d_type) as path_start_type.
  pose proof (thenm_typed Sigma Gamma A W U b (thenm W A U f d) A_type W_type U_type b_type through_forward_type) as path_middle_type.
  pose proof (assoc3_typed Sigma Gamma A W A U b f d A_type W_type A_type U_type b_type f_type d_type) as first_edge.
  pose proof (wh_typed Sigma Gamma A W U b (thenm W A U f d) r _
    registry A_type W_type U_type b_type through_forward_type r_type second_projection) as second_edge.
  exact (chain_three_maps_typed Sigma Gamma A U (thenm A A U family_chi_reverse_then_forward d)
    (thenm A W U b (thenm W A U f d)) left_composite d _ _ _ A_type U_type
    path_start_type path_middle_type left_type d_type first_edge second_edge reverse_left).
Qed.
Theorem family_chi_reverse_second_projection_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma S star) ->
  derivable Sigma (j_tm Gamma t (mapT S X)) ->
  Forall (derivable Sigma) (families_ok Gamma [Fibration X variance side G]) ->
  derivable Sigma (j_tm Gamma family_chi_reverse_second_projection
    (eqm A U (thenm A A U family_chi_reverse_then_forward d) d)).
Proof.
  intros registry X_type S_type t_type family.
  exact (Logic.proj1 (family_chi_reverse_projections_typed Sigma Gamma registry X_type S_type t_type family)).
Qed.
End SecondProjection.
