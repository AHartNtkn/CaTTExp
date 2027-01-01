(* Compare the unrestriction of both first-projection maps in the reverse triangle. *)
From Stdlib Require Import Lia.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ContractionReflexivityTyping CylinderEvaluationPostcomposition FamilyPullbackCommaTyping
  FibrationCommaFormation FibrationPremiseTyping
  PullbackEndpointProjectionPasting ResidualFormation ResultTypeFormation UnaryArrowTransport.
From CaTTExp.Derived Require Import ChiConeStructures ChiPostMapTriple ChiPullbackSection ChiReverseCoordinateTransport ChiRightCoordinatePathTransport ChiRightUnrestrictionOfMap
  ChiRightUnrestrictionPathCongruence FamilyChiReverseImageBoundaryReturn
  FamilyChiReverseImageInverse FamilyChiReversePostedImage FamilyChiReverseProjectedPathComparison FamilyChiReverseRightPaths FamilyChiTriangleCoordinates.
Import ListNotations.
Module Paths := FamilyChiReverseRightPaths.
Module Projected := FamilyChiReverseProjectedPathComparison.
Module Image := FamilyChiReverseImageBoundaryReturn.

Section Comparison.
Context (variance : sign) (side : side) (S X t : tm) (G : list tm).
Local Abbreviation E := (part_of G 0).
Local Abbreviation p := (part_of G 1).
Local Abbreviation u' := (part_of G 2).
Local Abbreviation ell := (part_of G 4).
Local Abbreviation u := (FamilyChiTriangleCoordinates.u variance side X G).
Local Abbreviation A := (FamilyChiTriangleCoordinates.A variance side S X t G).
Local Abbreviation V := (FamilyChiTriangleCoordinates.V variance side S X t G).
Local Abbreviation T := (FamilyChiTriangleCoordinates.T variance side X G).
Local Abbreviation h := (FamilyChiTriangleCoordinates.h variance side S X t G).
Local Abbreviation H := (gen (FamilyChiTriangleCoordinates.H variance side S X t G) 0).
Local Abbreviation t0 := (Paths.composite_coord variance side S X t G).
Local Abbreviation t1 := (Paths.first_coord variance side S X t G).
Local Abbreviation j0 := (Paths.image_composite variance side S X t G).
Local Abbreviation j1 := (Paths.left_image variance side S X t G).
Local Definition c0 := reverse_map_equality A T (Image.x0 variance side S X t G)
  (Projected.comma_start variance side S X t G) (Projected.first_bound variance side S X t G).
Local Abbreviation c1 := (Image.p7 variance side S X t G).
Local Abbreviation build := (right_unrestriction_of_map variance side E X p T u u' ell V h A).

Definition family_chi_reverse_coordinate_transport :=
  chi_reverse_coordinate_transport A T
    (Image.x0 variance side S X t G) (Projected.comma_start variance side S X t G)
    (Image.x6 variance side S X t G) (Image.x7 variance side S X t G)
    (Projected.first_bound variance side S X t G) (Projected.posted_comma variance side S X t G)
    (Image.source variance side S X t G)
    (Image.p7 variance side S X t G)
    (family_chi_reverse_projected_path_comparison variance side S X t G).
Definition family_chi_reverse_coordinate_transport_type :=
  chi_reverse_coordinate_transport_type A T
    (Image.x0 variance side S X t G) (Projected.comma_start variance side S X t G)
    (Image.x6 variance side S X t G) (Image.x7 variance side S X t G)
    (Projected.first_bound variance side S X t G) (Projected.posted_comma variance side S X t G)
    (Image.source variance side S X t G) (Image.p7 variance side S X t G).

Definition family_chi_reverse_unrestriction_comparison :=
  right_unrestriction_path_congruence variance side E X p T u u' ell V h A t0 j0 c0 t1 j1
    (family_chi_reverse_right_comma_path variance side S X t G)
    (family_chi_reverse_right_image_path variance side S X t G) c1
    (family_chi_reverse_coordinate_transport).
Definition family_chi_reverse_unrestriction_comparison_type := eqm A H (build t0 j0 c0) (build t1 j1 c1).

Local Opaque thenm reverse_map_equality right_unrestriction_of_map.
Local Lemma transported_coordinate_shape :
  let R := Rsg variance side E X p T u u' ell in
  let p1 := gen R 1 in
  let mid := move_right_coordinate_left A V T h t0 t1 (thenm A (gen R 0) T j0 p1) c0
    (family_chi_reverse_right_comma_path variance side S X t G) in
  family_chi_reverse_coordinate_transport_type =
  eqq A T (thenm A V T t1 h) (thenm A (gen R 0) T j1 p1)
    (move_right_coordinate_right A (gen R 0) T p1 j0 j1 (thenm A V T t1 h) mid
      (family_chi_reverse_right_image_path variance side S X t G)) c1.
Proof.
  cbv beta iota zeta delta [family_chi_reverse_coordinate_transport_type chi_reverse_coordinate_transport_type
    chi_reverse_transport_coordinate move_right_coordinate_left move_right_coordinate_right c0
    Image.x0 Image.x6 Image.x7 Image.source Image.pi Projected.comma_start Projected.posted_comma
    FamilyChiReversePostedImage.image FamilyChiReversePostedImage.post
    FamilyChiReverseImageInverse.right_coordinate Paths.first_coord ChiPullbackSection.chosen_chi_right
    ChiPullbackSection.E ChiPullbackSection.p ChiPullbackSection.a ChiPullbackSection.ell ChiPullbackSection.T
    ChiPullbackSection.u].
  reflexivity.
Qed.

Local Lemma reverse_coordinate_data_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma X star) -> derivable Sigma (j_tm Gamma S star) ->
  derivable Sigma (j_tm Gamma t (mapT S X)) ->
  Forall (derivable Sigma) (families_ok Gamma [Fibration X variance side G]) ->
  derivable Sigma (j_tm Gamma family_chi_reverse_coordinate_transport family_chi_reverse_coordinate_transport_type) /\
  derivable Sigma (j_tm Gamma c0
    (eqm A T (Projected.comma_start variance side S X t G) (Image.x0 variance side S X t G))).
Proof.
  intros registry X_type S_type t_type family.
  pose proof (family_chi_reverse_projected_path_comparison_typed variance side S X t G Sigma Gamma
    registry X_type S_type t_type family) as compared.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry compared)) as formed.
  destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ formed) as (path & image & route & _).
  destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ path) as (maps & _).
  destruct (Logic.proj1 (maps_formation_iff Sigma Gamma [A] T) maps) as (_ & T_type & carriers).
  destruct (ChiPostMapTriple.triple_inputs Sigma Gamma false A T _ _ _ _ _ _ _ route)
    as (a_type & b_type & c_type & d_type & left & comma & right).
  pose proof (Forall_inv carriers) as A_type.
  split.
  - exact (chi_reverse_coordinate_transport_typed Sigma Gamma A T _ _ _ _ _ _ _ _ _
      A_type T_type a_type b_type c_type d_type left comma image right compared).
  - exact (reverse_map_equality_typed Sigma Gamma A T _ _ _ A_type T_type a_type b_type left).
Qed.

Theorem family_chi_reverse_coordinate_transport_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma X star) -> derivable Sigma (j_tm Gamma S star) ->
  derivable Sigma (j_tm Gamma t (mapT S X)) ->
  Forall (derivable Sigma) (families_ok Gamma [Fibration X variance side G]) ->
  derivable Sigma (j_tm Gamma family_chi_reverse_coordinate_transport family_chi_reverse_coordinate_transport_type).
Proof.
  intros registry X_type S_type t_type family.
  exact (Logic.proj1 (reverse_coordinate_data_typed Sigma Gamma registry X_type S_type t_type family)).
Qed.

Theorem family_chi_reverse_unrestriction_comparison_typed Sigma Gamma :
  definitions_ok Sigma -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma S star) -> derivable Sigma (j_tm Gamma t (mapT S X)) ->
  Forall (derivable Sigma) (families_ok Gamma [Fibration X variance side G]) ->
  derivable Sigma (j_tm Gamma family_chi_reverse_unrestriction_comparison
    family_chi_reverse_unrestriction_comparison_type).
Proof.
  intros registry X_type S_type t_type family.
  pose proof (fun i => fibration_part_typed Sigma Gamma X variance side G i family) as field.
  pose proof (field 0 ltac:(cbv; lia)) as E_type.
  pose proof (field 1 ltac:(cbv; lia)) as p_type.
  pose proof (field 2 ltac:(cbv; lia)) as u'_type.
  pose proof (field 4 ltac:(cbv; lia)) as ell_type.
  destruct (fibration_comma_typed Sigma Gamma variance side E X p registry E_type X_type p_type)
    as (T_type & u_type & _ & _).
  destruct (family_pullback_comma_typed Sigma Gamma variance side E S X p t registry
    E_type S_type X_type p_type t_type) as (V_type & _ & _ & _ & h_type & _).
  destruct (family_chi_reverse_right_paths_typed variance side S X t G Sigma Gamma registry X_type S_type t_type family)
    as (comma_path & image_path).
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry comma_path)) as comma_formed.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry image_path)) as image_formed.
  destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ comma_formed) as (A_map & t0_type & _).
  destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ image_formed) as (_ & j0_type & _).
  destruct (Logic.proj1 (maps_formation_iff Sigma Gamma [A] V) A_map) as (_ & _ & As).
  pose proof (Forall_inv As) as A_type.
  destruct (reverse_coordinate_data_typed Sigma Gamma registry X_type S_type t_type family)
    as (coordinate & c0_type).
  rewrite transported_coordinate_shape in coordinate.
  unfold family_chi_reverse_unrestriction_comparison, family_chi_reverse_unrestriction_comparison_type.
  exact (right_unrestriction_path_congruence_typed variance side E X p T u u' ell V h A t0 j0 c0
    t1 j1 _ _ c1 _ Sigma Gamma registry E_type X_type p_type T_type u_type u'_type ell_type
    V_type A_type h_type t0_type j0_type c0_type comma_path image_path coordinate).
Qed.
End Comparison.
