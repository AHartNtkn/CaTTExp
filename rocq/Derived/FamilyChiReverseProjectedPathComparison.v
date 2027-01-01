(* The two paths through the first pullback projection agree over the original comma object. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ContractionReflexivityTyping PullbackConeComparison PullbackEndpointProjectionPasting
  ResidualFormation ResultTypeFormation.
From CaTTExp.Derived Require Import ChiLeftInverse ChiConeStructures ChiPullbackSection FamilyChiReverseLeftWhiskeredReturn ChiPostMapTriple ChiReverseCompareImageRoutes ChiReverseForwardWhisker
  ChiReverseLeftWhiskeredReturn ChiReverseRightBoundary ChiReverseRightPosted FamilyChiReverseForwardWhisker
  FamilyChiReverseImageBoundaryReturn FamilyChiReverseImageInverse
  FamilyChiReversePostedLeftCoordinate FamilyChiReverseRightBoundary FamilyChiReverseRightPaths FamilyChiReverseRightPosted
  FamilyChiRestrictionReverse FamilyChiRestrictionSquareProjection FamilyChiTriangleCoordinates.
Import ListNotations.
Module Image := FamilyChiReverseImageBoundaryReturn.
Module Inverse := FamilyChiReverseImageInverse.
Module Forward := FamilyChiRestrictionSquareProjection.
Module Right := FamilyChiReverseRightPosted.
Module Pair := FamilyChiReversePostedLeftCoordinate.

Section PathComparison.
Context (variance : sign) (side : side) (S X t : tm) (G : list tm).
Local Abbreviation A := (FamilyChiTriangleCoordinates.A variance side S X t G).
Local Abbreviation W := (FamilyChiTriangleCoordinates.W variance side S X t G).
Local Abbreviation H := (FamilyChiTriangleCoordinates.H variance side S X t G).
Local Abbreviation H0 := (gen H 0).
Local Abbreviation V := (FamilyChiTriangleCoordinates.V variance side S X t G).
Local Abbreviation T := (FamilyChiTriangleCoordinates.T variance side X G).
Local Abbreviation h := (FamilyChiTriangleCoordinates.h variance side S X t G).
Local Abbreviation b := (FamilyChiTriangleCoordinates.backward variance side S X t G).
Local Abbreviation f := (FamilyChiTriangleCoordinates.forward variance side S X t G).
Local Abbreviation m := (FamilyChiReverseSecondProjection.family_chi_reverse_then_forward variance side S X t G).
Local Abbreviation Q := (FamilyChiTriangleCoordinates.Q variance side S X t G).
Local Abbreviation e := (gen Q 1).
Local Abbreviation q := (gen H 1).
Local Abbreviation j := (gen (FamilyChiTriangleCoordinates.J variance side S X t G) 1).
Local Abbreviation r := (FamilyChiTriangleCoordinates.restrict_right variance side S X t G).
Local Abbreviation pi := (Image.pi variance side X G).
Local Abbreviation R := (chosen_chi_right variance side X G).
Local Abbreviation chi := (FamilyChiTriangleCoordinates.restricted_chi variance side S X t G).
Local Abbreviation beta := (FamilyChiRestrictionCone.family_chi_restriction_projection variance side S X t G).
Local Abbreviation chi_beta := (FamilyChiTriangleCoordinates.chi_beta variance side S X t G).
Local Abbreviation b_beta := (FamilyChiTriangleCoordinates.reverse_beta variance side S X t G true).
Local Abbreviation a0 := (Image.x0 variance side S X t G).
Local Abbreviation a1 := (Image.x1 variance side S X t G).
Local Abbreviation a2 := (Image.x2 variance side S X t G).
Local Abbreviation a3 := (Image.x6 variance side S X t G).
Local Abbreviation a4 := (Image.x7 variance side S X t G).
Local Definition comma_start := thenm A V T (FamilyChiReverseRightPaths.composite_coord variance side S X t G) h.
Local Definition posted_comma :=
  PullbackEndpointProjectionPasting.post_path A V T h
    (FamilyChiReverseRightPaths.composite_coord variance side S X t G)
    (FamilyChiReverseRightPaths.first_coord variance side S X t G)
    (family_chi_reverse_right_comma_path variance side S X t G).
Local Definition first_bound := chi_reverse_right_boundary_at_composite A A H0 R V T m e r q h pi
  (FamilyChiReverseRightBoundary.beta variance side S X t G).
Local Definition prefix := chi_reverse_right_posted_prefix A W A H0 V T b f e q h.
Local Definition middle := chi_reverse_right_posted_middle A W A H0 V T b f e q h chi j
  (Right.target variance side S X t G) beta chi_beta b_beta.
Local Definition normalized_left := ChiReverseForwardWhisker.tail_left A W A T b f
  (Inverse.left_coordinate variance side S X t G) (Forward.endpoint variance side S X t G)
  (Pair.endpoint variance side S X t G) (Forward.family_chi_left_forward_coordinate_return variance side S X t G)
  (Pair.canonical_eta variance side S X t G).
Local Abbreviation right_at_m := (Image.p0 variance side S X t G).
Local Abbreviation coordinate_at_m := (Image.p1 variance side S X t G).
Local Abbreviation left_return := (Image.left_return variance side S X t G).
Local Abbreviation inverse_right := (Image.p7 variance side S X t G).
Local Abbreviation posted_image := (Image.source variance side S X t G).
Local Abbreviation image_boundary := (family_chi_reverse_image_boundary_route variance side S X t G).

Definition family_chi_reverse_projected_path_comparison_route :=
  ChiLeftInverse.chain_three_maps A T a0 comma_start a3 a4 first_bound posted_comma inverse_right.
Definition family_chi_reverse_projected_path_comparison_type :=
  eqq A T a0 a4 posted_image family_chi_reverse_projected_path_comparison_route.
Local Definition paste :=
  chi_reverse_compare_image A T a0 a1 a2 comma_start a3 a4 right_at_m coordinate_at_m left_return inverse_right
    first_bound posted_comma prefix normalized_left middle
    (family_chi_reverse_left_whiskered_return variance side S X t G)
    (family_chi_reverse_forward_whisker variance side S X t G)
    (family_chi_reverse_right_boundary variance side S X t G)
    (family_chi_reverse_right_posted variance side S X t G).
Definition family_chi_reverse_projected_path_comparison :=
  PullbackConeComparison.square_chain A T a0 a4 posted_image image_boundary family_chi_reverse_projected_path_comparison_route
    (family_chi_reverse_image_boundary variance side S X t G) paste.

Local Opaque thenm wh glue assoc3 postc cone_beta.
Theorem family_chi_reverse_projected_path_comparison_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma X star) -> derivable Sigma (j_tm Gamma S star) ->
  derivable Sigma (j_tm Gamma t (mapT S X)) ->
  Forall (derivable Sigma) (families_ok Gamma [Fibration X variance side G]) ->
  derivable Sigma (j_tm Gamma family_chi_reverse_projected_path_comparison family_chi_reverse_projected_path_comparison_type).
Proof.
  intros registry X_type S_type t_type family.
  pose proof (family_chi_reverse_image_boundary_typed variance side S X t G Sigma Gamma registry X_type S_type t_type family)
    as image.
  pose proof (family_chi_reverse_left_whiskered_return_typed variance side S X t G Sigma Gamma registry X_type S_type t_type family)
    as left_match.
  pose proof (family_chi_reverse_forward_whisker_typed variance side S X t G Sigma Gamma registry X_type S_type t_type family)
    as middle_match.
  pose proof (family_chi_reverse_right_boundary_typed variance side S X t G Sigma Gamma registry X_type S_type t_type family)
    as right_match.
  pose proof (family_chi_reverse_right_posted_typed variance side S X t G Sigma Gamma registry X_type S_type t_type family)
    as comma_match.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry image)) as image_formed.
  destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ image_formed) as (image_path & image_type & source_type & _).
  destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ image_path) as (image_map & a0_type & a4_type & _).
  destruct (Logic.proj1 (maps_formation_iff Sigma Gamma [A] T) image_map) as (_ & T_type & carriers).
  pose proof (Forall_inv carriers) as A_type.
  destruct (Pair.pair_edges Sigma Gamma A T _ _ _ _ _ source_type) as (_ & a3_type & _ & triple_type & inverse_type).
  destruct (ChiPostMapTriple.triple_inputs Sigma Gamma false A T a0 a1 a2 a3 right_at_m coordinate_at_m left_return
    triple_type) as (_ & a1_type & a2_type & _ & right_type & coord_type & left_type).
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry left_match)) as left_formed.
  destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ left_formed) as (_ & _ & normalized_left_type & _).
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry middle_match)) as middle_formed.
  destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ middle_formed) as (_ & _ & middle_type & _).
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry right_match)) as right_formed.
  destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ right_formed) as (_ & _ & bound_path & _).
  destruct (Pair.pair_edges Sigma Gamma A T a0 comma_start a1 first_bound prefix bound_path)
    as (_ & comma_start_type & _ & bound_type & prefix_type).
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry comma_match)) as comma_formed.
  destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ comma_formed) as (_ & comma_type & _ & _).
  pose proof (chi_reverse_compare_image_typed Sigma Gamma A T a0 a1 a2 comma_start a3 a4 right_at_m coordinate_at_m left_return
    inverse_right first_bound posted_comma prefix normalized_left middle _ _ _ _
    A_type T_type a0_type a1_type a2_type comma_start_type a3_type a4_type right_type coord_type left_type inverse_type
    bound_type comma_type prefix_type normalized_left_type middle_type left_match middle_match right_match comma_match) as compared.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry compared)) as compared_formed.
  destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ compared_formed) as (_ & _ & compared_route & _).
  exact (PullbackConeComparison.square_chain_typed Sigma Gamma A T a0 a4 posted_image image_boundary
    family_chi_reverse_projected_path_comparison_route _ _ A_type T_type a0_type a4_type image_type source_type compared_route
    image compared).
Qed.
End PathComparison.
