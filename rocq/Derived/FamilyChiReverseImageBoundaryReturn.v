(* Cancel the original left boundary in the complete projected image of the reverse composite. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ContractionReflexivityTyping PullbackConeComparison ResidualFormation
  ResultTypeFormation UnaryArrowTransport.
From CaTTExp.Derived Require Import ChiConeStructures ChiPullbackSection ChiForwardCoordinateReturn ChiLeftInverse ChiPostMapTriple ChiProjectedPullbackReturn ChiReverseImageBoundaryReturn FamilyChiReverseRightPaths FamilyChiReverseSecondProjection FamilyChiTriangleCoordinates.
From CaTTExp.Derived Require Import FamilyChiReverseImageRoutes FamilyChiRestrictionCones FamilyChiReverseLeftPosting.
Import FamilyChiReverseImageInverse FamilyChiReversePostedImage FamilyChiRestrictionReverse FamilyChiReversePostedLeftCoordinate.
Import ListNotations.
Module Image := FamilyChiReversePostedImage.
Module Bound := FamilyChiReverseImageInverse.

Section Return.
Context (variance : sign) (side : side) (S X t : tm) (G : list tm).
Local Abbreviation A := (FamilyChiTriangleCoordinates.A variance side S X t G).
Local Abbreviation T := (FamilyChiTriangleCoordinates.T variance side X G).
Local Abbreviation V := (FamilyChiTriangleCoordinates.V variance side S X t G).
Local Abbreviation h := (FamilyChiTriangleCoordinates.h variance side S X t G).
Local Abbreviation Q := (FamilyChiTriangleCoordinates.Q variance side S X t G).
Local Abbreviation H := (FamilyChiTriangleCoordinates.H variance side S X t G).
Local Abbreviation H0 := (gen H 0).
Local Abbreviation L := (FamilyChiTriangleCoordinates.L variance side X G).
Local Abbreviation L0 := (gen L 0).
Local Abbreviation R := (chosen_chi_right variance side X G).
Local Abbreviation q := (gen H 1).
Local Abbreviation j := (gen L 1).
Local Abbreviation e := (gen Q 1).
Local Abbreviation d := (gen Q 2).
Local Abbreviation r := (FamilyChiTriangleCoordinates.restrict_right variance side S X t G).
Local Abbreviation chi := (FamilyChiTriangleCoordinates.old_chi variance side X G).
Local Abbreviation m := (family_chi_reverse_then_forward variance side S X t G).
Local Abbreviation beta_d := (family_chi_reverse_second_projection variance side S X t G).
Local Abbreviation beta_q := (Image.beta_q variance side S X t G).
Local Abbreviation beta_l := (Image.beta_l variance side X G).
Local Definition pi := gen (Rsg variance side (part_of G 0) X (part_of G 1) T (FamilyChiTriangleCoordinates.u variance side X G) (part_of G 2) (part_of G 4)) 1.
Local Abbreviation project := (Image.image variance side S X t G).
Local Abbreviation post := (Image.post variance side S X t G).
Local Definition x0 := project (FamilyChiReverseRightPaths.image_composite variance side S X t G).
Local Definition x1 := thenm A A T m (Bound.right_coordinate variance side S X t G).
Local Definition x2 := thenm A A T m (Bound.left_coordinate variance side S X t G).
Local Definition xd := project (FamilyChiReverseRightPaths.image_through_d variance side S X t G).
Local Definition x3 := project (FamilyChiReverseRightPaths.right_image variance side S X t G).
Local Definition x4 := thenm A L0 T d (thenm L0 R T chi pi).
Local Definition x5 := Bound.left_coordinate variance side S X t G.
Local Definition x6 := Bound.right_coordinate variance side S X t G.
Local Definition x7 := project (FamilyChiReverseRightPaths.left_image variance side S X t G).
Local Definition p0 := chi_projected_right_return A A H0 R V T m e r q h pi beta_q.
Local Definition p1 := wh A A T m x6 x5 (family_chi_coordinate_comparison variance side S X t G).
Local Definition p2 := chi_projected_left_return A A L0 R T m d chi j pi beta_l.
Local Definition p3 := post (FamilyChiReverseRightPaths.image_through_d variance side S X t G)
  (FamilyChiReverseRightPaths.right_image variance side S X t G) (Image.second variance side S X t G).
Local Definition p4 := assoc3 A L0 R T d chi pi.
Local Definition p5 := wh A L0 T d (thenm L0 R T chi pi) j beta_l.
Local Definition p6 := Bound.coordinate_back variance side S X t G.
Local Definition p7 := reverse_map_equality A T x7 x6 (Bound.left_boundary variance side S X t G).
Local Definition left_return :=
  chi_left_forward_coordinate_return A A L0 T m d j x6 d beta_d p6.
Local Definition old_inverse := post (FamilyChiReverseRightPaths.right_image variance side S X t G)
  (FamilyChiReverseRightPaths.left_image variance side S X t G) (Image.inverse variance side S X t G).
Local Definition source := post (FamilyChiReverseRightPaths.image_composite variance side S X t G)
  (FamilyChiReverseRightPaths.left_image variance side S X t G)
  (family_chi_reverse_right_image_path variance side S X t G).
Local Definition canonical := Image.canonical_route variance side S X t G.
Definition family_chi_reverse_image_boundary_route :=
  chi_reverse_image_boundary_return_target A T x0 x1 x2 x6 x7 p0 p1 p7 left_return.
Definition family_chi_reverse_image_boundary_type :=
  eqq A T x0 x7 source family_chi_reverse_image_boundary_route.
Definition family_chi_reverse_image_boundary :=
  PullbackConeComparison.square_chain A T x0 x7 source canonical family_chi_reverse_image_boundary_route
    (family_chi_reverse_projected_image variance side S X t G)
    (chi_reverse_image_boundary_return A T x0 x1 x2 xd x3 x4 x5 x6 x7
      p0 p1 p2 p3 p4 p5 p6 p7 left_return old_inverse
      (family_chi_reverse_image_inverse variance side S X t G)
      (family_chi_reverse_image_left_return variance side S X t G)).

Local Opaque thenm wh glue assoc3 postc cone_beta.
Theorem family_chi_reverse_image_boundary_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma X star) -> derivable Sigma (j_tm Gamma S star) ->
  derivable Sigma (j_tm Gamma t (mapT S X)) ->
  Forall (derivable Sigma) (families_ok Gamma [Fibration X variance side G]) ->
  derivable Sigma (j_tm Gamma family_chi_reverse_image_boundary family_chi_reverse_image_boundary_type).
Proof.
  intros registry X_type S_type t_type family.
  pose proof (family_chi_reverse_projected_image_typed variance side S X t G Sigma Gamma registry X_type S_type t_type family)
    as projected.
  destruct (family_chi_reverse_image_endpoints_typed variance side S X t G Sigma Gamma registry X_type S_type t_type family)
    as (inverse & returned).
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry projected)) as projected_formed.
  destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ projected_formed) as (path_formed & source_type & canonical_type & _).
  destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ path_formed) as (map_formed & x0_type & x7_type & _).
  destruct (Logic.proj1 (maps_formation_iff Sigma Gamma [A] T) map_formed) as (_ & T_type & carriers).
  pose proof (Forall_inv carriers) as A_type.
  destruct (ChiPostMapTriple.triple_inputs Sigma Gamma false A T x0 xd x3 x7 _ p3 old_inverse canonical_type)
    as (_ & _ & _ & _ & first & _ & _).
  destruct (ChiPostMapTriple.triple_inputs Sigma Gamma true A T x0 x1 x2 xd p0 p1 p2 first)
    as (_ & x1_type & x2_type & _ & p0_type & p1_type & p2_type).
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry inverse)) as inverse_formed.
  destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ inverse_formed) as (_ & _ & restored & _).
  destruct (ChiPostMapTriple.triple_inputs Sigma Gamma false A T x3 x5 x6 x7 _ p6 p7 restored)
    as (_ & x5_type & x6_type & _ & right_boundary & p6_type & p7_type).
  destruct (FamilyChiReversePostedLeftCoordinate.pair_edges Sigma Gamma A T x3 x4 x5 p4 p5 right_boundary)
    as (_ & x4_type & _ & p4_type & p5_type).
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry returned)) as return_formed.
  destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ return_formed) as (_ & _ & left_face & _).
  destruct (FamilyChiReversePostedLeftCoordinate.pair_edges Sigma Gamma A T xd x2 x6 p2 left_return left_face)
    as (_ & _ & _ & _ & left_return_type).
  pose proof (chi_reverse_image_boundary_return_typed A T x0 x1 x2 xd x3 x4 x5 x6 x7
    p0 p1 p2 p3 p4 p5 p6 p7 left_return old_inverse _ _ Sigma Gamma registry A_type T_type
    x1_type x2_type x4_type x5_type x6_type p0_type p1_type p2_type p4_type p5_type p6_type p7_type
    left_return_type canonical_type inverse returned) as combined.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry combined)) as combined_formed.
  destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ combined_formed) as (_ & _ & route_type & _).
  exact (PullbackConeComparison.square_chain_typed Sigma Gamma A T x0 x7 source canonical family_chi_reverse_image_boundary_route
    _ _ A_type T_type x0_type x7_type source_type canonical_type route_type projected combined).
Qed.
End Return.
