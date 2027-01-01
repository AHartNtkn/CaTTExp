(* Supply the actual transported coordinate witness for right unrestriction. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ContractionReflexivityTyping ResidualFormation ResultTypeFormation.
From CaTTExp.Derived Require Import ChiPostMapTriple ChiReverseCoordinateTransport
  FamilyChiReverseProjectedPathComparison FamilyChiTriangleCoordinates.
Import ListNotations.
Module Comparison := FamilyChiReverseProjectedPathComparison.

Section Transport.
Context (variance : sign) (side : side) (S X t : tm) (G : list tm).
Local Abbreviation A := (FamilyChiTriangleCoordinates.A variance side S X t G).
Local Abbreviation T := (FamilyChiTriangleCoordinates.T variance side X G).

Definition family_chi_reverse_coordinate_transport :=
  chi_reverse_coordinate_transport A T
    (FamilyChiReverseImageBoundaryReturn.x0 variance side S X t G) (Comparison.comma_start variance side S X t G)
    (FamilyChiReverseImageBoundaryReturn.x6 variance side S X t G) (FamilyChiReverseImageBoundaryReturn.x7 variance side S X t G)
    (Comparison.first_bound variance side S X t G) (Comparison.posted_comma variance side S X t G)
    (FamilyChiReverseImageBoundaryReturn.source variance side S X t G)
    (FamilyChiReverseImageBoundaryReturn.p7 variance side S X t G)
    (family_chi_reverse_projected_path_comparison variance side S X t G).
Definition family_chi_reverse_coordinate_transport_type :=
  chi_reverse_coordinate_transport_type A T
    (FamilyChiReverseImageBoundaryReturn.x0 variance side S X t G) (Comparison.comma_start variance side S X t G)
    (FamilyChiReverseImageBoundaryReturn.x6 variance side S X t G) (FamilyChiReverseImageBoundaryReturn.x7 variance side S X t G)
    (Comparison.first_bound variance side S X t G) (Comparison.posted_comma variance side S X t G)
    (FamilyChiReverseImageBoundaryReturn.source variance side S X t G) (FamilyChiReverseImageBoundaryReturn.p7 variance side S X t G).

Theorem family_chi_reverse_coordinate_transport_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma X star) -> derivable Sigma (j_tm Gamma S star) ->
  derivable Sigma (j_tm Gamma t (mapT S X)) ->
  Forall (derivable Sigma) (families_ok Gamma [Fibration X variance side G]) ->
  derivable Sigma (j_tm Gamma family_chi_reverse_coordinate_transport family_chi_reverse_coordinate_transport_type).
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
  exact (chi_reverse_coordinate_transport_typed Sigma Gamma A T _ _ _ _ _ _ _ _ _
    (Forall_inv carriers) T_type a_type b_type c_type d_type left comma image right compared).
Qed.
End Transport.
