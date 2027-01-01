(* Apply the forward coordinate triangle inside the reverse image comparison. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ContractionReflexivityTyping ResidualFormation ResultTypeFormation.
From CaTTExp.Derived Require Import ChiReverseForwardWhisker FamilyChiRestrictionReverse FamilyChiRestrictionSquareProjection
  FamilyChiReverseImageInverse FamilyChiReverseLeftCoordinate FamilyChiReversePostedLeftCoordinate
  FamilyChiTriangleArrow FamilyChiTriangleCoordinates.
Import ListNotations.
Module Inverse := FamilyChiReverseImageInverse.
Module Left := FamilyChiReversePostedLeftCoordinate.
Module Forward := FamilyChiRestrictionSquareProjection.

Section Return.
Context (variance : sign) (side : side) (S X t : tm) (G : list tm).
Local Abbreviation A := (FamilyChiTriangleCoordinates.A variance side S X t G).
Local Abbreviation W := (FamilyChiTriangleCoordinates.W variance side S X t G).
Local Abbreviation T := (FamilyChiTriangleCoordinates.T variance side X G).
Local Abbreviation b := (FamilyChiTriangleCoordinates.backward variance side S X t G).
Local Abbreviation f := (FamilyChiTriangleCoordinates.forward variance side S X t G).
Local Abbreviation c := (Inverse.right_coordinate variance side S X t G).
Local Abbreviation d := (Inverse.left_coordinate variance side S X t G).
Local Abbreviation s := (Forward.endpoint variance side S X t G).
Local Abbreviation z := (Left.endpoint variance side S X t G).
Local Abbreviation coord := (family_chi_coordinate_comparison variance side S X t G).
Local Abbreviation right := (Forward.return_right variance side S X t G).
Local Abbreviation left := (Forward.family_chi_left_forward_coordinate_return variance side S X t G).
Local Abbreviation tail := (Left.canonical_eta variance side S X t G).

Definition family_chi_reverse_forward_whisker :=
  chi_reverse_forward_whisker A W A T b f c d s z coord right left tail
    (family_chi_first_coordinate_return variance side S X t G).
Definition family_chi_reverse_forward_whisker_type :=
  chi_reverse_forward_whisker_type A W A T b f c d s z coord right left tail.

Local Opaque thenm wh glue assoc3 postc cone_beta.
Theorem family_chi_reverse_forward_whisker_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma X star) -> derivable Sigma (j_tm Gamma S star) ->
  derivable Sigma (j_tm Gamma t (mapT S X)) ->
  Forall (derivable Sigma) (families_ok Gamma [Fibration X variance side G]) ->
  derivable Sigma (j_tm Gamma family_chi_reverse_forward_whisker family_chi_reverse_forward_whisker_type).
Proof.
  intros registry X_type S_type t_type family.
  pose proof (family_chi_first_coordinate_return_typed variance side S X t G Sigma Gamma registry X_type S_type t_type family)
    as boundary.
  destruct (family_chi_restriction_reverse_typed variance side S X t G Sigma Gamma registry X_type S_type t_type family)
    as (coord_type & b_type).
  destruct (FamilyChiTriangleArrow.triangle_inputs_typed variance side S X t G Sigma Gamma registry X_type S_type t_type family)
    as (_ & _ & W_type & A_type & _ & _ & _ & _ & f_type & _).
  destruct (family_chi_reverse_left_coordinates_typed variance side S X t G Sigma Gamma registry X_type S_type t_type family)
    as (_ & postcomp).
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry postcomp)) as tail_formed.
  destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ tail_formed) as (tail_path & _ & tail_type & _).
  destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ tail_path) as (map_formed & _ & z_type & _).
  destruct (Logic.proj1 (maps_formation_iff Sigma Gamma [A] T) map_formed) as (_ & T_type & _).
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry boundary)) as boundary_formed.
  destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ boundary_formed) as (path & right_type & pair & _).
  destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ path) as (_ & _ & s_type & _).
  destruct (Left.pair_edges Sigma Gamma W T _ _ _ _ _ pair) as (_ & _ & _ & _ & left_type).
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry coord_type)) as coord_formed.
  destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ coord_formed) as (_ & c_type & d_type & _).
  exact (chi_reverse_forward_whisker_typed Sigma Gamma A W A T b f c d s z coord right left tail _
    A_type W_type A_type T_type b_type f_type c_type d_type s_type z_type coord_type right_type left_type tail_type boundary).
Qed.
End Return.
