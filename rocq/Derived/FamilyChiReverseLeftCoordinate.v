(* First-coordinate compatibility of restricting the reverse cone. *)
From Stdlib Require Import Lia.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import FamilyPullbackCommaTyping FibrationCommaFormation FibrationPremiseTyping JudgmentPresentations
  LiftCarrierFormation TermFormation.
From CaTTExp.Derived Require Import ChiLeftRestrictionCoordinateNaturality ChiLeftRestrictionCoordinatePostcomposition FamilyChiTriangleArrow
  FamilyChiTriangleCoordinates FibrationCommaTyping.
Import ListNotations.

Section Reverse.
Context (variance : sign) (side : side) (S X t : tm) (G : list tm).
Local Abbreviation E := (part_of G 0).
Local Abbreviation p := (part_of G 1).
Local Abbreviation a := (part_of G 2).
Local Abbreviation T := (FamilyChiTriangleCoordinates.T variance side X G).
Local Abbreviation V := (FamilyChiTriangleCoordinates.V variance side S X t G).
Local Abbreviation h := (FamilyChiTriangleCoordinates.h variance side S X t G).
Local Abbreviation J := (FamilyChiTriangleCoordinates.J variance side S X t G).
Local Abbreviation W := (gen J 0).
Local Abbreviation A := (FamilyChiTriangleCoordinates.A variance side S X t G).
Local Abbreviation t_R := (FamilyChiTriangleCoordinates.reverse_t variance side S X t G).
Local Abbreviation z := (FamilyChiTriangleCoordinates.reverse_z variance side S X t G).
Local Abbreviation w := (FamilyChiTriangleCoordinates.reverse_w variance side S X t G).

Definition family_chi_reverse_left_coordinate :=
  chi_left_restriction_coordinate_naturality variance side E T a V h A t_R z w.
Definition family_chi_reverse_left_coordinate_type :=
  chi_left_restriction_coordinate_naturality_type variance side E T a V h A t_R z w.

Definition family_chi_reverse_left_coordinate_postcomposition :=
  chi_left_restriction_coordinate_postcomposition variance side E T a V h A t_R z w.
Definition family_chi_reverse_left_coordinate_postcomposition_type :=
  chi_left_restriction_coordinate_postcomposition_type variance side E T a V h A t_R z w.

Theorem family_chi_reverse_left_coordinates_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma S star) ->
  derivable Sigma (j_tm Gamma t (mapT S X)) ->
  Forall (derivable Sigma) (families_ok Gamma [Fibration X variance side G]) ->
  derivable Sigma (j_tm Gamma family_chi_reverse_left_coordinate family_chi_reverse_left_coordinate_type) /\
  derivable Sigma (j_tm Gamma family_chi_reverse_left_coordinate_postcomposition
    family_chi_reverse_left_coordinate_postcomposition_type).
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
    as (_ & _ & _ & _ & _ & _ & _ & _ & _ & reverse).
  change (derivable Sigma (j_tm Gamma (lft J [w;z;t_R;A] 0) (mapT A W))) in reverse.
  apply term_derivation_iff in reverse as (ps & row & premises).
  destruct (lift_rule_inputs _ _ _ _ _ _ _ row premises) as (_ & _ & _ & fields).
  split.
  - exact (chi_left_restriction_coordinate_naturality_typed variance side E T a V h
      Sigma Gamma A t_R z w registry E_type T_type a_type V_type h_type fields).
  - exact (chi_left_restriction_coordinate_postcomposition_typed variance side E T a V h A t_R z w
      Sigma Gamma registry E_type T_type a_type V_type h_type fields).
Qed.
End Reverse.
