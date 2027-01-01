(* Reassociate the actual projected right boundary of the reverse composite. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ContractionReflexivityTyping FamilyPullbackCommaTyping FibrationCommaFormation
  FibrationPremiseTyping FibrationUnaryWhiskering ProductProjectionTyping PullbackFormation ResidualFormation ResultTypeFormation.
From CaTTExp.Derived Require Import ChiLeftCoordinates ChiConeStructures ChiPullbackSection ChiRestrictionCoordinates ChiReverseRightBoundary FamilyChiReverseImageBoundaryReturn FamilyChiReversePostedLeftCoordinate FamilyChiReverseSecondProjection ChiPostMapTriple
  FamilyChiRestriction FamilyChiRestrictionCone FamilyChiTriangleArrow FamilyChiTriangleCoordinates FibrationCommaTyping.
Import ListNotations.

Section Comma.
Context (variance : sign) (side : side) (S X t : tm) (G : list tm).
Local Abbreviation E := (part_of G 0).
Local Abbreviation p := (part_of G 1).
Local Abbreviation a := (part_of G 2).
Local Abbreviation ell := (part_of G 4).
Local Abbreviation T := (FamilyChiTriangleCoordinates.T variance side X G).
Local Abbreviation V := (FamilyChiTriangleCoordinates.V variance side S X t G).
Local Abbreviation h := (FamilyChiTriangleCoordinates.h variance side S X t G).
Local Abbreviation H := (FamilyChiTriangleCoordinates.H variance side S X t G).
Local Abbreviation H0 := (gen H 0).
Local Abbreviation W := (FamilyChiTriangleCoordinates.W variance side S X t G).
Local Abbreviation A := (FamilyChiTriangleCoordinates.A variance side S X t G).
Local Abbreviation Q := (FamilyChiTriangleCoordinates.Q variance side S X t G).
Local Abbreviation f := (FamilyChiTriangleCoordinates.forward variance side S X t G).
Local Abbreviation e := (gen Q 1).
Local Abbreviation q := (gen H 1).
Local Abbreviation b := (FamilyChiTriangleCoordinates.backward variance side S X t G).
Local Abbreviation m := (family_chi_reverse_then_forward variance side S X t G).
Local Abbreviation R := (chosen_chi_right variance side X G).
Local Abbreviation r := (family_chi_right_restriction variance side S X t G).
Local Abbreviation pi := (FamilyChiReverseImageBoundaryReturn.pi variance side X G).
Local Definition beta := chi_restriction_first_coordinate variance side E X p T
  (FamilyChiTriangleCoordinates.u variance side X G) a ell V h.

Definition family_chi_reverse_right_boundary :=
  chi_reverse_right_boundary A A H0 R V T m e r q h pi beta.
Definition family_chi_reverse_right_boundary_type :=
  chi_reverse_right_boundary_type A A H0 R V T m e r q h pi beta.
Local Opaque thenm wh glue assoc3 postc cone_beta.
Theorem family_chi_reverse_right_boundary_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma X star) -> derivable Sigma (j_tm Gamma S star) ->
  derivable Sigma (j_tm Gamma t (mapT S X)) ->
  Forall (derivable Sigma) (families_ok Gamma [Fibration X variance side G]) ->
  derivable Sigma (j_tm Gamma family_chi_reverse_right_boundary family_chi_reverse_right_boundary_type).
Proof.
  intros registry X_type S_type t_type family.
  pose proof (family_chi_reverse_image_boundary_typed variance side S X t G Sigma Gamma registry X_type S_type t_type family)
    as image.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry image)) as image_formed.
  destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ image_formed) as (_ & _ & route & _).
  destruct (FamilyChiReversePostedLeftCoordinate.pair_edges Sigma Gamma A T _ _ _ _ _ route)
    as (_ & _ & _ & path & _).
  destruct (ChiPostMapTriple.triple_inputs Sigma Gamma false A T _ _ _ _ _ _ _ path)
    as (_ & _ & _ & _ & right_boundary & _ & _).
  pose proof (fun i => fibration_part_typed Sigma Gamma X variance side G i family) as field.
  pose proof (field 0 ltac:(cbv; repeat constructor)) as E_type.
  pose proof (field 1 ltac:(cbv; repeat constructor)) as p_type.
  pose proof (field 2 ltac:(cbv; repeat constructor)) as a_type.
  pose proof (field 4 ltac:(cbv; repeat constructor)) as ell_type.
  destruct (fibration_comma_typed Sigma Gamma variance side E X p registry E_type X_type p_type)
    as (T_type & u_type & _ & _).
  destruct (family_pullback_comma_typed Sigma Gamma variance side E S X p t registry
    E_type S_type X_type p_type t_type) as (V_type & _ & _ & _ & h_type & _).
  destruct (FamilyChiTriangleArrow.triangle_inputs_typed variance side S X t G Sigma Gamma registry X_type S_type t_type family)
    as (_ & _ & W_type & A_type & endpoint_type & _ & _ & _ & f_type & b_type).
  destruct (family_chi_restriction_cone_typed variance side S X t G Sigma Gamma registry X_type S_type t_type family)
    as (_ & beta_type & _).
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry beta_type)) as beta_formed.
  destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ beta_formed) as (map_formed & _ & chi_type & _).
  destruct (Logic.proj1 (maps_formation_iff Sigma Gamma [W] H0) map_formed) as (_ & H_type & _).
  destruct (family_chi_restriction_pullback_typed variance side S X t G Sigma Gamma registry X_type S_type t_type family)
    as (r_type & _).
  destruct (chosen_chi_inverse_data_typed variance side X G Sigma Gamma registry X_type family)
    as (L_type & R_type & original_chi_type & _).
  pose proof (pull_first_projection_typed Sigma Gamma H0 _ _ _ _ registry H_type L_type R_type r_type original_chi_type)
    as e_type.
  destruct (chi_restriction_coordinates_typed variance side E X p T _ a ell V h Sigma Gamma registry
    E_type X_type p_type T_type u_type a_type ell_type V_type h_type) as (q_type & pi_type & _ & beta_type').
  pose proof (thenm_typed Sigma Gamma A W A b f A_type W_type A_type b_type f_type) as m_type.
  exact (chi_reverse_right_boundary_typed A A H0 R V T m e r q h pi beta Sigma Gamma registry
    A_type A_type H_type R_type V_type T_type m_type e_type r_type q_type h_type pi_type beta_type' right_boundary).
Qed.
End Comma.
