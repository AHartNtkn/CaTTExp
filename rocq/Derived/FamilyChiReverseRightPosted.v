(* Project the actual right comma comparison of the reverse composite. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ContractionReflexivityTyping FamilyPullbackCommaTyping FibrationCommaFormation
  FibrationPremiseTyping FibrationUnaryWhiskering ProductProjectionTyping PullbackFormation ResidualFormation ResultTypeFormation.
From CaTTExp.Derived Require Import ChiLeftCoordinates ChiConeStructures ChiPullbackSection ChiRestrictionCoordinates ChiReverseRightPosted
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
Local Abbreviation j := (gen (FamilyChiTriangleCoordinates.J variance side S X t G) 1).
Local Abbreviation chi := (FamilyChiTriangleCoordinates.restricted_chi variance side S X t G).
Local Abbreviation beta := (family_chi_restriction_projection variance side S X t G).
Local Abbreviation chi_beta := (FamilyChiTriangleCoordinates.chi_beta variance side S X t G).

Local Abbreviation b := (FamilyChiTriangleCoordinates.backward variance side S X t G).
Local Abbreviation b_beta := (FamilyChiTriangleCoordinates.reverse_beta variance side S X t G true).
Local Definition target := thenm A H0 V e q.

Definition family_chi_reverse_right_posted :=
  chi_reverse_right_posted A W A H0 V T b f e q h chi j target beta chi_beta b_beta.
Definition family_chi_reverse_right_posted_type :=
  chi_reverse_right_posted_type A W A H0 V T b f e q h chi j target beta chi_beta b_beta.

Local Opaque thenm wh glue assoc3 postc cone_beta.
Theorem family_chi_reverse_right_posted_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma X star) -> derivable Sigma (j_tm Gamma S star) ->
  derivable Sigma (j_tm Gamma t (mapT S X)) ->
  Forall (derivable Sigma) (families_ok Gamma [Fibration X variance side G]) ->
  derivable Sigma (j_tm Gamma family_chi_reverse_right_posted family_chi_reverse_right_posted_type).
Proof.
  intros registry X_type S_type t_type family.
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
    E_type X_type p_type T_type u_type a_type ell_type V_type h_type) as (q_type & _).
  pose proof (thenm_typed Sigma Gamma V T E h _ V_type T_type E_type h_type u_type) as h_u_type.
  pose proof (pre_lift_cell_typed Sigma Gamma variance side V T E h _ a ell
    registry V_type T_type E_type h_type u_type a_type ell_type) as h_ell_type.
  destruct (chi_right_structure Sigma Gamma variance side E X p V _ _ _
    registry E_type X_type p_type V_type h_u_type endpoint_type h_ell_type) as (H_signed & H_args).
  pose proof (chi_first_coordinate_typed variance side E X p V _ _ _ Sigma Gamma V_type registry H_signed H_args)
    as chi_beta_type.
  destruct (lax_comma_generators_typed Sigma Gamma variance side V E _ registry V_type E_type endpoint_type)
    as (_ & j_type & _ & _).
  destruct (left_lift_coordinate_pair_typed variance side E V _ Sigma Gamma A
    (FamilyChiTriangleCoordinates.reverse_t variance side S X t G)
    (FamilyChiTriangleCoordinates.reverse_z variance side S X t G)
    (FamilyChiTriangleCoordinates.reverse_w variance side S X t G)
    registry V_type E_type endpoint_type b_type) as (b_beta_type & _).
  pose proof (thenm_typed Sigma Gamma A H0 V e q A_type H_type V_type e_type q_type) as target_type.
  exact (chi_reverse_right_posted_typed Sigma Gamma A W A H0 V T b f e q h chi j target beta chi_beta b_beta
    A_type W_type A_type H_type V_type T_type b_type f_type e_type q_type h_type chi_type j_type
    target_type beta_type chi_beta_type b_beta_type).
Qed.
End Comma.
