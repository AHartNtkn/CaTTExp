(* The reverse triangle follows from the section at the universal restricted right cone. *)
From Stdlib Require Import Lia.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ContractionReflexivityTyping FamilyPullbackCommaTyping FibrationCommaFormation
  FibrationPremiseTyping ProductProjectionTyping PullbackFormation ResidualFormation ResultTypeFormation
  TermFormation UnaryArrowTransport.
From CaTTExp.Derived Require Import ChiConeStructures ChiLeftInverse ChiProjectionCancel ChiPullbackSection ChiRightUnrestrictionOfMap ChiRightUnrestrictionPrecomposition FamilyChiReverseRightPaths FamilyChiReverseSecondProjection FamilyChiReverseImageBoundaryReturn FamilyChiTriangleCoordinates.
From CaTTExp.Derived Require Import ChiPullbackComparisons FamilyChiRestrictionCones FamilyChiReverseProjectionPaths FamilyChiTriangleArrows.
Import ChiPullbackMapComparison ChiPullbackObjectEquality FamilyChiRestriction FamilyChiRestrictionCone FamilyChiReverseUnrestrictionComparison FamilyChiTriangleArrow.
From CaTTExp.Derived Require Import ChiRightUnrestrictionSection ChiRightUnrestrictionUniversalContraction.
Import ListNotations.
Module Comparison := FamilyChiReverseUnrestrictionComparison.

Section FirstProjection.
Context (variance : sign) (side : side) (S X t : tm) (G : list tm).
Local Abbreviation Q := (family_chi_restriction_pullback variance side S X t G).
Local Abbreviation A := (gen Q 0).
Local Abbreviation H := (restricted_family_chi_right variance side S X t G).
Local Abbreviation e := (gen Q 1).
Local Abbreviation r := (family_chi_right_restriction variance side S X t G).
Local Abbreviation m := (family_chi_reverse_then_forward variance side S X t G).
Local Definition object_inverse := chosen_chi_pullback_object_equality variance side X G H r.
Local Definition map_inverse := chosen_chi_pullback_map_comparison variance side X G H r.

Definition family_chi_reverse_first_projection_type := eqm A H (thenm A A H m e) e.
Definition family_chi_reverse_identity_from_first path :=
  cancel_projection_identity A H m e object_inverse map_inverse path.

Local Lemma reverse_first_projection_inputs Sigma Gamma :
  definitions_ok Sigma -> derivable Sigma (j_tm Gamma X star) -> derivable Sigma (j_tm Gamma S star) ->
  derivable Sigma (j_tm Gamma t (mapT S X)) ->
  Forall (derivable Sigma) (families_ok Gamma [Fibration X variance side G]) ->
  derivable Sigma (j_tm Gamma A star) /\
  derivable Sigma (j_tm Gamma H star) /\
  derivable Sigma (j_tm Gamma m (mapT A A)) /\
  derivable Sigma (j_tm Gamma e (mapT A H)) /\
  derivable Sigma (j_tm Gamma object_inverse (Inv1 A H)) /\
  derivable Sigma (j_tm Gamma map_inverse (Inv2 A H e object_inverse)).
Proof.
  intros registry X_type S_type t_type family.
  destruct (FamilyChiTriangleArrow.triangle_inputs_typed variance side S X t G Sigma Gamma registry X_type S_type t_type family)
    as (_ & _ & W_type & A_type & _ & _ & _ & _ & f_type & b_type).
  destruct (family_chi_restriction_cone_typed variance side S X t G Sigma Gamma registry X_type S_type t_type family)
    as (_ & beta_type & _).
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry beta_type)) as beta_formed.
  destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ beta_formed) as (map_formed & _).
  destruct (Logic.proj1 (maps_formation_iff Sigma Gamma _ H) map_formed) as (_ & H_type & _).
  destruct (family_chi_restriction_pullback_typed variance side S X t G Sigma Gamma registry X_type S_type t_type family)
    as (r_type & i_type & j_type).
  destruct (chosen_chi_inverse_data_typed variance side X G Sigma Gamma registry X_type family)
    as (L_type & R_type & chi_type & _).
  pose proof (pull_first_projection_typed Sigma Gamma H _ _ r _ registry H_type L_type R_type r_type chi_type) as e_type.
  pose proof (thenm_typed Sigma Gamma A _ A _ _ A_type W_type A_type b_type f_type) as m_type.
  repeat split; assumption.
Qed.

Theorem family_chi_reverse_identity_from_first_typed Sigma Gamma path :
  definitions_ok Sigma -> derivable Sigma (j_tm Gamma X star) -> derivable Sigma (j_tm Gamma S star) ->
  derivable Sigma (j_tm Gamma t (mapT S X)) ->
  Forall (derivable Sigma) (families_ok Gamma [Fibration X variance side G]) ->
  derivable Sigma (j_tm Gamma path family_chi_reverse_first_projection_type) ->
  derivable Sigma (j_tm Gamma (family_chi_reverse_identity_from_first path) (eqm A A m (id_ob A))).
Proof.
  intros registry X_type S_type t_type family path_type.
  destruct (reverse_first_projection_inputs Sigma Gamma registry X_type S_type t_type family)
    as (A_type & H_type & m_type & e_type & i_type & j_type).
  exact (cancel_projection_identity_typed Sigma Gamma A H m e object_inverse map_inverse path
    registry A_type H_type m_type e_type i_type j_type path_type).
Qed.
End FirstProjection.

Section Triangle.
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
Local Abbreviation Q := (FamilyChiTriangleCoordinates.Q variance side S X t G).
Local Abbreviation e := (gen Q 1).
Local Abbreviation m := (family_chi_reverse_then_forward variance side S X t G).
Local Abbreviation k0 := (FamilyChiReverseRightPaths.first_leg variance side S X t G).
Local Abbreviation k1 := e.
Local Abbreviation build := (right_unrestriction_of_map variance side E X p T u u' ell V h A).
Local Abbreviation C0 := (build (FamilyChiReverseRightPaths.composite_coord variance side S X t G)
  (FamilyChiReverseRightPaths.image_composite variance side S X t G) (Comparison.c0 variance side S X t G)).
Local Abbreviation C1 := (build (FamilyChiReverseRightPaths.first_coord variance side S X t G)
  (FamilyChiReverseRightPaths.left_image variance side S X t G) (FamilyChiReverseImageBoundaryReturn.p7 variance side S X t G)).
Context (section_path : tm).

Local Definition recover k :=
  right_unrestriction_from_section variance side E X p T u u' ell V h A k section_path.
Definition family_chi_reverse_first_from_section :=
  chain_three_maps A H k0 C0 C1 k1
    (reverse_map_equality A H C0 k0 (recover k0))
    (family_chi_reverse_unrestriction_comparison variance side S X t G)
    (recover k1).

Local Opaque thenm reverse_map_equality right_unrestriction_of_map.
Theorem family_chi_reverse_first_from_section_typed Sigma Gamma :
  definitions_ok Sigma -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma S star) -> derivable Sigma (j_tm Gamma t (mapT S X)) ->
  Forall (derivable Sigma) (families_ok Gamma [Fibration X variance side G]) ->
  derivable Sigma (j_tm Gamma section_path (right_unrestriction_section_type variance side E X p T u u' ell V h)) ->
  derivable Sigma (j_tm Gamma family_chi_reverse_first_from_section
    (family_chi_reverse_first_projection_type variance side S X t G)).
Proof.
  intros registry X_type S_type t_type family section_type.
  pose proof (fun i => fibration_part_typed Sigma Gamma X variance side G i family) as field.
  pose proof (field 0 ltac:(cbv; lia)) as E_type.
  pose proof (field 1 ltac:(cbv; lia)) as p_type.
  pose proof (field 2 ltac:(cbv; lia)) as u'_type.
  pose proof (field 4 ltac:(cbv; lia)) as ell_type.
  destruct (fibration_comma_typed Sigma Gamma variance side E X p registry E_type X_type p_type)
    as (T_type & u_type & _ & _).
  destruct (family_pullback_comma_typed Sigma Gamma variance side E S X p t registry
    E_type S_type X_type p_type t_type) as (V_type & _ & _ & _ & h_type & _).
  destruct (reverse_first_projection_inputs variance side S X t G Sigma Gamma registry X_type S_type t_type family)
    as (A_type & H_type & m_type & e_type & _).
  pose proof (thenm_typed Sigma Gamma A A H m e A_type A_type H_type m_type e_type) as k0_type.
  pose proof (right_unrestriction_from_section_typed variance side E X p T u u' ell V h A k0 section_path
    Sigma Gamma registry E_type X_type p_type T_type u_type u'_type ell_type V_type h_type A_type k0_type section_type)
    as c0_return.
  pose proof (right_unrestriction_from_section_typed variance side E X p T u u' ell V h A k1 section_path
    Sigma Gamma registry E_type X_type p_type T_type u_type u'_type ell_type V_type h_type A_type e_type section_type)
    as c1_return.
  pose proof (family_chi_reverse_unrestriction_comparison_typed variance side S X t G Sigma Gamma
    registry X_type S_type t_type family) as comparison.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry comparison)) as comparison_formed.
  destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ comparison_formed) as (_ & C0_type & C1_type & _).
  pose proof (reverse_map_equality_typed Sigma Gamma A H C0 k0 (recover k0) A_type H_type C0_type k0_type c0_return)
    as inverse.
  exact (chain_three_maps_typed Sigma Gamma A H k0 C0 C1 k1 _ _ _
    A_type H_type k0_type C0_type C1_type e_type inverse comparison c1_return).
Qed.

Definition family_chi_reverse_triangle_from_section :=
  family_chi_reverse_identity_from_first variance side S X t G family_chi_reverse_first_from_section.
Theorem family_chi_reverse_triangle_from_section_typed Sigma Gamma :
  definitions_ok Sigma -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma S star) -> derivable Sigma (j_tm Gamma t (mapT S X)) ->
  Forall (derivable Sigma) (families_ok Gamma [Fibration X variance side G]) ->
  derivable Sigma (j_tm Gamma section_path (right_unrestriction_section_type variance side E X p T u u' ell V h)) ->
  derivable Sigma (j_tm Gamma family_chi_reverse_triangle_from_section (eqm A A m (id_ob A))).
Proof.
  intros registry X_type S_type t_type family section_type.
  exact (family_chi_reverse_identity_from_first_typed variance side S X t G Sigma Gamma _ registry
    X_type S_type t_type family
    (family_chi_reverse_first_from_section_typed Sigma Gamma registry X_type S_type t_type family section_type)).
Qed.
End Triangle.

Section UniversalComparison.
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
Local Abbreviation m := (family_chi_reverse_then_forward variance side S X t G).
Local Abbreviation path := (right_unrestriction_universal_return variance side E X p T u u' ell V h).
Local Definition section_comparison := right_unrestriction_section_from_universal variance side E X p T u u' ell V h path.
Definition family_chi_reverse_triangle :=
  family_chi_reverse_triangle_from_section variance side S X t G section_comparison.
Theorem family_chi_reverse_triangle_typed Sigma Gamma :
  definitions_ok Sigma -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma S star) -> derivable Sigma (j_tm Gamma t (mapT S X)) ->
  Forall (derivable Sigma) (families_ok Gamma [Fibration X variance side G]) ->
  derivable Sigma (j_tm Gamma family_chi_reverse_triangle (eqm A A m (id_ob A))).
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
  pose proof (right_unrestriction_universal_return_typed variance side E X p T u u' ell V h Sigma Gamma
    registry E_type X_type p_type T_type u_type u'_type ell_type V_type h_type) as path_type.
  exact (family_chi_reverse_triangle_from_section_typed variance side S X t G section_comparison Sigma Gamma
    registry X_type S_type t_type family
    (right_unrestriction_section_from_universal_typed variance side E X p T u u' ell V h Sigma Gamma path
      registry E_type X_type p_type T_type u_type u'_type ell_type V_type h_type path_type)).
Qed.
End UniversalComparison.
