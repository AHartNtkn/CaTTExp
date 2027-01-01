(* Evaluate the canonical right unrestriction after an arbitrary map into the restricted cone. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CanonicalCylinderPostcomposition ContractionReflexivityTyping
  CylinderEvaluationPostcomposition Presupposition ProductProjectionTyping PullbackConeComparison PullbackConeReadout
  PullbackEndpointProjectionPasting PullbackFormation PullbackSquareProjectionRestriction ResidualFormation
  ResultTypeFormation SelfPullCellCoherences SelfPullProjectionCoherences SelfPullSupportingCoherences SphereBridgeTyping TermFormation UnaryArrowTransport.
From CaTTExp.Derived Require Import ChiConeStructures ChiLeftInverse ChiRestrictionCoordinates ChiRestrictionEquation ChiRightCoordinatePathTransport ChiRightRestriction ChiRightUnrestrictionBoundary ChiRightUnrestrictionOfMap ChiRightUnrestrictionPathCongruence ChiRightUnrestrictionPullback ChiRightUnrestrictionPullbackUnit.
From CaTTExp.Derived Require Import ChiPullbackPrecomposition.
Import ChiPullbackPrecompositionWitness.
Import ListNotations.
Local Abbreviation chain := cylinder_endpoint_chain.

Section Precompose.
Context (variance : sign) (side : side) (E X p T u u' ell V h W k : tm).
Local Abbreviation R := (Rsg variance side E X p T u u' ell).
Local Abbreviation U := (gen R 0).
Local Abbreviation pi := (gen R 1).
Local Abbreviation H := (restricted_chi_right variance side E X p T u u' ell V h).
Local Abbreviation H0 := (gen H 0).
Local Abbreviation q := (gen H 1).
Local Abbreviation rho := (chi_right_restriction variance side E X p T u u' ell V h).
Local Abbreviation D := (pull_sg V U T h pi).
Local Abbreviation D0 := (gen D 0).
Local Abbreviation beta := (chi_restriction_first_coordinate variance side E X p T u u' ell V h).
Local Abbreviation map_back := (right_unrestriction_pullback_map variance side E X p T u u' ell V h).
Local Abbreviation i := (right_unrestriction_pullback_section_map variance side E X p T u u' ell V h).
Local Abbreviation square := (right_unrestriction_pullback_section_square variance side E X p T u u' ell V h).
Local Abbreviation f := (thenm W H0 D0 k i).
Local Abbreviation old_t := (thenm W D0 V f (gen D 1)).
Local Abbreviation old_j := (thenm W D0 U f (gen D 2)).
Local Abbreviation old_coord := (pullback_cone_readout_square V U T h pi W f).
Local Abbreviation old_lift := (pullback_cone_readout V U T h pi W f).
Local Abbreviation new_t := (thenm W H0 V k q).
Local Abbreviation new_j := (thenm W H0 U k rho).
Local Abbreviation new_coord := (right_unrestriction_boundary W H0 U V T k rho q h pi beta).
Local Abbreviation unrestrict := (right_unrestriction_of_map variance side E X p T u u' ell V h W).
Local Abbreviation l := (pullback_precomposition_first V U T h pi W H0 k q rho square).
Local Abbreviation r := (pullback_precomposition_second V U T h pi W H0 k q rho square).
Local Abbreviation source := (thenm W V T new_t h).
Local Abbreviation target := (thenm W U T new_j pi).
Local Abbreviation transported :=
  (move_right_coordinate_right W U T pi old_j new_j source
    (move_right_coordinate_left W V T h old_t new_t (thenm W U T old_j pi) old_coord l) r).
Local Abbreviation restricted := (right_unrestriction_restricted_square W H0 U V T k rho q h pi beta).
Local Definition compared :=
  PullbackConeComparison.square_chain W T source target transported restricted new_coord
    (pullback_precomposition_witness V U T h pi W H0 k q rho square)
    (right_unrestriction_boundary_naturality W H0 U V T k rho q h pi beta).
Local Abbreviation via := (thenm W D0 H0 old_lift map_back).
Local Abbreviation initial := (thenm W D0 H0 f map_back).
Local Abbreviation readout := (pullback_cone_readout_comparison V U T h pi W f).

Definition right_unrestriction_precomposition :=
  chain W H0 initial via (unrestrict new_t new_j new_coord)
    (reverse_map_equality W H0 via initial
      (PullbackEndpointProjectionPasting.post_path W D0 H0 map_back old_lift f readout))
    (chain W H0 via (unrestrict old_t old_j old_coord) (unrestrict new_t new_j new_coord)
      (right_unrestriction_pullback_eval variance side E X p T u u' ell V h W old_t old_j old_coord)
      (right_unrestriction_path_congruence variance side E X p T u u' ell V h W old_t old_j old_coord
        new_t new_j l r new_coord compared)).
Definition right_unrestriction_precomposition_type :=
  eqm W H0 initial (unrestrict new_t new_j new_coord).

Theorem right_unrestriction_precomposition_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma E star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma p (mapT E X)) -> derivable Sigma (j_tm Gamma T star) ->
  derivable Sigma (j_tm Gamma u (mapT T E)) -> derivable Sigma (j_tm Gamma u' (mapT T E)) ->
  derivable Sigma (j_tm Gamma ell (arrv variance side T E u u')) ->
  derivable Sigma (j_tm Gamma V star) -> derivable Sigma (j_tm Gamma h (mapT V T)) ->
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma k (mapT W H0)) ->
  derivable Sigma (j_tm Gamma right_unrestriction_precomposition right_unrestriction_precomposition_type).
Proof.
  intros registry E_type X_type p_type T_type u_type u'_type ell_type V_type h_type W_type k_type.
  pose proof (chi_right_restriction_typed Sigma Gamma variance side E X p T u u' ell V h
    registry E_type X_type p_type T_type u_type u'_type ell_type V_type h_type) as rho_type.
  destruct (Logic.proj1 (maps_formation_iff Sigma Gamma [H0] U)
    (Logic.proj2 (term_presupposition _ _ _ _ registry rho_type))) as (_ & U_type & H_types).
  pose proof (Forall_inv H_types) as H_type.
  destruct (chi_restriction_coordinates_typed variance side E X p T u u' ell V h Sigma Gamma
    registry E_type X_type p_type T_type u_type u'_type ell_type V_type h_type) as (q_type & pi_type & _ & beta_type).
  pose proof (thenm_typed Sigma Gamma H0 U T rho pi H_type U_type T_type rho_type pi_type) as r_post.
  pose proof (thenm_typed Sigma Gamma H0 V T q h H_type V_type T_type q_type h_type) as q_post.
  pose proof (reverse_map_equality_typed Sigma Gamma H0 T _ _ _ H_type T_type r_post q_post beta_type) as square_type.
  pose proof (into_pull_typed Sigma Gamma V U T h pi H0 q rho square registry
    V_type U_type T_type h_type pi_type H_type q_type rho_type square_type) as i_type.
  pose proof (pull_typed Sigma Gamma V U T h pi registry V_type U_type T_type h_type pi_type) as D_type.
  pose proof (thenm_typed Sigma Gamma W H0 D0 k i W_type H_type D_type k_type i_type) as f_type.
  pose proof (pull_first_projection_typed Sigma Gamma V U T h pi registry V_type U_type T_type h_type pi_type) as d1_type.
  destruct (pull_second_projection_and_cell_typed Sigma Gamma V U T h pi registry V_type U_type T_type h_type pi_type)
    as (d2_type & d3_type).
  pose proof (thenm_typed Sigma Gamma W D0 V f (gen D 1) W_type D_type V_type f_type d1_type) as old_t_type.
  pose proof (thenm_typed Sigma Gamma W D0 U f (gen D 2) W_type D_type U_type f_type d2_type) as old_j_type.
  pose proof (restricted_given_square_typed Sigma Gamma W D0 V U T f (gen D 1) (gen D 2) h pi (gen D 3)
    registry W_type D_type V_type U_type T_type f_type d1_type d2_type h_type pi_type d3_type) as old_coord_type.
  pose proof (thenm_typed Sigma Gamma W H0 V k q W_type H_type V_type k_type q_type) as new_t_type.
  pose proof (thenm_typed Sigma Gamma W H0 U k rho W_type H_type U_type k_type rho_type) as new_j_type.
  destruct (pullback_precomposition_witness_typed V U T h pi W H0 k q rho square Sigma Gamma registry
    V_type U_type T_type h_type pi_type H_type q_type rho_type square_type W_type k_type)
    as (l_type & r_type & transport_type).
  pose proof (right_unrestriction_boundary_naturality_typed W H0 U V T k rho q h pi beta Sigma Gamma registry
    W_type H_type U_type V_type T_type k_type rho_type q_type h_type pi_type beta_type) as canonical_type.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry transport_type)) as transport_formed.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry canonical_type)) as canonical_formed.
  destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ transport_formed) as (frame & transported_type & restricted_type & _).
  destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ canonical_formed) as (_ & _ & new_coord_type & _).
  destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ frame) as (_ & src_type & dst_type & _).
  pose proof (PullbackConeComparison.square_chain_typed Sigma Gamma W T source target transported restricted new_coord _ _
    W_type T_type src_type dst_type transported_type restricted_type new_coord_type transport_type canonical_type) as compared_type.
  pose proof (right_unrestriction_path_congruence_typed variance side E X p T u u' ell V h W old_t old_j old_coord
    new_t new_j l r new_coord compared Sigma Gamma registry E_type X_type p_type T_type u_type u'_type ell_type
    V_type W_type h_type old_t_type old_j_type old_coord_type l_type r_type compared_type) as congruence.
  pose proof (right_unrestriction_pullback_eval_typed variance side E X p T u u' ell V h Sigma Gamma W old_t old_j old_coord
    registry E_type X_type p_type T_type u_type u'_type ell_type V_type h_type W_type old_t_type old_j_type old_coord_type) as evaluate.
  pose proof (right_unrestriction_of_map_typed variance side E X p T u u' ell V h D0 (gen D 1) (gen D 2)
    Sigma Gamma (gen D 3) registry E_type X_type p_type T_type u_type u'_type ell_type V_type D_type h_type
    d1_type d2_type d3_type) as back_type.
  pose proof (pullback_cone_readout_comparison_typed V U T h pi W f Sigma Gamma registry
    V_type U_type T_type h_type pi_type W_type f_type) as readout_type.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry readout_type)) as readout_formed.
  destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ readout_formed) as (_ & old_lift_type & _ & _).
  pose proof (sphere_post_equation_typed Sigma Gamma W D0 H0 old_lift f readout map_back registry
    W_type D_type H_type old_lift_type f_type readout_type back_type) as back_readout.
  pose proof (thenm_typed Sigma Gamma W D0 H0 old_lift map_back W_type D_type H_type old_lift_type back_type) as via_type.
  pose proof (thenm_typed Sigma Gamma W D0 H0 f map_back W_type D_type H_type f_type back_type) as initial_type.
  pose proof (reverse_map_equality_typed Sigma Gamma W H0 via initial _ W_type H_type via_type initial_type back_readout)
    as back_comparison.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry congruence)) as congruence_formed.
  destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ congruence_formed) as (_ & old_type & new_type & _).
  pose proof (cylinder_endpoint_chain_typed Sigma Gamma W H0 via (unrestrict old_t old_j old_coord)
    (unrestrict new_t new_j new_coord) _ _ W_type H_type via_type old_type new_type evaluate congruence) as tail.
  exact (cylinder_endpoint_chain_typed Sigma Gamma W H0 initial via (unrestrict new_t new_j new_coord) _ _
    W_type H_type initial_type via_type new_type back_comparison tail).
Qed.

Section Recovery.
Context (section_path : tm).
Local Abbreviation composite := (thenm H0 D0 H0 i map_back).
Local Abbreviation associated := (thenm W H0 H0 k composite).
Local Abbreviation with_unit := (thenm W H0 H0 k (id_ob H0)).
Definition right_unrestriction_section_type := eqm H0 H0 composite (id_ob H0).
Definition right_unrestriction_from_section :=
  chain W H0 (unrestrict new_t new_j new_coord) initial k
    (reverse_map_equality W H0 initial (unrestrict new_t new_j new_coord) right_unrestriction_precomposition)
    (chain_three_maps W H0 initial associated with_unit k
      (assoc3 W H0 D0 H0 k i map_back)
      (wh W H0 H0 k composite (id_ob H0) section_path)
      (unit_r W H0 k)).
Definition right_unrestriction_from_section_type := eqm W H0 (unrestrict new_t new_j new_coord) k.

Theorem right_unrestriction_from_section_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma E star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma p (mapT E X)) -> derivable Sigma (j_tm Gamma T star) ->
  derivable Sigma (j_tm Gamma u (mapT T E)) -> derivable Sigma (j_tm Gamma u' (mapT T E)) ->
  derivable Sigma (j_tm Gamma ell (arrv variance side T E u u')) ->
  derivable Sigma (j_tm Gamma V star) -> derivable Sigma (j_tm Gamma h (mapT V T)) ->
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma k (mapT W H0)) ->
  derivable Sigma (j_tm Gamma section_path right_unrestriction_section_type) ->
  derivable Sigma (j_tm Gamma right_unrestriction_from_section right_unrestriction_from_section_type).
Proof.
  intros registry E_type X_type p_type T_type u_type u'_type ell_type V_type h_type W_type k_type section_type.
  destruct (right_unrestriction_pullback_section_data_typed variance side E X p T u u' ell V h Sigma Gamma
    registry E_type X_type p_type T_type u_type u'_type ell_type V_type h_type)
    as (H_type & D_type & i_type & back_type & _).
  pose proof (right_unrestriction_precomposition_typed Sigma Gamma registry E_type X_type p_type
    T_type u_type u'_type ell_type V_type h_type W_type k_type) as precomposed.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry precomposed)) as formed.
  destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ formed) as (_ & initial_type & unrestrict_type & _).
  pose proof (thenm_typed Sigma Gamma H0 D0 H0 i map_back H_type D_type H_type i_type back_type) as composite_type.
  pose proof (object_identity_typed Sigma Gamma H0 H_type) as id_type.
  pose proof (thenm_typed Sigma Gamma W H0 H0 k composite W_type H_type H_type k_type composite_type)
    as associated_type.
  pose proof (thenm_typed Sigma Gamma W H0 H0 k (id_ob H0) W_type H_type H_type k_type id_type) as with_unit_type.
  pose proof (assoc3_typed Sigma Gamma W H0 D0 H0 k i map_back W_type H_type D_type H_type k_type i_type back_type)
    as associate_type.
  pose proof (wh_typed Sigma Gamma W H0 H0 k composite (id_ob H0) section_path registry W_type H_type H_type
    k_type composite_type id_type section_type) as whisker_type.
  pose proof (unit_r_typed Sigma Gamma W H0 k W_type H_type k_type) as unit_type.
  pose proof (chain_three_maps_typed Sigma Gamma W H0 initial associated with_unit k _ _ _
    W_type H_type initial_type associated_type with_unit_type k_type associate_type whisker_type unit_type) as tail.
  pose proof (reverse_map_equality_typed Sigma Gamma W H0 initial _ _ W_type H_type initial_type
    unrestrict_type precomposed) as reverse_type.
  exact (cylinder_endpoint_chain_typed Sigma Gamma W H0 _ initial k _ _
    W_type H_type unrestrict_type initial_type k_type reverse_type tail).
Qed.
End Recovery.
End Precompose.
