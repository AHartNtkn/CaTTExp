(* Evaluate the coordinate pullback construction at the universal restricted cone. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import Presupposition ProductProjectionTyping PullbackFormation ResidualFormation
  ResultTypeFormation TermFormation UnaryArrowTransport.
From CaTTExp.Derived Require Import ChiConeStructures ChiRestrictionCoordinates ChiRestrictionEquation
  ChiRightRestriction ChiRightUnrestrictionOfMap ChiRightUnrestrictionPullback.
Import ListNotations.

Section Unit.
Context (variance : sign) (side : side) (E X p T u u' ell V h : tm).
Local Abbreviation R := (Rsg variance side E X p T u u' ell).
Local Abbreviation U := (gen R 0).
Local Abbreviation pi := (gen R 1).
Local Abbreviation H := (restricted_chi_right variance side E X p T u u' ell V h).
Local Abbreviation H0 := (gen H 0).
Local Abbreviation q := (gen H 1).
Local Abbreviation rho := (chi_right_restriction variance side E X p T u u' ell V h).
Local Abbreviation D := (pull_sg V U T h pi).
Local Abbreviation beta := (chi_restriction_first_coordinate variance side E X p T u u' ell V h).
Local Abbreviation map_back := (right_unrestriction_pullback_map variance side E X p T u u' ell V h).
Definition right_unrestriction_pullback_section_square :=
  reverse_map_equality H0 T (thenm H0 U T rho pi) (thenm H0 V T q h) beta.
Local Abbreviation square := right_unrestriction_pullback_section_square.
Definition right_unrestriction_pullback_section_map := into_pull V U T h pi H0 q rho square.
Definition right_unrestriction_pullback_section_evaluation :=
  right_unrestriction_pullback_eval variance side E X p T u u' ell V h H0 q rho square.

Theorem right_unrestriction_pullback_section_data_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma E star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma p (mapT E X)) -> derivable Sigma (j_tm Gamma T star) ->
  derivable Sigma (j_tm Gamma u (mapT T E)) -> derivable Sigma (j_tm Gamma u' (mapT T E)) ->
  derivable Sigma (j_tm Gamma ell (arrv variance side T E u u')) ->
  derivable Sigma (j_tm Gamma V star) -> derivable Sigma (j_tm Gamma h (mapT V T)) ->
  derivable Sigma (j_tm Gamma H0 star) /\
  derivable Sigma (j_tm Gamma (gen D 0) star) /\
  derivable Sigma (j_tm Gamma right_unrestriction_pullback_section_map (mapT H0 (gen D 0))) /\
  derivable Sigma (j_tm Gamma map_back (mapT (gen D 0) H0)) /\
  derivable Sigma (j_tm Gamma right_unrestriction_pullback_section_evaluation
    (eqm H0 H0 (thenm H0 (gen D 0) H0 right_unrestriction_pullback_section_map map_back)
      (right_unrestriction_of_map variance side E X p T u u' ell V h H0 q rho square))).
Proof.
  intros registry E_type X_type p_type T_type u_type u'_type ell_type V_type h_type.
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
  pose proof (pull_typed Sigma Gamma V U T h pi registry V_type U_type T_type h_type pi_type) as D_type.
  pose proof (into_pull_typed Sigma Gamma V U T h pi H0 q rho square registry
    V_type U_type T_type h_type pi_type H_type q_type rho_type square_type) as to_pull.
  pose proof (pull_first_projection_typed Sigma Gamma V U T h pi registry V_type U_type T_type h_type pi_type) as d1.
  destruct (pull_second_projection_and_cell_typed Sigma Gamma V U T h pi registry V_type U_type T_type h_type pi_type)
    as (d2 & d3).
  pose proof (right_unrestriction_of_map_typed variance side E X p T u u' ell V h (gen D 0) (gen D 1) (gen D 2)
    Sigma Gamma (gen D 3) registry E_type X_type p_type T_type u_type u'_type ell_type V_type D_type h_type d1 d2 d3)
    as back.
  split; [exact H_type|]. split; [exact D_type|]. split; [exact to_pull|]. split; [exact back|].
  exact (right_unrestriction_pullback_eval_typed variance side E X p T u u' ell V h Sigma Gamma H0 q rho square
    registry E_type X_type p_type T_type u_type u'_type ell_type V_type h_type H_type q_type rho_type square_type).
Qed.

Theorem right_unrestriction_pullback_section_evaluation_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma E star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma p (mapT E X)) -> derivable Sigma (j_tm Gamma T star) ->
  derivable Sigma (j_tm Gamma u (mapT T E)) -> derivable Sigma (j_tm Gamma u' (mapT T E)) ->
  derivable Sigma (j_tm Gamma ell (arrv variance side T E u u')) ->
  derivable Sigma (j_tm Gamma V star) -> derivable Sigma (j_tm Gamma h (mapT V T)) ->
  derivable Sigma (j_tm Gamma right_unrestriction_pullback_section_evaluation
    (eqm H0 H0 (thenm H0 (gen D 0) H0 right_unrestriction_pullback_section_map map_back)
      (right_unrestriction_of_map variance side E X p T u u' ell V h H0 q rho square))).
Proof.
  intros registry E_type X_type p_type T_type u_type u'_type ell_type V_type h_type.
  exact (Logic.proj2 (Logic.proj2 (Logic.proj2 (Logic.proj2
    (right_unrestriction_pullback_section_data_typed Sigma Gamma registry
      E_type X_type p_type T_type u_type u'_type ell_type V_type h_type))))).
Qed.
End Unit.
