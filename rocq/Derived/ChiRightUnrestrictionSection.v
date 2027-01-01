(* Reduce the coordinate pullback section to the return at the universal right cone. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ContractionReflexivityTyping Presupposition ProductProjectionTyping
  ResultTypeFormation TermFormation.
From CaTTExp.Derived Require Import ChiConeStructures ChiLeftInverse ChiRestrictionEquation ChiRightRestriction
  ChiRightReturnIdentity ChiRightUnrestriction ChiRightUnrestrictionOfMap ChiRightUnrestrictionPrecomposition
  ChiRightUnrestrictionPullback ChiRightUnrestrictionPullbackUnit.
Import ListNotations.

Section SectionPath.
Context (variance : sign) (side : side) (E X p T u u' ell V h : tm).
Local Abbreviation R := (Rsg variance side E X p T u u' ell).
Local Abbreviation U := (gen R 0).
Local Abbreviation pi := (gen R 1).
Local Abbreviation H := (restricted_chi_right variance side E X p T u u' ell V h).
Local Abbreviation H0 := (gen H 0).
Local Abbreviation q := (gen H 1).
Local Abbreviation rho := (chi_right_restriction variance side E X p T u u' ell V h).
Local Abbreviation D := (pull_sg V U T h pi).
Local Abbreviation f := (right_unrestriction_pullback_section_map variance side E X p T u u' ell V h).
Local Abbreviation g := (right_unrestriction_pullback_map variance side E X p T u u' ell V h).
Local Abbreviation coord := (right_unrestriction_pullback_section_square variance side E X p T u u' ell V h).
Local Abbreviation evaluated := (right_unrestriction_of_map variance side E X p T u u' ell V h H0 q rho coord).
Local Abbreviation returned := (right_restriction_return variance side E X p T u u' ell V h).
Local Abbreviation composite := (thenm H0 (gen D 0) H0 f g).

Definition right_unrestriction_universal_comparison_type := eqm H0 H0 evaluated returned.
Definition right_unrestriction_section_from_universal path :=
  chain_three_maps H0 H0 composite evaluated returned (id_ob H0)
    (right_unrestriction_pullback_section_evaluation variance side E X p T u u' ell V h)
    path (right_return_identity variance side E X p T u u' ell V h).
Theorem right_unrestriction_section_from_universal_typed Sigma Gamma path :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma E star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma p (mapT E X)) -> derivable Sigma (j_tm Gamma T star) ->
  derivable Sigma (j_tm Gamma u (mapT T E)) -> derivable Sigma (j_tm Gamma u' (mapT T E)) ->
  derivable Sigma (j_tm Gamma ell (arrv variance side T E u u')) ->
  derivable Sigma (j_tm Gamma V star) -> derivable Sigma (j_tm Gamma h (mapT V T)) ->
  derivable Sigma (j_tm Gamma path right_unrestriction_universal_comparison_type) ->
  derivable Sigma (j_tm Gamma (right_unrestriction_section_from_universal path)
    (right_unrestriction_section_type variance side E X p T u u' ell V h)).
Proof.
  intros registry E_type X_type p_type T_type u_type u'_type ell_type V_type h_type path_type.
  destruct (right_unrestriction_pullback_section_data_typed variance side E X p T u u' ell V h Sigma Gamma
    registry E_type X_type p_type T_type u_type u'_type ell_type V_type h_type)
    as (H_type & D_type & f_type & g_type & evaluation).
  pose proof (right_return_identity_typed variance side E X p T u u' ell V h Sigma Gamma
    registry E_type X_type p_type T_type u_type u'_type ell_type V_type h_type) as identity_return.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry path_type)) as formed.
  destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ formed) as (_ & evaluated_type & returned_type & _).
  pose proof (thenm_typed Sigma Gamma H0 (gen D 0) H0 f g H_type D_type H_type f_type g_type) as composite_type.
  pose proof (object_identity_typed Sigma Gamma H0 H_type) as id_type.
  exact (chain_three_maps_typed Sigma Gamma H0 H0 composite evaluated returned (id_ob H0) _ _ _
    H_type H_type composite_type evaluated_type returned_type id_type evaluation path_type identity_return).
Qed.
End SectionPath.
