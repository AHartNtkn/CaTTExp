(* Unrestrict a right cone supplied as a map to its universal carrier. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import JudgmentPresentations SubstitutionJudgment TermFormation.
From CaTTExp.Derived Require Import ChiForwardNaturality ChiRightRestrictionPoint ChiConeStructures ChiRestrictionEquation ChiRightConePrecomposition ChiRightRestriction ChiRightRestrictionNaturality
  ChiRightUnrestriction ChiRightUnrestrictionCoordinateCongruence.
Import ListNotations.

Section Unrestrict.
Context (variance : sign) (side : side) (E X p T u u' ell V h W t j : tm).
Local Abbreviation R := (Rsg variance side E X p T u u' ell).
Local Abbreviation U := (gen R 0).
Local Abbreviation H := (restricted_chi_right variance side E X p T u u' ell V h).
Local Abbreviation s := (gen R 1).
Local Abbreviation z := (gen R 2).
Local Abbreviation m := (gen R 3).
Local Abbreviation k := (gen R 4).
Local Abbreviation r := (gen R 5).
Local Abbreviation args := (precomposed_right_fields variance side W U E X T j p u u' ell s z m k r).
Local Definition original_coordinate := thenm W U T j s.

Definition right_unrestriction_of_map coordinate :=
  right_unrestriction_at_cone variance side W E X p T u u' ell V h t original_coordinate coordinate
    (precomposed_right_total W U E j z)
    (precomposed_right_first variance side W U E T j u s z m)
    (precomposed_right_second variance side W U E X T j p u' s z k)
    (precomposed_right_equation variance side W U E X T j p u u' ell s z m k r).

Local Lemma generated_cone_typed Sigma Gamma :
  signature_over Sigma Gamma Last (entries R) ->
  derivable Sigma (j_args Gamma [r;k;m;z;s;U] (sg_ctx (entries R))).
Proof.
  intro signed.
  pose proof (generated_structure_typed Sigma Gamma Last _ signed) as generated.
  change (derivable Sigma (j_args Gamma (gens R) (sg_ctx (entries R)))) in generated.
  pose proof (ChiRightRestrictionNaturality.right_cone_widths variance side E X p T u u' ell) as (size & _).
  assert (generators : gens R = [r;k;m;z;s;U]) by (unfold gens; now rewrite size).
  now rewrite generators in generated.
Qed.

Local Lemma generated_carrier_typed Sigma Gamma :
  derivable Sigma (j_args Gamma [r;k;m;z;s;U] (sg_ctx (entries R))) ->
  derivable Sigma (j_tm Gamma U star).
Proof.
  intro generated.
  destruct (read_right_cone Sigma Gamma variance side E X p T u u' ell U s z m k r generated)
    as (left_fields & _).
  exact (Logic.proj1 (read_left_cone Sigma Gamma variance side E T u U s z m left_fields)).
Qed.

Theorem right_unrestriction_of_map_typed Sigma Gamma coordinate :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma E star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma p (mapT E X)) -> derivable Sigma (j_tm Gamma T star) ->
  derivable Sigma (j_tm Gamma u (mapT T E)) -> derivable Sigma (j_tm Gamma u' (mapT T E)) ->
  derivable Sigma (j_tm Gamma ell (arrv variance side T E u u')) ->
  derivable Sigma (j_tm Gamma V star) -> derivable Sigma (j_tm Gamma W star) ->
  derivable Sigma (j_tm Gamma h (mapT V T)) ->
  derivable Sigma (j_tm Gamma t (mapT W V)) ->
  derivable Sigma (j_tm Gamma j (mapT W U)) ->
  derivable Sigma (j_tm Gamma coordinate (eqm W T (thenm W V T t h) original_coordinate)) ->
  derivable Sigma (j_tm Gamma (right_unrestriction_of_map coordinate) (mapT W (gen H 0))).
Proof.
  intros registry E_type X_type p_type T_type u_type u'_type ell_type V_type W_type h_type t_type j_type coord_type.
  destruct (chi_right_structure Sigma Gamma variance side E X p T u u' ell
    registry E_type X_type p_type T_type u_type u'_type ell_type) as (signed & _).
  pose proof (generated_cone_typed Sigma Gamma signed) as generated.
  pose proof (generated_carrier_typed Sigma Gamma generated) as U_type.
  pose proof (precomposed_right_fields_typed variance side W U E X T j p u u' ell s z m k r Sigma Gamma
    registry W_type U_type E_type X_type T_type j_type p_type u_type u'_type ell_type generated) as fields.
  unfold right_unrestriction_of_map.
  eapply right_unrestriction_at_cone_typed; try assumption.
Qed.
Definition right_unrestriction_of_map_coordinate_congruence x y path :=
  right_unrestriction_coordinate_congruence variance side W E X p T u u' ell V h t original_coordinate
    (precomposed_right_total W U E j z)
    (precomposed_right_first variance side W U E T j u s z m)
    (precomposed_right_second variance side W U E X T j p u' s z k)
    (precomposed_right_equation variance side W U E X T j p u u' ell s z m k r) x y path.

Theorem right_unrestriction_of_map_coordinate_congruence_typed Sigma Gamma x y path :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma E star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma p (mapT E X)) -> derivable Sigma (j_tm Gamma T star) ->
  derivable Sigma (j_tm Gamma u (mapT T E)) -> derivable Sigma (j_tm Gamma u' (mapT T E)) ->
  derivable Sigma (j_tm Gamma ell (arrv variance side T E u u')) ->
  derivable Sigma (j_tm Gamma V star) -> derivable Sigma (j_tm Gamma W star) ->
  derivable Sigma (j_tm Gamma h (mapT V T)) ->
  derivable Sigma (j_tm Gamma t (mapT W V)) ->
  derivable Sigma (j_tm Gamma j (mapT W U)) ->
  derivable Sigma (j_tm Gamma path (eqq W T (thenm W V T t h) original_coordinate x y)) ->
  derivable Sigma (j_tm Gamma (right_unrestriction_of_map_coordinate_congruence x y path)
    (eqm W (gen H 0) (right_unrestriction_of_map x) (right_unrestriction_of_map y))).
Proof.
  intros registry E_type X_type p_type T_type u_type u'_type ell_type V_type W_type h_type t_type j_type compared.
  destruct (chi_right_structure Sigma Gamma variance side E X p T u u' ell
    registry E_type X_type p_type T_type u_type u'_type ell_type) as (signed & _).
  pose proof (generated_cone_typed Sigma Gamma signed) as generated.
  pose proof (generated_carrier_typed Sigma Gamma generated) as U_type.
  pose proof (precomposed_right_fields_typed variance side W U E X T j p u u' ell s z m k r Sigma Gamma
    registry W_type U_type E_type X_type T_type j_type p_type u_type u'_type ell_type generated) as fields.
  unfold right_unrestriction_of_map_coordinate_congruence, right_unrestriction_of_map.
  eapply right_unrestriction_coordinate_congruence_typed; eassumption.
Qed.
End Unrestrict.
