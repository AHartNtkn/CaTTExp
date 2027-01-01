(* The total coordinate of the right restriction is preserved by its carrier lift. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import JudgmentPresentations SourceSubstitution SubstitutionJudgment TermFormation TypedRenaming.
From CaTTExp.Derived Require Import ChiConeStructures ChiForwardNaturality ChiRestrictionEquation ChiRightConeTopChange
  ChiRightConeTyping ChiRightRestriction ChiRightRestrictionNaturality ChiRightRestrictionPoint ChiSourceChange
  ChiRightUnrestriction LastMapNaturality LastRelativeMapNaturality.
Import ListNotations.
Local Abbreviation v := var.

Section TotalCoordinate.
Context (variance : sign) (side : side) (E X p T u u' a : tm).
Local Abbreviation R := (Rsg variance side E X p T u u' a).
Local Definition frame := sg_ctx (entries R).

Local Lemma total_frame_typed Sigma Gamma :
  derivable Sigma (j_ctx (frame ++ Gamma)) ->
  derivable Sigma (j_tm (frame ++ Gamma) (v 3) (mapT (v 5) (wk 6 E))).
Proof.
  intro context.
  replace (wk 6 E) with (wk 4 (wk 2 E)) by now rewrite wk_add.
  change (derivable Sigma (j_tm (frame ++ Gamma) (v 3) (wk_ty 4 (mapT (v 1) (wk 2 E))))).
  apply variable_derivable; [exact context|].
  unfold frame. rewrite right_cone_context_shape, ChiSourceChange.left_chi_shape.
  reflexivity.
Qed.

Definition right_total_beta W t z m k r :=
  let args := [r; k; m; z; t; W] in natural_last_map R args (gens R) (lifts R args 6) E (v 3).

Theorem right_total_beta_typed Sigma Gamma W t z m k r :
  definitions_ok Sigma -> derivable Sigma (j_tm Gamma E star) ->
  signature_over Sigma Gamma Last (entries R) ->
  derivable Sigma (j_args Gamma [r; k; m; z; t; W] frame) ->
  derivable Sigma (j_tm Gamma (right_total_beta W t z m k r)
    (eqm W E (thenm W (gen R 0) E (lft R [r; k; m; z; t; W] 0) (gen R 2)) z)).
Proof.
  intros registry E_type signature fields.
  destruct (read_right_cone Sigma Gamma variance side E X p T u u' a W t z m k r fields) as (source & _ & _).
  destruct (read_left_cone Sigma Gamma variance side E T u W t z m source) as (_ & _ & z_type & _).
  pose proof (Logic.proj1 (signature_over_iff Sigma Gamma Last (entries R)) signature) as formed.
  pose proof (Forall_inv (Forall_inv_tail formed)) as context.
  pose proof (total_frame_typed Sigma Gamma context) as relative.
  destruct (right_cone_carrier_shape variance side E X p T u u' a) as (shape & _).
  destruct (ChiRightRestrictionNaturality.right_cone_widths variance side E X p T u u' a) as (width & mor_width).
  set (args := [r; k; m; z; t; W]).
  pose proof (last_relative_map_naturality (firstn 5 (entries R)) Sigma Gamma args E (v 3) registry) as natural.
  cbv zeta in natural. rewrite shape, width, mor_width in natural.
  pose proof (natural (right_cone_operations variance side E X p T u u' a) signature fields E_type z_type relative) as beta.
  assert (generators : gens R = [gen R 5; gen R 4; gen R 3; gen R 2; gen R 1; gen R 0])
    by (unfold gens; now rewrite width).
  rewrite generators in beta. unfold args in beta.
  unfold right_total_beta. cbv zeta. rewrite generators. exact beta.
Qed.
End TotalCoordinate.

Section Restriction.
Context (variance : sign) (side : side) (E X p T u u' ell V h : tm).
Local Abbreviation R := (Rsg variance side E X p T u u' ell).
Local Abbreviation H := (restricted_chi_right variance side E X p T u u' ell V h).
Local Abbreviation W := (gen H 0).
Local Abbreviation t := (gen H 1).
Local Abbreviation z := (gen H 2).
Local Abbreviation m := (gen H 3).
Local Abbreviation k := (gen H 4).
Local Abbreviation r := (gen H 5).
Local Abbreviation s := (thenm W V T t h).
Local Abbreviation rho := (chi_right_restriction variance side E X p T u u' ell V h).
Local Abbreviation rm := (restrict_m variance side E T u V h W t z m).
Local Abbreviation rk := (restrict_k variance side E X p T u' V h W t z k).
Local Abbreviation rr := (cone_comparison variance side E X p T u u' ell V h W t z m k r).
Definition right_restriction_total_coordinate := right_total_beta variance side E X p T u u' ell W s z rm rk rr.

Theorem right_restriction_total_coordinate_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma E star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma p (mapT E X)) -> derivable Sigma (j_tm Gamma T star) ->
  derivable Sigma (j_tm Gamma u (mapT T E)) -> derivable Sigma (j_tm Gamma u' (mapT T E)) ->
  derivable Sigma (j_tm Gamma ell (arrv variance side T E u u')) ->
  derivable Sigma (j_tm Gamma V star) -> derivable Sigma (j_tm Gamma h (mapT V T)) ->
  derivable Sigma (j_tm Gamma right_restriction_total_coordinate
    (eqm W E (thenm W (gen R 0) E rho (gen R 2)) z)).
Proof.
  intros registry E_type X_type p_type T_type u_type u'_type ell_type V_type h_type.
  destruct (chi_right_structure Sigma Gamma variance side E X p T u u' ell
    registry E_type X_type p_type T_type u_type u'_type ell_type) as (signed & _).
  pose proof (ChiRightUnrestriction.right_restriction_generators_typed variance side E X p T u u' ell V h
    Sigma Gamma registry E_type X_type p_type T_type u_type u'_type ell_type V_type h_type) as fields.
  pose proof (chi_right_restriction_point_typed Sigma Gamma variance side E X p T u u' ell V h W t z m k r
    registry E_type X_type p_type T_type u_type u'_type ell_type V_type h_type fields) as restricted.
  rewrite right_restriction_at_generators.
  exact (right_total_beta_typed variance side E X p T u u' ell Sigma Gamma W s z rm rk rr
    registry E_type signed restricted).
Qed.
End Restriction.
