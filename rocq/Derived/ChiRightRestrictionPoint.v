From CaTTExp.Derived Require Import ChiRightEquationTransport.
(* Reindex the fields of an arbitrary typed right cone. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CompleteSubstitution FibrationSubstitution FibrationUnaryWhiskering GenericTemplateInstantiation
  JudgmentPresentations LiftCarrierFormation PasteSubstitution Presupposition SourceSubstitution SubstitutionJudgment TermFormation UnaryWhiskeringEquations.
From CaTTExp.Derived Require Import ChiConeStructures ChiForwardNaturality ChiLeftRestriction
  ChiRestrictionEquation ChiRestrictionTermSubstitution ChiRightConeTyping ChiRightRestriction.
Import ListNotations.
Local Abbreviation v := var.

Lemma read_right_cone Sigma Gamma variance side E X p T u u' a W t z m k r :
  derivable Sigma (j_args Gamma [r; k; m; z; t; W] (sg_ctx (entries (Rsg variance side E X p T u u' a)))) ->
  derivable Sigma (j_args Gamma [m; z; t; W] (sg_ctx (entries (Lsg variance side T E u)))) /\
  derivable Sigma (j_tm Gamma k (right_cone_base_type variance side E X p T u' W t z)) /\
  derivable Sigma (j_tm Gamma r (right_cone_comparison_type variance side E X p T u u' a W t z m k)).
Proof.
  rewrite right_cone_context_shape. intro input.
  apply arguments_ext_iff in input as [tail r_type]. apply arguments_ext_iff in tail as [source k_type].
  rewrite right_cone_base_type_substitution in k_type.
  rewrite right_cone_comparison_type_substitution in r_type.
  change 4 with (length [m; z; t; W]) in k_type.
  change 5 with (length [k; m; z; t; W]) in r_type.
  rewrite !(SourceSubstitution.subst_args_cancel_wk [m; z; t; W]) in k_type.
  rewrite !(SourceSubstitution.subst_args_cancel_wk [k; m; z; t; W]) in r_type.
  split; [exact source|]. split; [exact k_type|].
  exact r_type.
Qed.

Theorem chi_right_restriction_point_typed Sigma Gamma variance side E X p T u u' a V h W t z m k r :
  let R := Rsg variance side E X p T u u' a in
  let m' := restrict_m variance side E T u V h W t z m in
  let k' := restrict_k variance side E X p T u' V h W t z k in
  let r' := cone_comparison variance side E X p T u u' a V h W t z m k r in
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma E star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma p (mapT E X)) -> derivable Sigma (j_tm Gamma T star) ->
  derivable Sigma (j_tm Gamma u (mapT T E)) -> derivable Sigma (j_tm Gamma u' (mapT T E)) ->
  derivable Sigma (j_tm Gamma a (arrv variance side T E u u')) ->
  derivable Sigma (j_tm Gamma V star) -> derivable Sigma (j_tm Gamma h (mapT V T)) ->
  derivable Sigma (j_args Gamma [r; k; m; z; t; W]
    (sg_ctx (entries (restricted_chi_right variance side E X p T u u' a V h)))) ->
  derivable Sigma (j_args Gamma [r'; k'; m'; z; thenm W V T t h; W] (sg_ctx (entries R))).
Proof.
  intros R m' k' r' registry E_type X_type p_type T_type u_type u'_type a_type V_type h_type input.
  destruct (read_right_cone Sigma Gamma variance side E X p V (thenm V T E h u) (thenm V T E h u')
    (pre_lift_cell variance side V T E h u u' a) W t z m k r input) as (source & k_type & r_type).
  destruct (read_left_cone Sigma Gamma variance side E V (thenm V T E h u) W t z m source)
    as (W_type & t_type & z_type & m_type).
  set (args := [r; k; m; z; t; W; h; V; a; u'; u; T; p; X; E]).
  pose proof (derivable_registry_extension [] Sigma _ (cone_context_typed variance side)) as context.
  assert (parameters : derivable Sigma (j_sub Gamma args (ChiRightRestriction.cone_context variance side))).
  { apply substitution_iff. split; [exact context|].
    unfold args, ChiRightRestriction.cone_context, cone_parameters, arrow_parameters.
    apply arguments_ext_iff. split.
    2: { change [k; m; z; t; W; h; V; a; u'; u; T; p; X; E] with
           (rev [E; X; p; T; u; u'; a; V; h; W; t; z; m; k]).
         rewrite template_lower_instance, right_cone_comparison_type_substitution.
         rewrite UnaryWhiskeringEquations.pre_lift_cell_substitution, !subst_thenm. exact r_type. }
    destruct variance, side.
    all: apply arguments_ext_iff; split; [|exact k_type].
    all: apply arguments_ext_iff; split; [|exact m_type].
    all: apply arguments_ext_iff; split; [|exact z_type].
    all: apply arguments_ext_iff; split; [|exact t_type].
    all: apply arguments_ext_iff; split; [|exact W_type].
    all: apply arguments_ext_iff; split; [|exact h_type].
    all: apply arguments_ext_iff; split; [|exact V_type].
    all: apply arguments_ext_iff; split; [|exact a_type].
    all: apply arguments_ext_iff; split; [|exact u'_type].
    all: apply arguments_ext_iff; split; [|exact u_type].
    all: apply arguments_ext_iff; split; [|exact T_type].
    all: apply arguments_ext_iff; split; [|exact p_type].
    all: apply arguments_ext_iff; split; [|exact X_type].
    all: apply arguments_ext_iff; split; [|exact E_type].
    all: apply arguments_empty_iff; exact (term_context _ _ _ _ E_type). }
  set (cmp := cone_comparison variance side (v 14) (v 13) (v 12) (v 11) (v 10) (v 9) (v 8)
    (v 7) (v 6) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0)).
  pose proof (derivable_registry_extension [] Sigma _ (cone_comparison_typed variance side)) as template.
  pose proof (substitute_complete_term Sigma registry _ _ _ _ _ parameters template) as comparison.
  assert (extended : derivable Sigma (j_sub Gamma ((cmp[! args]) :: args) (ChiRightRestriction.extended_cone_context variance side))).
  { apply substitution_iff. split.
    - exact (derivable_registry_extension [] Sigma _ (ChiRightRestriction.extended_cone_context_typed variance side)).
    - unfold ChiRightRestriction.extended_cone_context. apply arguments_ext_iff. split; [|exact comparison].
      exact (Logic.proj2 (Logic.proj1 (substitution_iff Sigma _ _ _) parameters)). }
  pose proof (derivable_registry_extension [] Sigma _ (ChiRightRestriction.lift_template_typed variance side)) as lifted.
  pose proof (substitute_complete_term Sigma registry _ _ _ _ _ extended lifted) as result.
  unfold ChiRightRestriction.lift_template in result. cbv zeta in result.
  rewrite SelfPullSubstitution.subst_mapT in result.
  cbn [sub tr_tm] in result. fold sub sub_sg in result. cbn [sub_args map] in result.
  rewrite !rsg_substitution, restrict_m_substitution, restrict_k_substitution, subst_thenm in result.
  unfold cmp in result. rewrite cone_comparison_substitution in result.
  assert (exact_lift : derivable Sigma (j_tm Gamma (lft R [r'; k'; m'; z; thenm W V T t h; W] 0) (mapT W (gen R 0))))
     by exact result.
  clear result. rename exact_lift into result.
  apply term_derivation_iff in result as (ps & row & premises).
  destruct (lift_rule_inputs _ _ _ _ _ _ _ row premises) as (_ & _ & _ & fields). exact fields.
Qed.

Definition right_restriction_at_cone variance side E X p T u u' a V h W t z m k r :=
  lft (Rsg variance side E X p T u u' a)
    [cone_comparison variance side E X p T u u' a V h W t z m k r;
     restrict_k variance side E X p T u' V h W t z k; restrict_m variance side E T u V h W t z m;
     z; thenm W V T t h; W] 0.

Lemma right_restriction_at_cone_substitution f variance side E X p T u u' a V h W t z m k r :
  sub f (right_restriction_at_cone variance side E X p T u u' a V h W t z m k r) =
  right_restriction_at_cone variance side (sub f E) (sub f X) (sub f p) (sub f T) (sub f u) (sub f u')
    (sub f a) (sub f V) (sub f h) (sub f W) (sub f t) (sub f z) (sub f m) (sub f k) (sub f r).
Proof.
  unfold right_restriction_at_cone.
  assert (sub_lift : forall Q args, sub f (lft Q args 0) = lft (sub_sg f Q) (sub_args f args) 0) by reflexivity.
  rewrite sub_lift. cbn [sub_args map].
  now rewrite rsg_substitution, cone_comparison_substitution, restrict_k_substitution,
    restrict_m_substitution, subst_thenm.
Qed.

Local Lemma generic_restriction_at_generators variance side :
  let R := ChiRightRestriction.generic_restricted variance side in
  ChiRightRestriction.generic_restriction variance side =
  right_restriction_at_cone variance side (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0)
    (gen R 0) (gen R 1) (gen R 2) (gen R 3) (gen R 4) (gen R 5).
Proof.
  cbv zeta. unfold ChiRightRestriction.generic_restriction, ChiRightRestriction.lift_template.
  cbv zeta.
  unfold right_restriction_at_cone.
  cbn [sub tr_tm]. fold sub sub_sg.
  cbn [sub_args map].
  rewrite rsg_substitution, restrict_m_substitution, restrict_k_substitution, subst_thenm.
  rewrite cone_comparison_substitution.
  reflexivity.
Qed.

Lemma right_restriction_at_generators variance side E X p T u u' a V h :
  let R := restricted_chi_right variance side E X p T u u' a V h in
  chi_right_restriction variance side E X p T u u' a V h =
  right_restriction_at_cone variance side E X p T u u' a V h
    (gen R 0) (gen R 1) (gen R 2) (gen R 3) (gen R 4) (gen R 5).
Proof.
  cbv zeta. unfold chi_right_restriction.
  rewrite generic_restriction_at_generators, right_restriction_at_cone_substitution.
  cbn [sub tr_tm]. fold sub_sg. unfold ChiRightRestriction.generic_restricted.
  now rewrite ChiRightRestriction.restricted_chi_right_substitution.
Qed.
