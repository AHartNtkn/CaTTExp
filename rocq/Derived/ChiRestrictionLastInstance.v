(* The last χ comparison on the two cones over a map of arrow domains. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CompleteSubstitution ConeSubstitution FibrationUnaryWhiskering NamedTermSubstitution
  PasteSubstitution Presupposition ProductProjectionTyping PullbackLiftTotalArrow
  RunSound SelfPullDataSubstitution SelfPullSupportingCoherences SubstitutionJudgment TermFormation UnaryArrowTransport UnaryMapEquations UnaryWhiskeringEquations.
From CaTTExp.Derived Require Import ChiRestrictionEquation ChiRestrictionLast.
Import ListNotations.
Local Abbreviation v := var.

Local Definition prefix_context variance side := tel_ctx (ChiRestrictionEquation.precompose_parameters variance side).
Local Abbreviation prefix_comparison := ChiRestrictionEquation.chi_precompose_comparison.
Local Abbreviation prefix_type := ChiRestrictionEquation.precompose_type.

Local Lemma prefix_template variance side :
  derivable [] (j_tm (prefix_context variance side)
    (prefix_comparison variance side (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0))
    (prefix_type variance side (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0))).
Proof.
  destruct variance, side; apply (run_sound [] 65 [] _ ChiRestrictionEquation.empty_context); vm_compute; reflexivity.
Qed.

Local Lemma prefix_comparison_typed Sigma Gamma variance side W V T E t h u u' a :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma V star) ->
  derivable Sigma (j_tm Gamma T star) -> derivable Sigma (j_tm Gamma E star) ->
  derivable Sigma (j_tm Gamma t (mapT W V)) -> derivable Sigma (j_tm Gamma h (mapT V T)) ->
  derivable Sigma (j_tm Gamma u (mapT T E)) -> derivable Sigma (j_tm Gamma u' (mapT T E)) ->
  derivable Sigma (j_tm Gamma a (arrv variance side T E u u')) ->
  derivable Sigma (j_tm Gamma (prefix_comparison variance side W V T E t h u u' a)
    (prefix_type variance side W V T E t h u u' a)).
Proof.
  intros registry W_type V_type T_type E_type t_type h_type u_type u'_type a_type.
  pose proof (derivable_registry_extension [] Sigma _ (prefix_template variance side)) as template.
  assert (input : derivable Sigma (j_sub Gamma [a; u'; u; h; t; E; T; V; W] (prefix_context variance side))).
  { apply substitution_iff. split; [exact (term_context _ _ _ _ template)|].
    unfold prefix_context, ChiRestrictionEquation.precompose_parameters.
    destruct variance; repeat (apply arguments_ext_iff; split; [|assumption]);
      apply arguments_empty_iff; exact (term_context _ _ _ _ W_type). }
  pose proof (substitute_complete_term Sigma registry _ _ _ _ _ input template) as result.
  unfold ChiRestrictionEquation.precompose_type, moved_prefix_equality in result.
  rewrite subst_eqT, FibrationUnaryWhiskering.whisker_type_substitution in result.
  unfold ChiRestrictionEquation.chi_precompose_comparison in result.
  rewrite subst_gencoh in result. cbn [sub_args map] in result.
  destruct variance;
    cbn [ChiRestrictionEquation.move PullbackLiftTotalArrow.move_lift_leg] in result;
    rewrite move_unary_arrow_substitution, !UnaryWhiskeringEquations.pre_lift_cell_substitution,
      !subst_assoc3, !subst_thenm in result; exact result.
Qed.

Section Restricted.
Context (variance : sign) (side : side) (E X p T u u' a V h W t z w : tm).
Local Abbreviation restricted := (fun f => thenm V T E h f).
Local Abbreviation before := (fun f => thenm W V E t (restricted f)).
Local Abbreviation composite := (thenm W V T t h).
Local Abbreviation after := (fun f => thenm W T E composite f).
Local Abbreviation path := (fun f => assoc3 W V T E t h f).
Local Abbreviation end_path := (reflT (mapT W E) z).
Local Abbreviation restricted_arrow := (pre_lift_cell variance side V T E h u u' a).
Local Abbreviation double_prefix := (pre_lift_cell variance side W V E t (restricted u) (restricted u') restricted_arrow).
Local Abbreviation single_prefix := (pre_lift_cell variance side W T E composite u u' a).
Local Abbreviation prefix_path := (prefix_comparison variance side W V T E t h u u' a).

Local Lemma prefix_type_shape :
  prefix_type variance side W V T E t h u u' a =
  moved_prefix_equality variance side W E (before u) (before u') (after u) (after u')
    (path u) (path u') double_prefix single_prefix.
Proof. unfold ChiRestrictionEquation.precompose_type. reflexivity. Qed.

Definition chi_restriction_last_witness :=
  last_cone_equation_comparison variance side W E X p (before u) (before u') z (after u) (after u') z
    (path u) (path u') end_path double_prefix w single_prefix prefix_path.
Definition right_restriction_last_comparison_type :=
  last_cone_equation_type variance side W E X p (before u) (before u') z (after u) (after u') z
    (path u) (path u') end_path double_prefix w single_prefix prefix_path.

Theorem chi_restriction_last_typed Sigma Gamma :
  definitions_ok Sigma -> derivable Sigma (j_tm Gamma E star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma p (mapT E X)) -> derivable Sigma (j_tm Gamma T star) ->
  derivable Sigma (j_tm Gamma u (mapT T E)) -> derivable Sigma (j_tm Gamma u' (mapT T E)) ->
  derivable Sigma (j_tm Gamma a (arrv variance side T E u u')) ->
  derivable Sigma (j_tm Gamma V star) -> derivable Sigma (j_tm Gamma h (mapT V T)) ->
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma t (mapT W V)) ->
  derivable Sigma (j_tm Gamma z (mapT W E)) ->
  derivable Sigma (j_tm Gamma w (arrv variance side W E (before u') z)) ->
  derivable Sigma (j_tm Gamma chi_restriction_last_witness right_restriction_last_comparison_type).
Proof.
  intros registry E_type X_type p_type T_type u_type u'_type a_type V_type h_type W_type t_type z_type w_type.
  pose proof (thenm_typed Sigma Gamma V T E h u V_type T_type E_type h_type u_type) as u_restricted.
  pose proof (thenm_typed Sigma Gamma V T E h u' V_type T_type E_type h_type u'_type) as u'_restricted.
  pose proof (thenm_typed Sigma Gamma W V T t h W_type V_type T_type t_type h_type) as composite_type.
  pose proof (pre_lift_cell_typed Sigma Gamma variance side V T E h u u' a
    registry V_type T_type E_type h_type u_type u'_type a_type) as restrict_a.
  unfold chi_restriction_last_witness, right_restriction_last_comparison_type.
  apply last_cone_equation_comparison_typed; try assumption.
  - exact (thenm_typed Sigma Gamma W V E t _ W_type V_type E_type t_type u_restricted).
  - exact (thenm_typed Sigma Gamma W V E t _ W_type V_type E_type t_type u'_restricted).
  - exact (thenm_typed Sigma Gamma W T E composite u W_type T_type E_type composite_type u_type).
  - exact (thenm_typed Sigma Gamma W T E composite u' W_type T_type E_type composite_type u'_type).
  - exact (assoc3_typed Sigma Gamma W V T E t h u W_type V_type T_type E_type t_type h_type u_type).
  - exact (assoc3_typed Sigma Gamma W V T E t h u' W_type V_type T_type E_type t_type h_type u'_type).
  - exact (unary_map_refl_typed Sigma Gamma W E z W_type E_type z_type).
  - exact (pre_lift_cell_typed Sigma Gamma variance side W V E t _ _ restricted_arrow
      registry W_type V_type E_type t_type u_restricted u'_restricted restrict_a).
  - exact (pre_lift_cell_typed Sigma Gamma variance side W T E composite u u' a
      registry W_type T_type E_type composite_type u_type u'_type a_type).
  - rewrite <- prefix_type_shape.
    exact (prefix_comparison_typed Sigma Gamma variance side W V T E t h u u' a
      registry W_type V_type T_type E_type t_type h_type u_type u'_type a_type).
Qed.
End Restricted.
