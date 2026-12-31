(* The two directed fields of χ commute with changing the arrow domain. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CompleteSubstitution ConeSubstitution DirectedArrowEquality FibrationSubstitution
  FibrationUnaryWhiskering LiftArrowTransformEquations NamedTermSubstitution PasteSubstitution Presupposition PullbackConeBaseNaturality
  PullbackLiftTotalArrow RunSound SelfPullDataSubstitution SubstitutionJudgment TermFormation UnaryArrowTransport
  UnaryWhiskeringEquations.
From CaTTExp.Derived Require Import ChiConeAction ChiConeStructures ChiLeftRestriction ChiRestrictionEquation
  ChiRestrictionLast ChiRestrictionTermSubstitution ChiRightConeRebase.
Import ListNotations.
Local Abbreviation v := var.

Section Boundary.
Context (variance : sign) (side : side) (E X p T u u' a V h W t z w : tm).
Local Definition restricted_end f := thenm V T E h f.
Local Definition restricted_arrow := pre_lift_cell variance side V T E h u u' a.
Local Definition composite := thenm W V T t h.
Local Definition before f := thenm W V E t (restricted_end f).
Local Definition after f := thenm W T E composite f.
Local Definition boundary f := assoc3 W V T E t h f.
Local Definition moved_outgoing := restrict_m variance side E T u' V h W t z w.
Local Definition restricted_image :=
  chi_cone_arguments variance side E X p V (restricted_end u) (restricted_end u') restricted_arrow W t z w.
Local Definition original_image :=
  chi_cone_arguments variance side E X p T u u' a W composite z moved_outgoing.

Definition right_restriction_m_comparison_type :=
  eqT (arrv variance side W E (after u) z)
    (restrict_m variance side E T u V h W t z (nth 2 restricted_image (v 0)))
    (nth 2 original_image (v 0)).

Definition right_restriction_k_comparison_type :=
  eqT (right_cone_base_type variance side E X p T u' W composite z)
    (restrict_k variance side E X p T u' V h W t z (nth 1 restricted_image (v 0)))
    (nth 1 original_image (v 0)).

Local Definition double_prefix := pre_lift_cell variance side W V E t (restricted_end u) (restricted_end u') restricted_arrow.
Local Definition single_prefix := pre_lift_cell variance side W T E composite u u' a.
Local Definition right_restriction_m_comparison :=
  ChiRestrictionLast.m_comparison variance side W E (before u) (before u') z (after u) (after u') z
    (boundary u) (boundary u') (reflT (mapT W E) z) double_prefix w single_prefix
    (ChiRestrictionEquation.chi_precompose_comparison variance side W V T E t h u u' a).

Local Definition right_restriction_k_comparison :=
  ChiRestrictionLast.k_comparison variance side W E X p (before u') z (after u') z
    (boundary u') (reflT (mapT W E) z) w.
End Boundary.

Local Lemma restrict_k_substitution f variance side E X p T u V h W t z k :
  sub f (restrict_k variance side E X p T u V h W t z k) =
  restrict_k variance side (sub f E) (sub f X) (sub f p) (sub f T) (sub f u) (sub f V) (sub f h)
    (sub f W) (sub f t) (sub f z) (sub f k).
Proof.
  unfold restrict_k, ChiRestrictionEquation.source, ChiRestrictionEquation.target,
    ChiRestrictionEquation.posted_reassociate, ChiRestrictionEquation.reassociate, ChiRestrictionEquation.final_path,
    ChiRestrictionEquation.post_path, ChiRestrictionEquation.projected,
    ChiRestrictionEquation.restrict, ChiRestrictionEquation.tt_, PullbackLiftTotalArrow.move_lift_leg.
  destruct variance; rewrite move_unary_arrow_substitution, !PullbackConeBaseNaturality.unary_post_path_substitution,
    !subst_thenm, subst_assoc3, subst_reflT; reflexivity.
Qed.

Local Lemma images_substitution f variance side E X p T u u' a V h W t z w :
  sub_args f (restricted_image variance side E X p T u u' a V h W t z w) =
    restricted_image variance side (sub f E) (sub f X) (sub f p) (sub f T) (sub f u) (sub f u') (sub f a)
      (sub f V) (sub f h) (sub f W) (sub f t) (sub f z) (sub f w) /\
  sub_args f (original_image variance side E X p T u u' a V h W t z w) =
    original_image variance side (sub f E) (sub f X) (sub f p) (sub f T) (sub f u) (sub f u') (sub f a)
      (sub f V) (sub f h) (sub f W) (sub f t) (sub f z) (sub f w).
Proof.
  unfold restricted_image, original_image, restricted_end, restricted_arrow, composite, moved_outgoing.
  rewrite !chi_cone_arguments_substitution, !subst_thenm, restrict_m_substitution,
    UnaryWhiskeringEquations.pre_lift_cell_substitution. split; reflexivity.
Qed.

Local Lemma image_nth_substitution f variance side E X p T u u' a V h W t z w i :
  i < 6 ->
  sub f (nth i (restricted_image variance side E X p T u u' a V h W t z w) (v 0)) =
    nth i (restricted_image variance side (sub f E) (sub f X) (sub f p) (sub f T) (sub f u) (sub f u') (sub f a)
      (sub f V) (sub f h) (sub f W) (sub f t) (sub f z) (sub f w)) (v 0) /\
  sub f (nth i (original_image variance side E X p T u u' a V h W t z w) (v 0)) =
    nth i (original_image variance side (sub f E) (sub f X) (sub f p) (sub f T) (sub f u) (sub f u') (sub f a)
      (sub f V) (sub f h) (sub f W) (sub f t) (sub f z) (sub f w)) (v 0).
Proof.
  intros inside.
  destruct (images_substitution f variance side E X p T u u' a V h W t z w) as [left right].
  split.
  - rewrite <- left. unfold sub_args.
    rewrite <- (map_nth (sub f) (restricted_image variance side E X p T u u' a V h W t z w) (v 0) i).
    apply nth_indep. rewrite length_map. exact inside.
  - rewrite <- right. unfold sub_args.
    rewrite <- (map_nth (sub f) (original_image variance side E X p T u u' a V h W t z w) (v 0) i).
    apply nth_indep. rewrite length_map. exact inside.
Qed.

Local Lemma right_restriction_m_type_substitution f variance side E X p T u u' a V h W t z w :
  sub_ty f (right_restriction_m_comparison_type variance side E X p T u u' a V h W t z w) =
  right_restriction_m_comparison_type variance side (sub f E) (sub f X) (sub f p) (sub f T)
    (sub f u) (sub f u') (sub f a) (sub f V) (sub f h) (sub f W) (sub f t) (sub f z) (sub f w).
Proof.
  unfold right_restriction_m_comparison_type, after, composite.
  destruct (image_nth_substitution f variance side E X p T u u' a V h W t z w 2 ltac:(repeat constructor)) as [m m'].
  rewrite subst_eqT, FibrationUnaryWhiskering.whisker_type_substitution, !subst_thenm, restrict_m_substitution, m, m'.
  reflexivity.
Qed.

Local Lemma right_restriction_k_type_substitution f variance side E X p T u u' a V h W t z w :
  sub_ty f (right_restriction_k_comparison_type variance side E X p T u u' a V h W t z w) =
  right_restriction_k_comparison_type variance side (sub f E) (sub f X) (sub f p) (sub f T)
    (sub f u) (sub f u') (sub f a) (sub f V) (sub f h) (sub f W) (sub f t) (sub f z) (sub f w).
Proof.
  unfold right_restriction_k_comparison_type, composite.
  destruct (image_nth_substitution f variance side E X p T u u' a V h W t z w 1 ltac:(repeat constructor)) as [k k'].
  rewrite subst_eqT, right_cone_base_type_substitution, subst_thenm, restrict_k_substitution, k, k'.
  reflexivity.
Qed.

Local Definition parameters variance side :=
  tel_ctx (arrow_parameters variance side ++
    [star; mapT (v 9) (v 7); mapT (v 9) (v 0);
     arrv variance side (v 9) (v 0)
       (thenm (v 9) (v 7) (v 0) (v 10) (thenm (v 7) (v 3) (v 0) (v 8) (v 5))) (v 11)]).

Definition chi_restriction_m_witness variance side E (_X _p : tm) T u u' a V h W t z w :=
  right_restriction_m_comparison variance side E T u u' a V h W t z w.
Definition chi_restriction_k_witness variance side E X p T (_u : tm) u' (_a : tm) V h W t z w :=
  right_restriction_k_comparison variance side E X p T u' V h W t z w.

Local Definition m_template variance side :=
  chi_restriction_m_witness variance side (v 12) (v 11) (v 10) (v 9) (v 8) (v 7) (v 6)
    (v 5) (v 4) (v 3) (v 2) (v 1) (v 0).
Local Definition k_template variance side :=
  chi_restriction_k_witness variance side (v 12) (v 11) (v 10) (v 9) (v 8) (v 7) (v 6)
    (v 5) (v 4) (v 3) (v 2) (v 1) (v 0).

Local Lemma empty_context : derivable [] (j_ctx []).
Proof. eapply derive; [apply r_empty|constructor]. Qed.

Local Lemma parameters_typed variance side : derivable [] (j_ctx (parameters variance side)).
Proof. destruct variance, side; apply (run_sound [] 75 [] _ empty_context); vm_compute; reflexivity. Qed.

Local Lemma m_template_typed variance side :
  derivable [] (j_tm (parameters variance side) (m_template variance side)
    (right_restriction_m_comparison_type variance side (v 12) (v 11) (v 10) (v 9) (v 8) (v 7) (v 6)
      (v 5) (v 4) (v 3) (v 2) (v 1) (v 0))).
Proof.
  pose proof (parameters_typed variance side) as base.
  destruct variance, side; apply (run_sound [] 90 _ _ base); vm_compute; reflexivity.
Qed.

Local Lemma k_template_typed variance side :
  derivable [] (j_tm (parameters variance side) (k_template variance side)
    (right_restriction_k_comparison_type variance side (v 12) (v 11) (v 10) (v 9) (v 8) (v 7) (v 6)
      (v 5) (v 4) (v 3) (v 2) (v 1) (v 0))).
Proof.
  pose proof (parameters_typed variance side) as base.
  destruct variance, side; apply (run_sound [] 90 _ _ base); vm_compute; reflexivity.
Qed.

Local Lemma m_witness_substitution f variance side E X p T u u' a V h W t z w :
  sub f (chi_restriction_m_witness variance side E X p T u u' a V h W t z w) =
  chi_restriction_m_witness variance side (sub f E) (sub f X) (sub f p) (sub f T) (sub f u) (sub f u') (sub f a)
    (sub f V) (sub f h) (sub f W) (sub f t) (sub f z) (sub f w).
Proof.
  unfold chi_restriction_m_witness, right_restriction_m_comparison, ChiRestrictionLast.m_comparison.
  rewrite arrow_chain_substitution, composite_transport_substitution, compose_comparison_substitution.
  unfold ChiRestrictionLast.composition, ChiRestrictionLast.moved_pair, ChiRestrictionLast.moved_out,
    ChiRestrictionLast.moved_prefix, ChiRestrictionLast.move, ChiRestrictionLast.seq_,
    double_prefix, single_prefix, restricted_arrow, boundary, before, after, composite, restricted_end,
    ChiRestrictionEquation.chi_precompose_comparison.
  rewrite !ChiRightConeRebase.prefix_compose_substitution, !move_arrow_substitution,
    !ChiRightConeRebase.prefix_compose_substitution, !UnaryWhiskeringEquations.pre_lift_cell_substitution,
    !subst_thenm, !subst_assoc3, !subst_reflT, subst_gencoh. reflexivity.
Qed.

Local Lemma k_witness_substitution f variance side E X p T u u' a V h W t z w :
  sub f (chi_restriction_k_witness variance side E X p T u u' a V h W t z w) =
  chi_restriction_k_witness variance side (sub f E) (sub f X) (sub f p) (sub f T) (sub f u) (sub f u') (sub f a)
    (sub f V) (sub f h) (sub f W) (sub f t) (sub f z) (sub f w).
Proof.
  unfold chi_restriction_k_witness, right_restriction_k_comparison, ChiRestrictionLast.k_comparison.
  rewrite arrow_reverse_substitution, moved_arrow_post_substitution.
  unfold ChiRestrictionLast.mapped_out', ChiRestrictionLast.mapped_moved_out, ChiRestrictionLast.moved_out,
    ChiRestrictionLast.mapped_out, ChiRestrictionLast.move, ChiRestrictionLast.post,
    ChiRestrictionLast.on, ChiRestrictionLast.mr, ChiRestrictionLast.mc, ChiRestrictionLast.path,
    before, after, boundary, composite, restricted_end.
  rewrite !UnaryWhiskeringEquations.post_lift_cell_substitution, !move_arrow_substitution,
    !UnaryWhiskeringEquations.post_lift_cell_substitution, !PullbackConeBaseNaturality.unary_post_path_substitution,
    !subst_thenm, subst_assoc3, !subst_reflT. reflexivity.
Qed.

Theorem chi_restriction_boundaries_typed Sigma Gamma variance side E X p T u u' a V h W t z w :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma E star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma p (mapT E X)) -> derivable Sigma (j_tm Gamma T star) ->
  derivable Sigma (j_tm Gamma u (mapT T E)) -> derivable Sigma (j_tm Gamma u' (mapT T E)) ->
  derivable Sigma (j_tm Gamma a (arrv variance side T E u u')) ->
  derivable Sigma (j_tm Gamma V star) -> derivable Sigma (j_tm Gamma h (mapT V T)) ->
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma t (mapT W V)) ->
  derivable Sigma (j_tm Gamma z (mapT W E)) ->
  derivable Sigma (j_tm Gamma w (arrv variance side W E (thenm W V E t (thenm V T E h u')) z)) ->
  derivable Sigma (j_tm Gamma (chi_restriction_m_witness variance side E X p T u u' a V h W t z w)
    (right_restriction_m_comparison_type variance side E X p T u u' a V h W t z w)) /\
  derivable Sigma (j_tm Gamma (chi_restriction_k_witness variance side E X p T u u' a V h W t z w)
    (right_restriction_k_comparison_type variance side E X p T u u' a V h W t z w)).
Proof.
  intros registry E_type X_type p_type T_type u_type u'_type a_type V_type h_type W_type t_type z_type w_type.
  pose proof (derivable_registry_extension [] Sigma _ (m_template_typed variance side)) as m_case.
  pose proof (derivable_registry_extension [] Sigma _ (k_template_typed variance side)) as k_case.
  set (args := [w; z; t; W; h; V; a; u'; u; T; p; X; E]).
  assert (input : derivable Sigma (j_sub Gamma args (parameters variance side))).
  { apply substitution_iff. split; [exact (term_context _ _ _ _ m_case)|].
    unfold args, parameters, arrow_parameters. destruct variance;
      repeat (apply arguments_ext_iff; split; [|assumption]);
      apply arguments_empty_iff; exact (term_context _ _ _ _ E_type). }
  pose proof (substitute_complete_term Sigma registry _ _ _ _ _ input m_case) as m_result.
  pose proof (substitute_complete_term Sigma registry _ _ _ _ _ input k_case) as k_result.
  unfold m_template in m_result. unfold k_template in k_result.
  rewrite right_restriction_m_type_substitution, m_witness_substitution in m_result.
  rewrite right_restriction_k_type_substitution, k_witness_substitution in k_result.
  exact (conj m_result k_result).
Qed.
