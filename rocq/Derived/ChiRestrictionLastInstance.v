(* The last χ comparison on the two cones over a map of arrow domains. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CompleteSubstitution ConeSubstitution FibrationUnaryWhiskering NamedTermSubstitution
  PasteSubstitution Presupposition ProductProjectionTyping PullbackLiftTotalArrow
  RunSound SelfPullDataSubstitution SelfPullSupportingCoherences SubstitutionJudgment TermFormation UnaryArrowTransport UnaryMapEquations UnaryWhiskeringEquations.
From CaTTExp.Derived Require Import ChiConeAction ChiConeStructures ChiIdentityCancellation ChiRestrictionBoundary ChiRestrictionEquation ChiRestrictionLast
  ChiRightConeLiftEquality ChiRightConeTopChange.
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

Local Definition restricted_image := ChiRestrictionBoundary.restricted_image variance side E X p T u u' a V h W t z w.
Local Definition original_image := ChiRestrictionBoundary.original_image variance side E X p T u u' a V h W t z w.
Definition restricted_right_m := restrict_m variance side E T u V h W t z (nth 2 restricted_image (v 0)).
Definition restricted_right_k := restrict_k variance side E X p T u' V h W t z (nth 1 restricted_image (v 0)).
Definition restricted_right_r := cone_comparison variance side E X p T u u' a V h W t z
  (nth 2 restricted_image (v 0)) (nth 1 restricted_image (v 0)) (nth 0 restricted_image (v 0)).
Definition original_right_m := nth 2 original_image (v 0).
Definition original_right_k := nth 1 original_image (v 0).
Definition original_right_r := nth 0 original_image (v 0).

Local Abbreviation move := PullbackLiftTotalArrow.move_lift_leg.
Local Abbreviation sequence := ChiRestrictionEquation.seq_.
Local Definition original_pair := ChiRestrictionLast.composition variance side W E (before u') z
  (after u) (after u') z (path u') end_path w single_prefix.
Local Definition mapped_moved_out := ChiRestrictionLast.mapped_out' variance side W E X p (before u') z
  (after u') z (path u') end_path w.
Local Definition moved_pair := ChiRestrictionLast.moved_pair variance side W E (before u) (before u') z
  (after u) z (path u) end_path double_prefix w.
Local Definition moved_k := ChiRestrictionLast.mapped_moved_out variance side W E X p (before u') z
  (after u') z (path u') end_path w.

Local Lemma image_m_shape sign s0 E0 X0 p0 T0 f f' a0 W0 t0 z0 w0 :
  nth 2 (chi_cone_arguments sign s0 E0 X0 p0 T0 f f' a0 W0 t0 z0 w0) (v 0) =
  sequence sign s0 W0 E0 (thenm W0 T0 E0 t0 f) (thenm W0 T0 E0 t0 f') z0
    (pre_lift_cell sign s0 W0 T0 E0 t0 f f' a0) w0.
Proof.
  pose (whisked := pre W0 t0 (celv sign s0 T0 E0 f f' a0)).
  assert (shape : whisked = celv sign s0 W0 E0 (thenm W0 T0 E0 t0 f) (thenm W0 T0 E0 t0 f') (term whisked)).
  { unfold celv at 1. apply ChiIdentityCancellation.cel_of_hom. unfold whisked. destruct sign, s0; lazy; reflexivity. }
  unfold chi_cone_arguments, sequence, ChiRestrictionEquation.seq_, pre_lift_cell. cbn [nth].
  fold whisked. now rewrite <- shape.
Qed.

Local Lemma original_m_shape : original_right_m = original_pair.
Proof.
  unfold original_right_m, original_image, ChiRestrictionBoundary.original_image, original_pair, ChiRestrictionLast.composition, ChiRestrictionLast.moved_out,
    ChiRestrictionBoundary.moved_outgoing, restrict_m. now rewrite image_m_shape.
Qed.
Local Lemma original_k_shape : original_right_k = mapped_moved_out.
Proof. unfold original_right_k, original_image, ChiRestrictionBoundary.original_image, mapped_moved_out, ChiRestrictionLast.mapped_out', ChiRestrictionLast.moved_out,
    ChiRestrictionBoundary.moved_outgoing, restrict_m. reflexivity. Qed.
Local Lemma restricted_m_shape : restricted_right_m = moved_pair.
Proof. unfold restricted_right_m, restricted_image, ChiRestrictionBoundary.restricted_image, moved_pair, ChiRestrictionLast.moved_pair, restrict_m. now rewrite image_m_shape. Qed.
Local Lemma restricted_k_shape : restricted_right_k = moved_k.
Proof. unfold restricted_right_k, restricted_image, ChiRestrictionBoundary.restricted_image, moved_k, ChiRestrictionLast.mapped_moved_out,
    ChiRestrictionLast.mapped_out, ChiRestrictionLast.mr, ChiRestrictionLast.mc,
    ChiRestrictionLast.path, ChiRestrictionLast.on, restrict_k. reflexivity. Qed.

Local Lemma comparison_with_posted_prefix s0 s1 E0 X0 p0 T0 f f' a0 W0 t0 z0 m0 k0 :
  let a1 := thenm W0 T0 E0 t0 f in let b1 := thenm W0 T0 E0 t0 f' in
  let prefix := post_lift_cell s0 s1 W0 E0 X0 a1 b1 (pre_lift_cell s0 s1 W0 T0 E0 t0 f f' a0) p0 in
  right_cone_comparison_type s0 s1 E0 X0 p0 T0 f f' a0 W0 t0 z0 m0 k0 =
  ChiRightConeRebase.right_cone_equation s0 s1 W0 E0 X0 p0 a1 b1 z0 prefix m0 k0.
Proof.
  cbv zeta. rewrite ChiRightConeTopChange.right_cone_comparison_shape.
  unfold ChiRightConeRebase.right_cone_equation, ChiRightConeRebase.image, ChiRightConeRebase.composite,
    ChiRightConeRebase.on, ChiRightConeRebase.prefix_compose, sequence, ChiRestrictionEquation.seq_,
    pre_lift_cell, post_lift_cell.
  pose (j := pre W0 t0 (celv s0 s1 T0 E0 f f' a0)).
  assert (pre_shape : j = celv s0 s1 W0 E0 (thenm W0 T0 E0 t0 f) (thenm W0 T0 E0 t0 f') (term j)).
  { unfold celv at 1. apply ChiIdentityCancellation.cel_of_hom. unfold j. destruct s0, s1; lazy; reflexivity. }
  fold j. rewrite <- pre_shape.
  pose (q := postc j X0 p0).
  assert (post_shape : q = celv s0 s1 W0 X0 (thenm W0 E0 X0 (thenm W0 T0 E0 t0 f) p0)
    (thenm W0 E0 X0 (thenm W0 T0 E0 t0 f') p0) (term q)).
  { unfold celv at 1. apply ChiIdentityCancellation.cel_of_hom. unfold q. rewrite pre_shape at 1.
    apply ChiIdentityCancellation.post_arrv_hom. }
  fold q. now rewrite <- post_shape.
Qed.

Local Lemma restricted_r_shape : restricted_right_r =
  ChiRestrictionLast.mapped_comparison variance side W E X p (before u) (before u') z (after u) (after u') z
    (path u) (path u') end_path double_prefix w single_prefix prefix_path.
Proof.
  unfold restricted_right_r, restricted_image, ChiRestrictionBoundary.restricted_image.
  rewrite image_m_shape. unfold ChiRestrictionLast.mapped_comparison, ChiRestrictionLast.mapped_out,
    ChiRestrictionLast.seq_, ChiRestrictionLast.post, cone_comparison.
  reflexivity.
Qed.

Lemma right_restriction_last_comparison_shape :
  right_restriction_last_comparison_type =
  eqT (right_cone_comparison_type variance side E X p T u u' a W composite z original_right_m original_right_k)
    (right_cone_rebase variance side E X p T u u' a W composite z
      restricted_right_m original_right_m restricted_right_k original_right_k restricted_right_r
      (chi_restriction_m_witness variance side E X p T u u' a V h W t z w)
      (chi_restriction_k_witness variance side E X p T u u' a V h W t z w)) original_right_r.
Proof.
  unfold right_restriction_last_comparison_type, last_cone_equation_type.
  rewrite original_m_shape, original_k_shape, restricted_m_shape, restricted_k_shape.
  rewrite comparison_with_posted_prefix.
  refine (f_equal3 eqT _ _ _).
  - unfold ChiRestrictionLast.mapped_prefix', original_pair, mapped_moved_out, ChiRestrictionLast.post. reflexivity.
  - rewrite restricted_r_shape. unfold ChiRestrictionLast.rebased, right_cone_rebase, ChiRestrictionLast.mapped_prefix',
      ChiRestrictionLast.post, chi_restriction_m_witness, chi_restriction_k_witness,
      ChiRestrictionBoundary.right_restriction_m_comparison, ChiRestrictionBoundary.right_restriction_k_comparison,
      ChiRestrictionBoundary.double_prefix, ChiRestrictionBoundary.single_prefix, ChiRestrictionBoundary.before,
      ChiRestrictionBoundary.after, ChiRestrictionBoundary.boundary, ChiRestrictionBoundary.composite,
      ChiRestrictionBoundary.restricted_arrow, ChiRestrictionBoundary.restricted_end, ChiRestrictionLast.post,
      moved_pair, original_pair, moved_k, mapped_moved_out.
    reflexivity.
  - unfold original_right_r, original_image, ChiRestrictionBoundary.original_image,
      ChiRestrictionLast.original, ChiRestrictionLast.moved_out, ChiRestrictionLast.move,
      ChiRestrictionBoundary.moved_outgoing, restrict_m, ChiRestrictionEquation.source, ChiRestrictionEquation.target,
      ChiRestrictionEquation.restrict, ChiRestrictionEquation.tt_, ChiRestrictionEquation.reassociate.
    reflexivity.
Qed.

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
