From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CompleteSubstitution ConeSubstitution FibrationUnaryWhiskering
  NamedTermSubstitution PasteSubstitution Presupposition ProductProjectionTyping PullbackLiftTotalArrow
  SelfPullDataSubstitution SelfPullSupportingCoherences SubstitutionJudgment TermFormation
  UnaryArrowTransport UnaryMapEquations UnaryWhiskeringEquations FibrationSubstitution JudgmentPresentations
  LiftCarrierFormation RecordedSignatureSyntax RecordedSourceActions RenamingSound ResidualFormation
  ResultTypeFormation RuleWidths SourceSubstitution TypedRenaming LiftRenaming FamilyPullbackCommaTyping
  FamilyPullbackLifts FibrationCommaFormation ContractionReflexivityTyping CylinderEvaluationPostcomposition
  FibrationPremiseTyping PullbackConeComparison PullbackEndpointProjectionPasting.
From CaTTExp.Derived Require Import ChiConeAction ChiConeStructures ChiIdentityCancellation
  ChiRestrictionBoundary ChiRestrictionEquation ChiRestrictionLast ChiRightConeLiftEquality
  ChiRightConeTopChange ChiRightPrefixTransportTyping ChiForwardNaturality ChiLeftRestriction
  ChiRestrictionCoordinates ChiRestrictionTermSubstitution ChiRightCoordinate ChiRightConeTyping
  ChiRightRestriction ChiRightRestrictionNaturality ChiRightRestrictionPoint ChiSourceChange
  FibrationCommaTyping LastMapNaturality LastRelativeEquationAction LastRelativeMapEquations
  LastRelativeMapNaturality ChiLeftInverse LastMapNaturalitySubstitution ChiPullbackSection
  ChiCoordinateEdgePasting ChiCoordinateRouteCongruence ChiLeftCanonicalCoordinate ChiLeftCoordinates
  ChiRightCoordinatePostcomposition RelativeMapPathEquations ChiRightCarrierProjections.
From Stdlib Require Import List Lia.

Section ChiRestrictionLastInstanceProofs.
(* The last χ comparison on the two cones over a map of arrow domains. *)
Import ListNotations.
Local Abbreviation v := var.

Local Abbreviation prefix_comparison := ChiRestrictionEquation.chi_precompose_comparison.
Local Abbreviation prefix_type := ChiRestrictionEquation.precompose_type.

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

Local Definition restriction_last_image := ChiRestrictionBoundary.restricted_image variance side E X p T u u' a V h W t z w.
Local Definition original_image := ChiRestrictionBoundary.original_image variance side E X p T u u' a V h W t z w.
Definition restricted_right_m := restrict_m variance side E T u V h W t z (nth 2 restriction_last_image (v 0)).
Definition restricted_right_k := restrict_k variance side E X p T u' V h W t z (nth 1 restriction_last_image (v 0)).
Definition restricted_right_r := cone_comparison variance side E X p T u u' a V h W t z
  (nth 2 restriction_last_image (v 0)) (nth 1 restriction_last_image (v 0)) (nth 0 restriction_last_image (v 0)).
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
Proof. unfold restricted_right_m, restriction_last_image, ChiRestrictionBoundary.restricted_image, moved_pair, ChiRestrictionLast.moved_pair, restrict_m. now rewrite image_m_shape. Qed.
Local Lemma restricted_k_shape : restricted_right_k = moved_k.
Proof. unfold restricted_right_k, restriction_last_image, ChiRestrictionBoundary.restricted_image, moved_k, ChiRestrictionLast.mapped_moved_out,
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
  unfold restricted_right_r, restriction_last_image, ChiRestrictionBoundary.restricted_image.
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
    exact (right_precompose_prefix_typed Sigma Gamma variance side W V T E t h u u' a
      W_type V_type T_type E_type t_type h_type u_type u'_type a_type).
Qed.
End Restricted.
End ChiRestrictionLastInstanceProofs.

Section ChiRightRestrictionCoordinateNaturalityProofs.
(* Project naturality of right χ restriction to the first cone coordinate. *)
Import ListNotations.
Local Abbreviation v := var.

Section Restriction.
Context (variance : sign) (side : side) (E X p T u a ell V h : tm).
Local Definition right_coordinate_signature := Rsg variance side E X p T u a ell.
Local Definition restricted_right_coordinate := restricted_chi_right variance side E X p T u a ell V h.
Local Definition frame := sg_ctx (entries restricted_right_coordinate).
Local Definition body := ChiRightRestrictionNaturality.body variance side E X p T u a ell V h.
Local Definition coordinate := thenm (v 5) (wk 6 V) (wk 6 T) (v 4) (wk 6 h).
Local Definition point_coordinate W t z m k r :=
  right_coordinate_beta variance side E X p T u a ell W (thenm W V T t h) z
    (restrict_m variance side E T u V h W t z m) (restrict_k variance side E X p T a V h W t z k)
    (cone_comparison variance side E X p T u a ell V h W t z m k r).
Local Definition body_equation :=
  let w := wk 6 in
  right_coordinate_beta variance side (w E) (w X) (w p) (w T) (w u) (w a) (w ell) (v 5) coordinate (v 3)
    (restrict_m variance side (w E) (w T) (w u) (w V) (w h) (v 5) (v 4) (v 3) (v 2))
    (restrict_k variance side (w E) (w X) (w p) (w T) (w a) (w V) (w h) (v 5) (v 4) (v 3) (v 1))
    (cone_comparison variance side (w E) (w X) (w p) (w T) (w u) (w a) (w ell) (w V) (w h)
      (v 5) (v 4) (v 3) (v 2) (v 1) (v 0)).

Local Lemma Q_widths : sg_size restricted_right_coordinate = 6 /\ sg_mor restricted_right_coordinate = 6.
Proof. unfold restricted_right_coordinate, restricted_chi_right. apply ChiRightRestrictionNaturality.right_cone_widths. Qed.

Local Lemma point_equation_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma T star) -> derivable Sigma (j_tm Gamma V star) ->
  derivable Sigma (j_tm Gamma h (mapT V T)) ->
  derivable Sigma (j_ctx (frame ++ Gamma)) ->
  derivable Sigma (j_tm (frame ++ Gamma) body (mapT (v 5) (wk 6 (gen right_coordinate_signature 0)))) ->
  derivable Sigma (j_tm (frame ++ Gamma) coordinate (mapT (v 5) (wk 6 T))) /\
  derivable Sigma (j_tm (frame ++ Gamma) body_equation
    (eqm (v 5) (wk 6 T) (thenm (v 5) (wk 6 (gen right_coordinate_signature 0)) (wk 6 T) body (wk 6 (gen right_coordinate_signature 1))) coordinate)).
Proof.
  intros registry T_type V_type h_type context lifted.
  pose proof (fun t A typed => weaken_typed_term_aligned Sigma Gamma frame t A registry context typed) as weaken.
  assert (width : length frame = 6) by (unfold frame; rewrite sg_ctx_length; exact (Logic.proj1 Q_widths)).
  rewrite width in weaken.
  pose proof (weaken _ _ T_type) as T_frame.
  pose proof (weaken _ _ V_type) as V_frame.
  pose proof (weaken _ _ h_type) as h_frame.
  assert (bindings : nth_error frame 5 = Some star /\
    nth_error frame 4 = Some (mapT (v 0) (wk 1 V))).
  { unfold frame, restricted_right_coordinate, restricted_chi_right.
    rewrite right_cone_context_shape, ChiSourceChange.left_chi_shape.
    split; reflexivity. }
  destruct bindings as (carrier_binding & first_binding).
  pose proof (TypedRenaming.variable_derivable Sigma (frame ++ Gamma) 5 star context
    ltac:(rewrite nth_error_app1 by (rewrite width; repeat constructor); exact carrier_binding)) as carrier.
  pose proof (TypedRenaming.variable_derivable Sigma (frame ++ Gamma) 4 (mapT (v 0) (wk 1 V)) context
    ltac:(rewrite nth_error_app1 by (rewrite width; repeat constructor); exact first_binding)) as first.
  change (derivable Sigma (j_tm (frame ++ Gamma) (v 4) (mapT (v 5) (wk 5 (wk 1 V))))) in first.
  rewrite wk_add in first.
  split.
  - exact (thenm_typed Sigma (frame ++ Gamma) (v 5) (wk 6 V) (wk 6 T) (v 4) (wk 6 h)
      carrier V_frame T_frame first h_frame).
  - set (Rw := Rsg variance side (wk 6 E) (wk 6 X) (wk 6 p) (wk 6 T) (wk 6 u) (wk 6 a) (wk 6 ell)).
    assert (image : wk_sg 6 right_coordinate_signature = Rw).
    { unfold right_coordinate_signature, Rw. rewrite ConeSubstitution.wk_sg_as_sub, rsg_substitution.
      now rewrite <- !SourceSubstitution.wk_as_sub. }
    change (derivable Sigma (j_tm (frame ++ Gamma) body (mapT (v 5) (gen (wk_sg 6 right_coordinate_signature) 0)))) in lifted.
    rewrite image in lifted.
    unfold body, ChiRightRestrictionNaturality.body, right_restriction_at_cone in lifted.
    apply term_derivation_iff in lifted as (ps & row & premises).
    destruct (lift_rule_inputs _ _ _ _ _ _ _ row premises) as (_ & _ & signature & args).
    change (wk 6 (gen right_coordinate_signature 0)) with (gen (wk_sg 6 right_coordinate_signature) 0).
    change (wk 6 (gen right_coordinate_signature 1)) with (gen (wk_sg 6 right_coordinate_signature) 1).
    rewrite image.
    unfold body_equation.
    eapply right_coordinate_beta_typed; eassumption.
Qed.

Local Lemma coordinate_at W t z m k r :
  coordinate[! [r; k; m; z; t; W]] = thenm W V T t h.
Proof. unfold coordinate. rewrite subst_thenm. now rewrite !SourceSubstitution.subst_args_cancel_wk. Qed.

Local Lemma body_equation_at W t z m k r :
  body_equation[! [r; k; m; z; t; W]] = point_coordinate W t z m k r.
Proof.
  unfold body_equation, point_coordinate.
  rewrite right_coordinate_beta_substitution, coordinate_at, restrict_m_substitution, restrict_k_substitution,
    cone_comparison_substitution.
  now rewrite !SourceSubstitution.subst_args_cancel_wk.
Qed.

Definition right_restriction_coordinate_naturality W t z m k r :=
  let args := [r; k; m; z; t; W] in
  natural_last_map_equation restricted_right_coordinate args (gen right_coordinate_signature 0) T (gen right_coordinate_signature 1) body coordinate body_equation (gens restricted_right_coordinate) (lifts restricted_right_coordinate args 6).
Definition right_restriction_coordinate_naturality_type W t z m k r :=
  let args := [r; k; m; z; t; W] in
  relative_map_equation_naturality_type W (gen restricted_right_coordinate 0) (gen right_coordinate_signature 0) T (lft restricted_right_coordinate args 0) (gen right_coordinate_signature 1)
    (right_restriction_at_cone variance side E X p T u a ell V h W t z m k r)
    (chi_right_restriction variance side E X p T u a ell V h)
    (thenm W V T t h) (thenm (gen restricted_right_coordinate 0) V T (gen restricted_right_coordinate 1) h)
    (point_coordinate W t z m k r) (chi_restriction_first_coordinate variance side E X p T u a ell V h)
    (right_restriction_lift_naturality variance side E X p T u a ell V h W t z m k r)
    (natural_last_map restricted_right_coordinate args (gens restricted_right_coordinate) (lifts restricted_right_coordinate args 6) T coordinate).

Theorem right_restriction_coordinate_naturality_typed Sigma Gamma W t z m k r :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma E star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma p (mapT E X)) -> derivable Sigma (j_tm Gamma T star) ->
  derivable Sigma (j_tm Gamma u (mapT T E)) -> derivable Sigma (j_tm Gamma a (mapT T E)) ->
  derivable Sigma (j_tm Gamma ell (arrv variance side T E u a)) ->
  derivable Sigma (j_tm Gamma V star) -> derivable Sigma (j_tm Gamma h (mapT V T)) ->
  derivable Sigma (j_args Gamma [r; k; m; z; t; W] frame) ->
  derivable Sigma (j_tm Gamma (right_restriction_coordinate_naturality W t z m k r)
    (right_restriction_coordinate_naturality_type W t z m k r)).
Proof.
  intros registry E_type X_type p_type T_type u_type a_type ell_type V_type h_type fields.
  pose proof (thenm_typed Sigma Gamma V T E h u V_type T_type E_type h_type u_type) as U_type.
  pose proof (thenm_typed Sigma Gamma V T E h a V_type T_type E_type h_type a_type) as A_type.
  pose proof (FibrationUnaryWhiskering.pre_lift_cell_typed Sigma Gamma variance side V T E h u a ell
    registry V_type T_type E_type h_type u_type a_type ell_type) as arrow_type.
  destruct (chi_right_structure Sigma Gamma variance side E X p V (thenm V T E h u) (thenm V T E h a)
    (pre_lift_cell variance side V T E h u a ell) registry E_type X_type p_type V_type U_type A_type arrow_type)
    as (Q_signed & _).
  change (signature_over Sigma Gamma Last (entries restricted_right_coordinate)) in Q_signed.
  pose proof (Logic.proj1 (signature_over_iff Sigma Gamma Last (entries restricted_right_coordinate)) Q_signed) as formed.
  pose proof (Forall_inv (Forall_inv_tail formed)) as context.
  destruct (chi_right_structure Sigma Gamma variance side E X p T u a ell registry E_type X_type p_type T_type
    u_type a_type ell_type) as (R_signed & _).
  pose proof (right_coordinate_typed variance side E X p T u a ell Sigma Gamma R_signed) as projection.
  destruct (Logic.proj1 (maps_formation_iff Sigma Gamma [gen right_coordinate_signature 0] T)
    (Logic.proj2 (term_presupposition _ _ _ _ registry projection))) as (_ & _ & sources).
  pose proof (Forall_inv sources) as R_type.
  assert (left_fields : derivable Sigma (j_args Gamma [m; z; t; W]
    (sg_ctx (entries (Lsg variance side V E (thenm V T E h u)))))).
  { pose proof fields as supplied.
    unfold frame, restricted_right_coordinate, restricted_chi_right in supplied.
    rewrite right_cone_context_shape in supplied.
    apply arguments_ext_iff in supplied as (tail & _).
    now apply arguments_ext_iff in tail as (result & _). }
  destruct (read_left_cone Sigma Gamma variance side E V (thenm V T E h u) W t z m left_fields)
    as (W_type & t_type & _).
  pose proof (thenm_typed Sigma Gamma W V T t h W_type V_type T_type t_type h_type) as source_coordinate.
  pose proof (ChiRightRestrictionNaturality.body_typed variance side E X p T u a ell V h Sigma Gamma
    registry E_type X_type p_type T_type u_type a_type ell_type V_type h_type context) as lifted.
  destruct (point_equation_typed Sigma Gamma registry T_type V_type h_type context lifted)
    as (coordinate_type & equation_type).
  set (later := firstn 5 (entries restricted_right_coordinate)).
  destruct (right_cone_carrier_shape variance side E X p V (thenm V T E h u) (thenm V T E h a)
    (pre_lift_cell variance side V T E h u a ell)) as (shape & _).
  change (Sg Last (later ++ [carrier]) = restricted_right_coordinate) in shape.
  pose proof (last_relative_map_equation_naturality_typed later Sigma Gamma [r; k; m; z; t; W]
    (gen right_coordinate_signature 0) T (gen right_coordinate_signature 1) body coordinate body_equation registry) as naturality.
  cbv zeta in naturality. rewrite shape in naturality.
  destruct Q_widths as (width & mor_width). rewrite width, mor_width in naturality.
  assert (source_F : derivable Sigma (j_tm Gamma (body[! [r; k; m; z; t; W]]) (mapT W (gen right_coordinate_signature 0)))).
  { pose proof (substitute_relative_term Sigma Gamma frame [r; k; m; z; t; W] body _
      registry fields lifted) as specialized.
    change (derivable Sigma (j_tm Gamma (body[! [r; k; m; z; t; W]])
      (mapT W ((wk (length [r; k; m; z; t; W]) (gen right_coordinate_signature 0))[! [r; k; m; z; t; W]])))) in specialized.
    now rewrite SourceSubstitution.subst_args_cancel_wk in specialized. }
  assert (source_G : derivable Sigma (j_tm Gamma (coordinate[! [r; k; m; z; t; W]]) (mapT W T)))
    by now rewrite coordinate_at.
  pose proof (naturality (right_cone_operations variance side E X p V (thenm V T E h u) (thenm V T E h a)
    (pre_lift_cell variance side V T E h u a ell)) Q_signed fields R_type T_type projection source_F source_G
    lifted coordinate_type equation_type) as comparison.
  assert (generators : gens restricted_right_coordinate = [gen restricted_right_coordinate 5; gen restricted_right_coordinate 4; gen restricted_right_coordinate 3; gen restricted_right_coordinate 2; gen restricted_right_coordinate 1; gen restricted_right_coordinate 0]) by (unfold gens; now rewrite width).
  assert (F_source : body[! [r; k; m; z; t; W]] =
    right_restriction_at_cone variance side E X p T u a ell V h W t z m k r)
    by apply ChiRightRestrictionNaturality.body_at.
  assert (F_target : body[! gens restricted_right_coordinate] = chi_right_restriction variance side E X p T u a ell V h).
  { unfold body. rewrite generators, ChiRightRestrictionNaturality.body_at.
    symmetry. apply right_restriction_at_generators. }
  assert (G_target : coordinate[! gens restricted_right_coordinate] = thenm (gen restricted_right_coordinate 0) V T (gen restricted_right_coordinate 1) h) by now rewrite generators, coordinate_at.
  assert (e_target : body_equation[! gens restricted_right_coordinate] = chi_restriction_first_coordinate variance side E X p T u a ell V h).
  { rewrite generators, body_equation_at. reflexivity. }
  fold (right_restriction_coordinate_naturality W t z m k r) in comparison.
  rewrite F_source, F_target, coordinate_at, G_target, body_equation_at, e_target in comparison.
  exact comparison.
Qed.
End Restriction.
End ChiRightRestrictionCoordinateNaturalityProofs.

Section ChiForwardCoordinateNaturalityProofs.
(* Project the naturality of the forward χ carrier map to its comma coordinate. *)
Import ListNotations.
Local Abbreviation v := var.

Section Forward.
Context (variance : sign) (side : side) (E X p T u a ell : tm).
Local Definition forward_left_signature := Lsg variance side T E a.
Local Definition R_of_forward_restriction := Rsg variance side E X p T u a ell.
Local Definition frame_of_forward_restriction := sg_ctx (entries forward_left_signature).
Local Definition body_of_forward_restriction := ChiForwardNaturality.chi_forward_body variance side E X p T u a ell.

Local Definition point_coordinate_of_forward_restriction W t z m :=
  let args := chi_cone_arguments variance side E X p T u a ell W t z m in
  right_coordinate_beta variance side E X p T u a ell W t z (nth 2 args (v 0)) (nth 1 args (v 0)) (nth 0 args (v 0)).
Local Definition body_equation_of_forward_restriction :=
  let w := wk 4 in
  let args := chi_cone_arguments variance side (w E) (w X) (w p) (w T) (w u) (w a) (w ell) (v 3) (v 2) (v 1) (v 0) in
  right_coordinate_beta variance side (w E) (w X) (w p) (w T) (w u) (w a) (w ell)
    (v 3) (v 2) (v 1) (nth 2 args (v 0)) (nth 1 args (v 0)) (nth 0 args (v 0)).

Local Lemma coordinate_variable_typed Sigma Gamma :
  derivable Sigma (j_ctx (frame_of_forward_restriction ++ Gamma)) ->
  derivable Sigma (j_tm (frame_of_forward_restriction ++ Gamma) (v 2) (mapT (v 3) (wk 4 T))).
Proof.
  intro context. replace (wk 4 T) with (wk 3 (wk 1 T)) by now rewrite wk_add.
  change (derivable Sigma (j_tm (frame_of_forward_restriction ++ Gamma) (v 2) (wk_ty 3 (mapT (v 0) (wk 1 T))))).
  apply variable_derivable; [exact context|]. unfold frame_of_forward_restriction, forward_left_signature. now rewrite ChiSourceChange.left_chi_shape.
Qed.

Local Lemma point_equation_typed_of_forward_restriction Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma E star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma p (mapT E X)) -> derivable Sigma (j_tm Gamma T star) ->
  derivable Sigma (j_tm Gamma u (mapT T E)) -> derivable Sigma (j_tm Gamma a (mapT T E)) ->
  derivable Sigma (j_tm Gamma ell (arrv variance side T E u a)) ->
  derivable Sigma (j_ctx (frame_of_forward_restriction ++ Gamma)) ->
  derivable Sigma (j_tm (frame_of_forward_restriction ++ Gamma) body_equation_of_forward_restriction
    (eqm (v 3) (wk 4 T) (thenm (v 3) (wk 4 (gen R_of_forward_restriction 0)) (wk 4 T) body_of_forward_restriction (wk 4 (gen R_of_forward_restriction 1))) (v 2))).
Proof.
  intros registry E_type X_type p_type T_type u_type a_type ell_type context.
  pose proof (ChiForwardNaturality.chi_forward_body_typed Sigma Gamma variance side E X p T u a ell registry
    E_type X_type p_type T_type u_type a_type ell_type context) as lifted.
  pose proof (weaken_typed_term_aligned Sigma Gamma frame_of_forward_restriction T star registry context T_type) as T_frame.
  assert (width : length frame_of_forward_restriction = 4) by (unfold frame_of_forward_restriction, forward_left_signature; rewrite ChiSourceChange.left_chi_shape, sg_ctx_length; reflexivity).
  rewrite width in T_frame.
  set (Rw := Rsg variance side (wk 4 E) (wk 4 X) (wk 4 p) (wk 4 T) (wk 4 u) (wk 4 a) (wk 4 ell)).
  assert (image : wk_sg 4 R_of_forward_restriction = Rw).
  { unfold R_of_forward_restriction, Rw. rewrite ConeSubstitution.wk_sg_as_sub, rsg_substitution.
    now rewrite <- !SourceSubstitution.wk_as_sub. }
  change (derivable Sigma (j_tm (frame_of_forward_restriction ++ Gamma) body_of_forward_restriction (mapT (v 3) (gen (wk_sg 4 R_of_forward_restriction) 0)))) in lifted.
  rewrite image in lifted.
  set (fields := chi_cone_arguments variance side (wk 4 E) (wk 4 X) (wk 4 p) (wk 4 T) (wk 4 u) (wk 4 a) (wk 4 ell)
    (v 3) (v 2) (v 1) (v 0)).
  change (derivable Sigma (j_tm (frame_of_forward_restriction ++ Gamma) (lft Rw fields 0) (mapT (v 3) (gen Rw 0)))) in lifted.
  apply term_derivation_iff in lifted as (ps & row & premises).
  destruct (lift_rule_inputs _ _ _ _ _ _ _ row premises) as (_ & _ & signature & args).
  change (wk 4 (gen R_of_forward_restriction 0)) with (gen (wk_sg 4 R_of_forward_restriction) 0).
  change (wk 4 (gen R_of_forward_restriction 1)) with (gen (wk_sg 4 R_of_forward_restriction) 1).
  rewrite image.
  exact (right_coordinate_beta_typed variance side (wk 4 E) (wk 4 X) (wk 4 p) (wk 4 T) (wk 4 u) (wk 4 a)
    (wk 4 ell) Sigma (frame_of_forward_restriction ++ Gamma) (v 3) (v 2) (v 1) (nth 2 fields (v 0)) (nth 1 fields (v 0))
    (nth 0 fields (v 0)) registry T_frame signature args).
Qed.

Local Lemma body_equation_at_of_forward_restriction W t z m :
  body_equation_of_forward_restriction[! [m; z; t; W]] = point_coordinate_of_forward_restriction W t z m.
Proof.
  set (args := [m; z; t; W]).
  set (sigma := at_ args).
  unfold body_equation_of_forward_restriction, point_coordinate_of_forward_restriction. fold sigma.
  rewrite right_coordinate_beta_substitution. unfold sigma.
  rewrite !SourceSubstitution.subst_args_cancel_wk.
  assert (matched : forall j, j < 3 ->
    sub sigma (nth j
        (chi_cone_arguments variance side (wk 4 E) (wk 4 X) (wk 4 p) (wk 4 T) (wk 4 u) (wk 4 a) (wk 4 ell)
          (v 3) (v 2) (v 1) (v 0)) (v 0)) =
      nth j (chi_cone_arguments variance side E X p T u a ell W t z m) (v 0)).
    { intros j inside.
      rewrite sub_nth_inside by (unfold chi_cone_arguments; simpl; lia).
      rewrite chi_cone_arguments_substitution. unfold sigma.
      now rewrite !SourceSubstitution.subst_args_cancel_wk. }
  rewrite !matched by lia. reflexivity.
Qed.

Definition chi_left_lift_coordinate_naturality W t z m :=
  natural_last_map_equation forward_left_signature [m; z; t; W] (gen R_of_forward_restriction 0) T (gen R_of_forward_restriction 1) body_of_forward_restriction (v 2) body_equation_of_forward_restriction (gens forward_left_signature) (lifts forward_left_signature [m; z; t; W] 4).

Definition chi_left_lift_coordinate_naturality_type W t z m :=
  relative_map_equation_naturality_type W (gen forward_left_signature 0) (gen R_of_forward_restriction 0) T (lft forward_left_signature [m; z; t; W] 0) (gen R_of_forward_restriction 1)
    (chi_cone_lift variance side E X p T u a ell W t z m) (chi variance side E X p T u a ell)
    t (gen forward_left_signature 1) (point_coordinate_of_forward_restriction W t z m) (chi_first_coordinate variance side E X p T u a ell)
    (chi_left_lift_naturality variance side E X p T u a ell W t z m)
    (natural_last_map forward_left_signature [m; z; t; W] (gens forward_left_signature) (lifts forward_left_signature [m; z; t; W] 4) T (v 2)).

Theorem chi_left_lift_coordinate_naturality_typed Sigma Gamma W t z m :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma E star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma p (mapT E X)) -> derivable Sigma (j_tm Gamma T star) ->
  derivable Sigma (j_tm Gamma u (mapT T E)) -> derivable Sigma (j_tm Gamma a (mapT T E)) ->
  derivable Sigma (j_tm Gamma ell (arrv variance side T E u a)) ->
  derivable Sigma (j_args Gamma [m; z; t; W] frame_of_forward_restriction) ->
  derivable Sigma (j_tm Gamma (chi_left_lift_coordinate_naturality W t z m) (chi_left_lift_coordinate_naturality_type W t z m)).
Proof.
  intros registry E_type X_type p_type T_type u_type a_type ell_type fields.
  destruct (read_left_cone Sigma Gamma variance side E T a W t z m fields) as (W_type & t_type & z_type & m_type).
  pose proof (lax_comma_signature_formed Sigma Gamma variance side T E a registry T_type E_type a_type) as signed.
  change (signature_over Sigma Gamma Last (entries forward_left_signature)) in signed.
  pose proof (Logic.proj1 (signature_over_iff Sigma Gamma Last (entries forward_left_signature)) signed) as formed.
  pose proof (Forall_inv (Forall_inv_tail formed)) as context.
  destruct (chi_right_structure Sigma Gamma variance side E X p T u a ell registry
    E_type X_type p_type T_type u_type a_type ell_type) as (R_signed & _).
  pose proof (right_coordinate_typed variance side E X p T u a ell Sigma Gamma R_signed) as projection.
  pose proof (chi_cone_lift_typed Sigma Gamma variance side E X p T u a ell W t z m registry
    E_type X_type p_type T_type u_type a_type ell_type W_type t_type z_type m_type) as point.
  destruct (Logic.proj1 (maps_formation_iff Sigma Gamma [W] (gen R_of_forward_restriction 0))
    (Logic.proj2 (term_presupposition _ _ _ _ registry point))) as (_ & R_type & _).
  set (later := ChiLeftInverse.left_fields variance side E T a).
  pose proof (ChiLeftInverse.left_carrier_shape variance side E T a) as L_shape.
  unfold identity_chi_left in L_shape.
  fold later forward_left_signature in L_shape.
  pose proof (last_relative_map_equation_naturality_typed later Sigma Gamma [m; z; t; W]
    (gen R_of_forward_restriction 0) T (gen R_of_forward_restriction 1) body_of_forward_restriction (v 2) body_equation_of_forward_restriction registry) as naturality.
  cbv zeta in naturality. rewrite L_shape in naturality.
  assert (width : sg_size forward_left_signature = 4) by (unfold forward_left_signature; rewrite ChiSourceChange.left_chi_shape; reflexivity).
  assert (mor_width : sg_mor forward_left_signature = 4) by (unfold forward_left_signature; rewrite ChiSourceChange.left_chi_shape; reflexivity).
  rewrite width, mor_width in naturality.
  assert (source_F : derivable Sigma (j_tm Gamma (body_of_forward_restriction[! [m; z; t; W]]) (mapT W (gen R_of_forward_restriction 0)))).
  { unfold body_of_forward_restriction. now rewrite ChiForwardNaturality.chi_forward_body_at. }
  pose proof (naturality (identity_chi_left_operations variance side E T a) signed fields R_type T_type projection
    source_F t_type (ChiForwardNaturality.chi_forward_body_typed Sigma Gamma variance side E X p T u a ell registry
      E_type X_type p_type T_type u_type a_type ell_type context)
    (coordinate_variable_typed Sigma Gamma context) (point_equation_typed_of_forward_restriction Sigma Gamma registry
      E_type X_type p_type T_type u_type a_type ell_type context)) as comparison.
  assert (generators : gens forward_left_signature = [gen forward_left_signature 3; gen forward_left_signature 2; gen forward_left_signature 1; gen forward_left_signature 0]) by (unfold gens; now rewrite width).
  fold (chi_left_lift_coordinate_naturality W t z m) in comparison.
  assert (F_source : body_of_forward_restriction[! [m; z; t; W]] = chi_cone_lift variance side E X p T u a ell W t z m)
    by apply ChiForwardNaturality.chi_forward_body_at.
  assert (F_target : body_of_forward_restriction[! gens forward_left_signature] = chi variance side E X p T u a ell).
  { unfold body_of_forward_restriction. rewrite generators, ChiForwardNaturality.chi_forward_body_at. reflexivity. }
  assert (G_target : (v 2)[! gens forward_left_signature] = gen forward_left_signature 1) by (rewrite generators; reflexivity).
  assert (t_source : (v 2)[! [m; z; t; W]] = t) by reflexivity.
  assert (e_target : body_equation_of_forward_restriction[! gens forward_left_signature] = chi_first_coordinate variance side E X p T u a ell).
  { rewrite generators, body_equation_at_of_forward_restriction. reflexivity. }
  rewrite F_source, F_target, t_source, G_target, body_equation_at_of_forward_restriction, e_target in comparison.
  exact comparison.
Qed.
End Forward.
End ChiForwardCoordinateNaturalityProofs.

Section FamilyChiLeftRestrictionProofs.
(* Restriction of the left χ cone and of the right-cone fields at the pullback comma map. *)
Import ListNotations.
Import ChiRightConeCarrierComparison ChiRightCarrierCoordinateProjection ChiRightTopCoordinateProjection.

Section Restriction.
Context (variance : sign) (side : side) (S X t : tm) (G : list tm).
Local Definition E := part_of G 0.
Local Definition p := part_of G 1.
Local Definition a := part_of G 2.
Local Definition ell := part_of G 4.
Local Definition P := pull_sg E S X p t.
Local Definition T := comma variance side E X p 0.
Local Definition u := comma variance side E X p 1.
Local Definition V := comma variance side (gen P 0) S (gen P 2) 0.
Local Definition h := pullback_comma_map variance side E S X p t.
Local Definition L := restricted_chi_left variance side E T a V h.
Local Definition W := gen L 0.
Local Definition f := gen L 1.
Local Definition z := gen L 2.
Local Definition w := gen L 3.
Local Definition f_old := thenm W V T f h.
Local Definition w_old := restrict_m variance side E T a V h W f z w.

Definition restricted_family_chi_left := W.
Definition family_chi_left_restriction := chi_left_restriction variance side E T a V h.
Definition family_chi_restriction_m :=
  chi_restriction_m_witness variance side E X p T u a ell V h W f z w.
Definition family_chi_restriction_k :=
  chi_restriction_k_witness variance side E X p T u a ell V h W f z w.

Definition family_chi_restriction_last :=
  chi_restriction_last_witness variance side E X p T u a ell V h W f z w.

Definition family_chi_left_composite :=
  chi_left_lift_naturality variance side E X p T u a ell W f_old z w_old.

Local Definition old_m := restricted_right_m variance side E X p T u a ell V h W f z w.
Local Definition old_k := restricted_right_k variance side E X p T u a ell V h W f z w.
Local Definition old_r := restricted_right_r variance side E X p T u a ell V h W f z w.
Local Definition new_m := original_right_m variance side E X p T u a ell V h W f z w.
Local Definition new_k := original_right_k variance side E X p T u a ell V h W f z w.
Local Definition new_r := original_right_r variance side E X p T u a ell V h W f z w.
Local Definition R := Rsg variance side E X p T u a ell.

Definition family_chi_restriction_carrier :=
  right_cone_carrier_comparison variance side E X p T u a ell W f_old z old_m old_k old_r new_m new_k new_r
    family_chi_restriction_m family_chi_restriction_k family_chi_restriction_last.

Definition family_chi_restriction_carrier_coordinate :=
  right_cone_carrier_coordinate_projection variance side true E X p T u a ell W f_old z old_m old_k old_r new_m new_k new_r
    family_chi_restriction_m family_chi_restriction_k family_chi_restriction_last.
Definition family_chi_restriction_carrier_coordinate_type :=
  right_cone_carrier_coordinate_projection_type variance side true E X p T u a ell W f_old z old_m old_k old_r new_m new_k new_r
    family_chi_restriction_m family_chi_restriction_k family_chi_restriction_last.

Local Lemma original_lift_shape :
  chi_cone_lift variance side E X p T u a ell W f_old z w_old = lft R [new_r; new_k; new_m; z; f_old; W] 0.
Proof.
  unfold new_r, new_k, new_m, original_right_m, original_right_k, original_right_r,
    original_image, ChiRestrictionBoundary.original_image, chi_cone_lift.
  unfold ChiRestrictionBoundary.moved_outgoing, ChiRestrictionBoundary.composite, w_old, f_old.
  unfold chi_cone_arguments. reflexivity.
Qed.

Local Definition restricted_image := ChiRestrictionBoundary.restricted_image variance side E X p T u a ell V h W f z w.
Local Definition Q := restricted_chi_right variance side E X p T u a ell V h.
Definition family_restricted_chi := chi variance side E X p V (thenm V T E h u) (thenm V T E h a)
  (pre_lift_cell variance side V T E h u a ell).
Local Definition right_composite := thenm W (gen Q 0) (gen R 0) family_restricted_chi
  (chi_right_restriction variance side E X p T u a ell V h).
Local Definition image_m := nth 2 restricted_image (var 0).
Local Definition image_k := nth 1 restricted_image (var 0).
Local Definition image_r := nth 0 restricted_image (var 0).
Local Definition image_fields := [image_r; image_k; image_m; z; f; W].
Local Definition left_fields := [w_old; z; f_old; W].
Local Definition old_coordinate :=
  right_coordinate_beta variance side E X p T u a ell W f_old z old_m old_k old_r.
Local Definition new_coordinate :=
  right_coordinate_beta variance side E X p T u a ell W f_old z new_m new_k new_r.
Local Definition right_relative_coordinate :=
  natural_last_map Q image_fields (gens Q) (lifts Q image_fields 6) T
    (coordinate T V h).
Local Definition left_relative_coordinate :=
  natural_last_map (Lsg variance side T E a) left_fields (gens (Lsg variance side T E a))
    (lifts (Lsg variance side T E a) left_fields 4) T (var 2).
Local Lemma right_composite_shape :
  right_restriction_composite variance side E X p T u a ell V h W f z
    (nth 2 restricted_image (var 0)) (nth 1 restricted_image (var 0)) (nth 0 restricted_image (var 0)) = right_composite.
Proof.
  unfold right_restriction_composite, right_composite, family_restricted_chi. rewrite chi_at_generators.
  unfold chi_cone_lift, restricted_image, ChiRestrictionBoundary.restricted_image, ChiRestrictionBoundary.restricted_end,
    ChiRestrictionBoundary.restricted_arrow, W, f, z, w, L, restricted_chi_left, Q, restricted_chi_right.
  unfold chi_cone_arguments. reflexivity.
Qed.
Local Definition left_composite := thenm W (gen (Lsg variance side T E a) 0) (gen R 0)
  (chi_left_restriction variance side E T a V h) (chi variance side E X p T u a ell).
Local Definition right_point := right_restriction_at_cone variance side E X p T u a ell V h W f z
  (nth 2 restricted_image (var 0)) (nth 1 restricted_image (var 0)) (nth 0 restricted_image (var 0)).
Local Lemma right_point_shape : right_point = lft R [old_r; old_k; old_m; z; f_old; W] 0.
Proof.
  unfold right_point, right_restriction_at_cone, old_r, old_k, old_m, restricted_right_r, restricted_right_k,
    restricted_right_m, restricted_image, f_old. reflexivity.
Qed.
Local Definition left_point := chi_cone_lift variance side E X p T u a ell W f_old z w_old.
Local Definition right_naturality := right_restriction_lift_naturality variance side E X p T u a ell V h W f z
  (nth 2 restricted_image (var 0)) (nth 1 restricted_image (var 0)) (nth 0 restricted_image (var 0)).
Local Lemma restricted_chi_image :
  family_restricted_chi = lft Q image_fields 0.
Proof.
  unfold family_restricted_chi. rewrite chi_at_generators.
  change (chi_cone_lift variance side E X p V (thenm V T E h u) (thenm V T E h a)
    (pre_lift_cell variance side V T E h u a ell) W f z w = lft Q image_fields 0).
  unfold chi_cone_lift, image_fields, image_m, image_k, image_r, restricted_image, Q,
    ChiRestrictionBoundary.restricted_image, ChiRestrictionBoundary.restricted_end,
    ChiRestrictionBoundary.restricted_arrow, restricted_chi_right, ChiRestrictionEquation.restrict, ChiRestrictionEquation.arrow.
  cbn [chi_cone_arguments nth]. reflexivity.
Qed.

Definition family_chi_right_restriction_coordinate_naturality :=
  right_restriction_coordinate_naturality variance side E X p T u a ell V h W f z image_m image_k image_r.
Definition family_chi_right_restriction_coordinate_naturality_type :=
  relative_map_equation_naturality_type W (gen Q 0) (gen R 0) T family_restricted_chi (gen R 1)
    right_point (chi_right_restriction variance side E X p T u a ell V h)
    f_old (thenm (gen Q 0) V T (gen Q 1) h) old_coordinate
    (chi_restriction_first_coordinate variance side E X p T u a ell V h) right_naturality right_relative_coordinate.
Definition family_chi_left_restriction_coordinate_naturality :=
  chi_left_lift_coordinate_naturality variance side E X p T u a ell W f_old z w_old.
Definition family_chi_left_restriction_coordinate_naturality_type :=
  relative_map_equation_naturality_type W (gen (Lsg variance side T E a) 0) (gen R 0) T
    family_chi_left_restriction (gen R 1) left_point (chi variance side E X p T u a ell)
    f_old (gen (Lsg variance side T E a) 1) new_coordinate
    (chi_first_coordinate variance side E X p T u a ell) family_chi_left_composite left_relative_coordinate.

Local Definition right_restrict := chi_right_restriction variance side E X p T u a ell V h.
Local Definition right_first := chi_restriction_first_coordinate variance side E X p T u a ell V h.
Local Definition restricted_coordinate := thenm (gen Q 0) V T (gen Q 1) h.
Local Definition restricted_chi_projection :=
  chi_first_coordinate variance side E X p V (thenm V T E h u) (thenm V T E h a)
    (pre_lift_cell variance side V T E h u a ell).
Local Lemma restricted_chi_projection_shape :
  restricted_chi_projection = natural_last_map Q image_fields (gens Q) (lifts Q image_fields 6) V (var 4).
Proof.
  assert (arguments : chi_arguments variance side E X p V (thenm V T E h u) (thenm V T E h a)
      (pre_lift_cell variance side V T E h u a ell) = image_fields).
  { pose proof restricted_chi_image as lifted.
    unfold family_restricted_chi in lifted. rewrite chi_is_lift in lifted.
    exact (f_equal (fun term => match term with lft _ inputs _ => inputs | _ => [] end) lifted). }
  unfold restricted_chi_projection, chi_first_coordinate, ChiRestrictionCoordinates.image.
  rewrite arguments. unfold right_coordinate_beta, image_fields. reflexivity.
Qed.

Local Definition right_canonical_projection :=
  post_chi_coordinate W (gen Q 0) V T family_restricted_chi (gen Q 1) h f restricted_chi_projection.
Local Definition right_projection_agreement :=
  chi_right_coordinate_postcomposition variance side E X p V (thenm V T E h u) (thenm V T E h a)
    (pre_lift_cell variance side V T E h u a ell) W T h f z image_m image_k image_r.
Local Definition right_canonical_route :=
  relative_map_equation_right W (gen Q 0) (gen R 0) T family_restricted_chi (gen R 1)
    right_restrict f_old restricted_coordinate right_first right_canonical_projection.
Local Definition right_canonical_naturality :=
  relative_coordinate_change W (gen Q 0) (gen R 0) T family_restricted_chi (gen R 1) right_point right_restrict
    f_old restricted_coordinate old_coordinate right_first right_naturality right_relative_coordinate right_canonical_projection
    family_chi_right_restriction_coordinate_naturality right_projection_agreement.
Local Definition left_coordinate_route :=
  relative_map_equation_right W (gen (Lsg variance side T E a) 0) (gen R 0) T family_chi_left_restriction (gen R 1)
    (chi variance side E X p T u a ell) f_old (gen (Lsg variance side T E a) 1)
    (chi_first_coordinate variance side E X p T u a ell) left_relative_coordinate.

Local Definition original_left := gen (Lsg variance side T E a) 0.
Local Definition original_left_coordinate := gen (Lsg variance side T E a) 1.
Local Definition original_chi := chi variance side E X p T u a ell.
Local Definition first_projection := gen R 1.
Local Definition left_route_start := thenm W (gen R 0) T left_composite first_projection.
Local Definition nested_left_coordinate := thenm original_left (gen R 0) T original_chi first_projection.
Local Definition left_route_middle := thenm W original_left T family_chi_left_restriction nested_left_coordinate.
Local Definition left_lift_coordinate := thenm W original_left T family_chi_left_restriction original_left_coordinate.
Local Definition left_coordinate_association :=
  assoc3 W original_left (gen R 0) T family_chi_left_restriction original_chi first_projection.
Local Definition left_coordinate_whiskering :=
  wh W original_left T family_chi_left_restriction nested_left_coordinate original_left_coordinate
    (chi_first_coordinate variance side E X p T u a ell).
Local Definition left_canonical_projection := left_coordinate_beta variance side E T a true W f_old z w_old.
Local Definition left_projection_agreement :=
  left_canonical_coordinate_comparison variance side E T a W f_old z w_old.
Local Definition left_canonical_route :=
  chain_three_maps W T left_route_start left_route_middle left_lift_coordinate f_old
    left_coordinate_association left_coordinate_whiskering left_canonical_projection.
Local Definition left_route_agreement :=
  chi_coordinate_route_congruence W T left_route_start left_route_middle left_lift_coordinate f_old
    left_coordinate_association left_coordinate_whiskering left_relative_coordinate left_canonical_projection left_projection_agreement.
Local Definition left_coordinate_paste :=
  cylinder_endpoint_chain W T left_route_start (thenm W (gen R 0) T left_point first_projection) f_old
    (PullbackEndpointProjectionPasting.post_path W (gen R 0) T first_projection left_composite left_point family_chi_left_composite)
    new_coordinate.
Local Definition left_canonical_naturality :=
  PullbackConeComparison.square_chain W T left_route_start f_old left_coordinate_paste left_coordinate_route left_canonical_route
    family_chi_left_restriction_coordinate_naturality left_route_agreement.

Definition family_chi_supplied_coordinate_bridge :=
  chi_coordinate_bridge W (gen R 0) T (gen R 1) right_composite left_composite f_old
    right_canonical_route left_canonical_route.

Definition family_chi_supplied_coordinate_bridge_comparison :=
  chi_coordinate_edge_pasting W (gen R 0) T (gen R 1) right_composite right_point left_point left_composite f_old
    right_naturality family_chi_restriction_carrier family_chi_left_composite old_coordinate new_coordinate
    right_canonical_route left_canonical_route right_canonical_naturality
    family_chi_restriction_carrier_coordinate left_canonical_naturality.

Definition family_chi_supplied_coordinate_bridge_comparison_type :=
  chi_coordinate_edge_pasting_type W (gen R 0) T (gen R 1) right_composite right_point left_point left_composite f_old
    right_naturality family_chi_restriction_carrier family_chi_left_composite right_canonical_route left_canonical_route.

Definition family_chi_restriction_square :=
  chain_three_maps W (gen R 0) right_composite right_point left_point left_composite
    right_naturality family_chi_restriction_carrier
    (reverse_map_equality W (gen R 0) left_composite left_point family_chi_left_composite).

Local Opaque thenm cylinder_endpoint_chain.
Local Lemma family_chi_left_restriction_and_coordinate_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma S star) ->
  derivable Sigma (j_tm Gamma t (mapT S X)) ->
  Forall (derivable Sigma) (families_ok Gamma [Fibration X variance side G]) ->
  derivable Sigma (j_tm Gamma family_chi_left_restriction
    (mapT restricted_family_chi_left (chosen_chi_left variance side X G))) /\
  derivable Sigma (j_tm Gamma family_chi_left_composite
    (eqm W (chosen_chi_right variance side X G)
      (thenm W (chosen_chi_left variance side X G) (chosen_chi_right variance side X G)
        family_chi_left_restriction (chosen_chi_forward variance side X G))
      (chi_cone_lift variance side E X p T u a ell W f_old z w_old))) /\
  derivable Sigma (j_tm Gamma family_chi_restriction_m
    (right_restriction_m_comparison_type variance side E X p T u a ell V h W f z w)) /\
  derivable Sigma (j_tm Gamma family_chi_restriction_k
    (right_restriction_k_comparison_type variance side E X p T u a ell V h W f z w)) /\
  derivable Sigma (j_tm Gamma family_chi_restriction_last
    (right_restriction_last_comparison_type variance side E X p T u a ell V h W f z w)) /\
  derivable Sigma (j_tm Gamma family_chi_restriction_carrier
    (eqm W (gen R 0) (lft R [old_r; old_k; old_m; z; f_old; W] 0)
      (chi_cone_lift variance side E X p T u a ell W f_old z w_old))) /\
  derivable Sigma (j_tm Gamma family_restricted_chi (mapT W (gen Q 0))) /\
  derivable Sigma (j_tm Gamma family_chi_restriction_carrier_coordinate family_chi_restriction_carrier_coordinate_type) /\
  derivable Sigma (j_tm Gamma family_chi_right_restriction_coordinate_naturality
    family_chi_right_restriction_coordinate_naturality_type) /\
  derivable Sigma (j_tm Gamma family_chi_left_restriction_coordinate_naturality
    family_chi_left_restriction_coordinate_naturality_type) /\
  derivable Sigma (j_tm Gamma family_chi_supplied_coordinate_bridge_comparison
    family_chi_supplied_coordinate_bridge_comparison_type) /\
  derivable Sigma (j_tm Gamma family_chi_restriction_square (eqm W (gen R 0) right_composite left_composite)).
Proof.
  intros registry X_type S_type t_type family.
  pose proof (fun k => fibration_part_typed Sigma Gamma X variance side G k family) as part_type.
  pose proof (part_type 0 ltac:(cbv; lia)) as E_type.
  pose proof (part_type 1 ltac:(cbv; lia)) as p_type.
  pose proof (part_type 2 ltac:(cbv; lia)) as a_type.
  pose proof (part_type 4 ltac:(cbv; lia)) as ell_type.
  destruct (fibration_comma_typed Sigma Gamma variance side E X p registry E_type X_type p_type)
    as (T_type & u_type & _ & _).
  destruct (family_pullback_comma_typed Sigma Gamma variance side E S X p t registry
    E_type S_type X_type p_type t_type) as (V_type & _ & _ & _ & h_type & _).
  pose proof (chi_left_restriction_typed Sigma Gamma variance side E T a V h
    registry E_type T_type a_type V_type h_type) as left_typed.
  split; [exact left_typed|].
  assert (left_args : derivable Sigma (j_args Gamma [w_old; z; f_old; W] (sg_ctx (entries (Lsg variance side T E a))))).
  { set (original := Lsg variance side T E a).
    change (derivable Sigma (j_tm Gamma (lft original [w_old; z; f_old; W] 0) (mapT W (gen original 0))))
      in left_typed.
    apply term_derivation_iff in left_typed as (ps & row & premises).
    destruct (lift_rule_inputs _ _ _ _ _ _ _ row premises) as (_ & _ & _ & args). exact args. }
  pose proof (chi_left_lift_naturality_typed Sigma Gamma variance side E X p T u a ell W f_old z w_old
    registry E_type X_type p_type T_type u_type a_type ell_type left_args) as left_natural.
  split.
  - exact left_natural.
  - pose proof (thenm_typed Sigma Gamma V T E h a V_type T_type E_type h_type a_type) as restricted_a.
    destruct (lax_comma_generators_typed Sigma Gamma variance side V E (thenm V T E h a)
      registry V_type E_type restricted_a) as (W_type & f_type & z_type & w_type).
    destruct (chi_restriction_boundaries_typed Sigma Gamma variance side E X p T u a ell V h W f z w
      registry E_type X_type p_type T_type u_type a_type ell_type V_type h_type W_type f_type z_type w_type)
      as (m_path & k_path).
    split; [exact m_path|]. split; [exact k_path|].
    pose proof (chi_restriction_last_typed variance side E X p T u a ell V h W f z w Sigma Gamma
      registry E_type X_type p_type T_type u_type a_type ell_type V_type h_type W_type f_type z_type w_type) as final_path.
    split; [exact final_path|].
    rewrite right_restriction_last_comparison_shape in final_path.
    pose proof (thenm_typed Sigma Gamma V T E h u V_type T_type E_type h_type u_type) as restricted_u.
    pose proof (pre_lift_cell_typed Sigma Gamma variance side V T E h u a ell
      registry V_type T_type E_type h_type u_type a_type ell_type) as restricted_ell.
    pose proof (chi_cone_lift_typed Sigma Gamma variance side E X p V (thenm V T E h u) (thenm V T E h a)
      (pre_lift_cell variance side V T E h u a ell) W f z w registry E_type X_type p_type V_type
      restricted_u restricted_a restricted_ell W_type f_type z_type w_type) as restricted_lift.
    pose proof restricted_lift as restricted_map.
    unfold chi_cone_lift in restricted_lift.
    apply term_derivation_iff in restricted_lift as (ps & row & premises).
    destruct (lift_rule_inputs _ _ _ _ _ _ _ row premises) as (_ & _ & _ & restricted_args).
    pose proof (chi_right_restriction_point_typed Sigma Gamma variance side E X p T u a ell V h W f z
      (nth 2 (ChiRestrictionBoundary.restricted_image variance side E X p T u a ell V h W f z w) (var 0))
      (nth 1 (ChiRestrictionBoundary.restricted_image variance side E X p T u a ell V h W f z w) (var 0))
      (nth 0 (ChiRestrictionBoundary.restricted_image variance side E X p T u a ell V h W f z w) (var 0))
      registry E_type X_type p_type T_type u_type a_type ell_type V_type h_type restricted_args) as old_args.
    cbv zeta in old_args.
    change (derivable Sigma (j_args Gamma [old_r; old_k; old_m; z; f_old; W] (sg_ctx (entries R)))) in old_args.
    destruct (read_right_cone Sigma Gamma variance side E X p T u a ell W f_old z old_m old_k old_r old_args)
      as (old_source & old_k_type & old_r_type).
    destruct (read_left_cone Sigma Gamma variance side E T a W f_old z w_old left_args)
      as (_ & f_old_type & _ & w_old_type).
    pose proof (chi_cone_lift_typed Sigma Gamma variance side E X p T u a ell W f_old z w_old
      registry E_type X_type p_type T_type u_type a_type ell_type W_type f_old_type z_type w_old_type) as original_image.
    unfold chi_cone_lift in original_image.
    apply term_derivation_iff in original_image as (ps' & row' & premises').
    destruct (lift_rule_inputs _ _ _ _ _ _ _ row' premises') as (_ & _ & _ & original_args).
    destruct (read_right_cone Sigma Gamma variance side E X p T u a ell W f_old z new_m new_k new_r original_args)
      as (new_source & new_k_type & _).
    change (derivable Sigma (j_tm Gamma family_chi_restriction_m
      (eqT (arrv variance side W E (thenm W T E f_old u) z) old_m new_m))) in m_path.
    change (derivable Sigma (j_tm Gamma family_chi_restriction_k
      (eqT (ChiConeStructures.right_cone_base_type variance side E X p T a W f_old z) old_k new_k))) in k_path.
    pose proof (right_cone_carrier_comparison_typed variance side E X p T u a ell W f_old z old_m old_k old_r
      new_m new_k new_r family_chi_restriction_m family_chi_restriction_k family_chi_restriction_last Sigma Gamma
      registry E_type X_type p_type T_type u_type a_type ell_type old_source old_k_type old_r_type
      new_source new_k_type m_path k_path final_path) as carrier.
    change (derivable Sigma (j_tm Gamma family_chi_restriction_carrier
      (eqm W (gen R 0) (lft R [old_r; old_k; old_m; z; f_old; W] 0)
        (lft R [new_r; new_k; new_m; z; f_old; W] 0)))) in carrier.
    rewrite <- original_lift_shape in carrier.
    split; [exact carrier|].
    split.
    { unfold family_restricted_chi. rewrite chi_at_generators. exact restricted_map. }
    pose proof (right_cone_carrier_coordinate_projection_typed variance side true E X p T u a ell W f_old z old_m old_k old_r
      new_m new_k new_r family_chi_restriction_m family_chi_restriction_k family_chi_restriction_last Sigma Gamma
      registry E_type X_type p_type T_type u_type a_type ell_type old_source old_k_type old_r_type
      new_source new_k_type m_path k_path final_path) as carrier_coordinate.
    pose proof (right_restriction_coordinate_naturality_typed variance side E X p T u a ell V h Sigma Gamma
      W f z image_m image_k image_r registry E_type X_type p_type T_type u_type a_type ell_type V_type h_type
      restricted_args) as right_coordinates.
    assert (right_projected : derivable Sigma (j_tm Gamma family_chi_right_restriction_coordinate_naturality
        family_chi_right_restriction_coordinate_naturality_type)).
    { unfold family_chi_right_restriction_coordinate_naturality_type.
      rewrite restricted_chi_image.
      unfold right_restriction_coordinate_naturality_type in right_coordinates. exact right_coordinates. }
    pose proof (chi_left_lift_coordinate_naturality_typed variance side E X p T u a ell Sigma Gamma W f_old z w_old
      registry E_type X_type p_type T_type u_type a_type ell_type left_args) as left_coordinates.
    split; [exact carrier_coordinate|].
    split; [exact right_projected|].
    assert (left_projected : derivable Sigma (j_tm Gamma family_chi_left_restriction_coordinate_naturality
        family_chi_left_restriction_coordinate_naturality_type)) by exact left_coordinates.
    split; [exact left_projected|].
    rewrite <- right_point_shape in carrier.
    pose proof (right_restriction_lift_naturality_typed variance side E X p T u a ell V h Sigma Gamma W f z
      (nth 2 restricted_image (var 0)) (nth 1 restricted_image (var 0)) (nth 0 restricted_image (var 0))
      registry E_type X_type p_type T_type u_type a_type ell_type V_type h_type restricted_args) as right_natural.
    rewrite right_composite_shape in right_natural.
    change (derivable Sigma (j_tm Gamma right_naturality (eqm W (gen R 0) right_composite right_point))) in right_natural.
    change (derivable Sigma (j_tm Gamma family_chi_left_composite (eqm W (gen R 0) left_composite left_point))) in left_natural.
    pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry right_natural)) as right_eq.
    pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry left_natural)) as left_eq.
    destruct (reflexivity_cell_premises _ _ _ _ _ _ _ right_eq) as (map_formed & right_type & right_point_type & _).
    destruct (reflexivity_cell_premises _ _ _ _ _ _ _ left_eq) as (_ & left_type & left_point_type & _).
    destruct (Logic.proj1 (maps_formation_iff Sigma Gamma [W] (gen R 0)) map_formed) as (_ & R_type & _).
    split.
    { destruct (chi_restriction_coordinates_typed variance side E X p T u a ell V h Sigma Gamma registry
        E_type X_type p_type T_type u_type a_type ell_type V_type h_type) as (_ & pi_type & _).
      pose proof (selected_beta_from_lift_typed Sigma Gamma variance side true E X p T u a ell
        W f_old z old_m old_k old_r registry T_type right_point_type) as beta_old.
      pose proof (selected_beta_from_lift_typed Sigma Gamma variance side true E X p T u a ell
        W f_old z new_m new_k new_r registry T_type left_point_type) as beta_new.
      change (derivable Sigma (j_tm Gamma family_chi_left_restriction_coordinate_naturality
        (map_path_projection_type W (gen R 0) T (gen R 1) left_composite left_point f_old
          left_coordinate_route new_coordinate family_chi_left_composite))) in left_projected.
      change (derivable Sigma (j_tm Gamma family_chi_restriction_carrier_coordinate
        (map_path_projection_type W (gen R 0) T (gen R 1) right_point left_point f_old
          old_coordinate new_coordinate family_chi_restriction_carrier))) in carrier_coordinate.
      destruct (chi_right_structure Sigma Gamma variance side E X p V (thenm V T E h u) (thenm V T E h a)
        (pre_lift_cell variance side V T E h u a ell) registry E_type X_type p_type V_type restricted_u restricted_a
        restricted_ell) as (restricted_signed & _).
      pose proof (chi_right_coordinate_postcomposition_typed variance side E X p V (thenm V T E h u)
        (thenm V T E h a) (pre_lift_cell variance side V T E h u a ell) W T h f z image_m image_k image_r
        Sigma Gamma registry restricted_signed V_type T_type h_type restricted_args) as right_agreement.
      assert (right_canonical_ends : derivable Sigma (j_tm Gamma right_projection_agreement
        (eqq W T (thenm W (gen Q 0) T family_restricted_chi restricted_coordinate) f_old
          right_relative_coordinate right_canonical_projection))).
      { unfold right_canonical_projection.
        rewrite !restricted_chi_image, restricted_chi_projection_shape. exact right_agreement. }
      pose proof (relative_coordinate_change_typed W (gen Q 0) (gen R 0) T family_restricted_chi (gen R 1) right_point
        right_restrict f_old restricted_coordinate old_coordinate right_first right_naturality right_relative_coordinate
        right_canonical_projection family_chi_right_restriction_coordinate_naturality right_projection_agreement
        Sigma Gamma registry W_type T_type right_projected right_canonical_ends) as canonical_right.
      pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry canonical_right)) as right_formed.
      pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry left_projected)) as left_formed.
      destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ right_formed) as (_ & _ & right_route & _).
      destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ left_formed) as (_ & _ & left_route & _).
      change (derivable Sigma (j_tm Gamma right_canonical_route
        (eqm W T (thenm W (gen R 0) T right_composite (gen R 1)) f_old))) in right_route.
      change (derivable Sigma (j_tm Gamma left_coordinate_route
        (eqm W T (thenm W (gen R 0) T left_composite (gen R 1)) f_old))) in left_route.
      pose proof (left_canonical_coordinate_comparison_typed Sigma Gamma variance side E T a W f_old z w_old
        registry E_type T_type a_type left_args) as projection_agreement.
      pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry projection_agreement)) as canonical_formed.
      destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ canonical_formed) as (_ & _ & canonical_projection & _).
      pose proof (chi_coordinate_route_congruence_typed Sigma Gamma W T left_route_start left_route_middle
        left_lift_coordinate f_old left_coordinate_association left_coordinate_whiskering left_relative_coordinate
        left_canonical_projection left_projection_agreement W_type T_type left_route canonical_projection
        projection_agreement) as route_agreement.
      pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry route_agreement)) as route_formed.
      destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ route_formed) as (_ & _ & canonical_route & _).
      destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ left_formed) as (left_map & itinerary & _ & _).
      destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ left_map) as (_ & left_start & _ & _).
      pose proof (PullbackConeComparison.square_chain_typed Sigma Gamma W T left_route_start f_old
        left_coordinate_paste left_coordinate_route left_canonical_route family_chi_left_restriction_coordinate_naturality
        left_route_agreement W_type T_type left_start f_old_type itinerary left_route canonical_route left_projected route_agreement)
        as canonical_left.
      exact (chi_coordinate_edge_pasting_typed Sigma Gamma W (gen R 0) T (gen R 1)
        right_composite right_point left_point left_composite f_old right_naturality family_chi_restriction_carrier
        family_chi_left_composite old_coordinate new_coordinate right_canonical_route left_canonical_route
        right_canonical_naturality family_chi_restriction_carrier_coordinate
        left_canonical_naturality W_type R_type T_type pi_type right_type right_point_type
        left_point_type left_type f_old_type right_natural carrier left_natural beta_old beta_new right_route canonical_route
        canonical_right carrier_coordinate canonical_left). }
    pose proof (reverse_map_equality_typed Sigma Gamma W (gen R 0) left_composite left_point family_chi_left_composite
      W_type R_type left_type left_point_type left_natural) as left_reverse.
    exact (chain_three_maps_typed Sigma Gamma W (gen R 0) right_composite right_point left_point left_composite
      right_naturality family_chi_restriction_carrier _ W_type R_type right_type right_point_type left_point_type left_type
      right_natural carrier left_reverse).
Qed.

Theorem family_chi_left_restriction_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma S star) ->
  derivable Sigma (j_tm Gamma t (mapT S X)) ->
  Forall (derivable Sigma) (families_ok Gamma [Fibration X variance side G]) ->
  derivable Sigma (j_tm Gamma family_chi_left_restriction
    (mapT restricted_family_chi_left (chosen_chi_left variance side X G))) /\
  derivable Sigma (j_tm Gamma family_chi_left_composite
    (eqm W (chosen_chi_right variance side X G)
      (thenm W (chosen_chi_left variance side X G) (chosen_chi_right variance side X G)
        family_chi_left_restriction (chosen_chi_forward variance side X G))
      (chi_cone_lift variance side E X p T u a ell W f_old z w_old))) /\
  derivable Sigma (j_tm Gamma family_chi_restriction_m
    (right_restriction_m_comparison_type variance side E X p T u a ell V h W f z w)) /\
  derivable Sigma (j_tm Gamma family_chi_restriction_k
    (right_restriction_k_comparison_type variance side E X p T u a ell V h W f z w)) /\
  derivable Sigma (j_tm Gamma family_chi_restriction_last
    (right_restriction_last_comparison_type variance side E X p T u a ell V h W f z w)) /\
  derivable Sigma (j_tm Gamma family_chi_restriction_carrier
    (eqm W (gen R 0) (lft R [old_r; old_k; old_m; z; f_old; W] 0)
      (chi_cone_lift variance side E X p T u a ell W f_old z w_old))) /\
  derivable Sigma (j_tm Gamma family_restricted_chi (mapT W (gen Q 0))) /\
  derivable Sigma (j_tm Gamma family_chi_restriction_square (eqm W (gen R 0) right_composite left_composite)).
Proof.
  intros registry X_type S_type t_type family.
  destruct (family_chi_left_restriction_and_coordinate_typed Sigma Gamma registry X_type S_type t_type family)
    as (left & composite & m_path & k_path & last & carrier & chi_typed & _ & _ & _ & _ & square).
  repeat split; assumption.
Qed.

Theorem family_chi_restriction_carrier_coordinate_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma S star) ->
  derivable Sigma (j_tm Gamma t (mapT S X)) ->
  Forall (derivable Sigma) (families_ok Gamma [Fibration X variance side G]) ->
  derivable Sigma (j_tm Gamma family_chi_restriction_carrier_coordinate family_chi_restriction_carrier_coordinate_type).
Proof.
  intros registry X_type S_type t_type family.
  destruct (family_chi_left_restriction_and_coordinate_typed Sigma Gamma registry X_type S_type t_type family)
    as (_ & _ & _ & _ & _ & _ & _ & coordinate & _).
  exact coordinate.
Qed.

Theorem family_chi_restriction_outer_coordinates_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma S star) ->
  derivable Sigma (j_tm Gamma t (mapT S X)) ->
  Forall (derivable Sigma) (families_ok Gamma [Fibration X variance side G]) ->
  derivable Sigma (j_tm Gamma family_chi_right_restriction_coordinate_naturality
    family_chi_right_restriction_coordinate_naturality_type) /\
  derivable Sigma (j_tm Gamma family_chi_left_restriction_coordinate_naturality
    family_chi_left_restriction_coordinate_naturality_type).
Proof.
  intros registry X_type S_type t_type family.
  destruct (family_chi_left_restriction_and_coordinate_typed Sigma Gamma registry X_type S_type t_type family)
    as (_ & _ & _ & _ & _ & _ & _ & _ & right_coordinate & left_coordinate & _).
  exact (conj right_coordinate left_coordinate).
Qed.

Theorem family_chi_supplied_coordinate_bridge_comparison_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma S star) ->
  derivable Sigma (j_tm Gamma t (mapT S X)) ->
  Forall (derivable Sigma) (families_ok Gamma [Fibration X variance side G]) ->
  derivable Sigma (j_tm Gamma family_chi_supplied_coordinate_bridge_comparison
    family_chi_supplied_coordinate_bridge_comparison_type).
Proof.
  intros registry X_type S_type t_type family.
  destruct (family_chi_left_restriction_and_coordinate_typed Sigma Gamma registry X_type S_type t_type family)
    as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & bridge & _).
  exact bridge.
Qed.
End Restriction.
End FamilyChiLeftRestrictionProofs.
