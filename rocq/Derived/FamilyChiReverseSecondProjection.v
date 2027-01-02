From CaTTExp.Kernel Require Judgments.
From CaTTExp.Facts Require CompleteSubstitution MorphismTelescopeFormation FibrationSubstitution
  ConeSubstitution SelfPullSubstitution LiftRenaming SourceSubstitution Substitution JudgmentPresentations
  SubstitutionJudgment TermFormation ConePartsSubstitution CylinderEvaluationPostcomposition
  FibrationCommaFormation PasteSubstitution PullConeSubstitution PullbackConeBaseNaturality
  PullbackEndpointProjectionPasting SignatureOverCellPartsSubstitution SelfPullDataSubstitution.
From CaTTExp.Derived Require ChiCommaEndomorphism OrdinaryContractionFrameComputation ChiCommaProjectionTerm
  ChiCommaProjectionMotive.
From Stdlib Require Lia.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Checker Require Import Check.
From CaTTExp.Facts Require Import RunSound CompleteSubstitution FibrationSubstitution JudgmentPresentations
  LiftRenaming PlacesAmbientSyntax Presupposition RecordedSignatureSyntax SignatureContractionSubstitution
  SignatureContextSubstitution SubstitutionInduction SubstitutionJudgment TermFormation
  ContractionReflexivityTyping CylinderEvaluationPostcomposition DirectedArrowEquality
  DirectedEndpointTransportLaws LaxCommaProjectionTransport ProductProjectionTyping
  PullbackEndpointProjectionPasting PullbackLiftTotalArrow PullbackSquarePastingLaws ResultTypeFormation
  UnaryArrowTransport UnaryMapEquations FamilyPullbackCommaTyping FibrationCommaFormation
  FibrationPremiseTyping FibrationUnaryWhiskering LiftCarrierFormation SelfPullCellCoherences
  SelfPullSupportingCoherences.
From CaTTExp.Derived Require Import ChiCommaEndomorphism ChiCommaProjectionMotive ChiConeStructures
  ChiCommaProjectionFormalFrame ChiCommaProjectionSecondFrame ChiCommaReturn ChiCommaProjectionTerm ChiTriangleTransportCancellation
  ChiCommaMorphismEndpoints ChiForwardNaturality ChiLeftInverse ChiLeftRestriction
  ChiLeftRestrictionNaturality ChiRestrictionEquation ChiRightKNormalization FamilyChiTriangleCoordinates
  FibrationCommaTyping FamilyChiRestrictionCones FamilyChiTriangleArrows.
From Stdlib Require Import Lia.

Module ChiCommaProjectionShift.
(* Ambient substitutions commute with the framed comma comparison. *)
Import Judgments.
Import CompleteSubstitution MorphismTelescopeFormation FibrationSubstitution ConeSubstitution SelfPullSubstitution LiftRenaming SourceSubstitution Substitution.
Import ChiCommaEndomorphism OrdinaryContractionFrameComputation.
Import ChiCommaProjectionTerm.
Import ChiCommaProjectionPoint.
Import ListNotations.

Local Lemma shifted_term f t :
  sub (up_sub 4 f) (sub (shift_variables 4) t) =
  sub (shift_variables 4) (sub f t).
Proof.
  transitivity (sub (fun i => wk 4 (f i)) t).
  - apply sub_tm_comp. intro i. unfold shift_variables. apply up_sub_shift.
  - symmetry. apply sub_tm_comp. intro i. symmetry. apply wk_as_sub.
Qed.

Local Lemma shifted_type f C :
  sub_ty (up_sub 4 (up_sub 4 f)) (sub_ty (up_sub 4 (shift_variables 4)) C) =
  sub_ty (up_sub 4 (shift_variables 4)) (sub_ty (up_sub 4 f) C).
Proof.
  transitivity (sub_ty (up_sub 4 (fun i => wk 4 (f i))) C).
  - apply sub_ty_comp, up_sub_comp. intro i. unfold shift_variables. apply up_sub_shift.
  - symmetry. apply sub_ty_comp, up_sub_comp. intro i. symmetry. apply wk_as_sub.
Qed.

Lemma comma_comparison_frame_substitution f variance side V E a W u y g :
  sub (up_sub 4 f) (ChiCommaProjectionPoint.comma_comparison_in_frame variance side V E a W u y g) =
  ChiCommaProjectionPoint.comma_comparison_in_frame variance side
    (sub f V) (sub f E) (sub f a) (sub f W) (sub f u) (sub f y) (sub f g).
Proof.
  unfold ChiCommaProjectionPoint.comma_comparison_in_frame, ordinary_contraction_in_frame.
  assert (width : forall V E a W u y g, tel_size (eLift (comma_sg variance side V E a) [g;y;u;W]) = 4).
  { destruct variance, side; reflexivity. }
  rewrite !width.
  cbn [sub tr_tm tr_motive sub_motive].
  unfold ChiCommaProjectionPoint.C, ChiCommaProjectionPoint.p, ChiCommaEndomorphism.motive.
  rewrite shifted_type, shifted_term.
  cbn [sub_tel tr_tel].
  repeat rewrite comma_sig_substitution.
  repeat rewrite shifted_term.
  unfold ChiCommaEndomorphism.U, ChiCommaEndomorphism.center.
  unfold ChiCommaEndomorphism.J, ChiCommaEndomorphism.args.
  rewrite subst_eqT, subst_reflT.
  change (wk_ty 4 (mapT W (gen (comma_sg variance side V E a) 0)))
    with (mapT (wk 4 W) (wk 4 (gen (comma_sg variance side V E a) 0))).
  rewrite !SelfPullSubstitution.subst_mapT.
  repeat rewrite sub_wk_ambient.
  cbn [sub tr_tm sub_ty tr_ty map].
  repeat rewrite comma_sig_substitution.
  repeat rewrite shifted_term.
  reflexivity.
Qed.
End ChiCommaProjectionShift.

Module ChiCommaProjectionMotiveAmbient.
(* Substitution and contraction for the first-coordinate compatibility motive. *)
Import Judgments.
Import Lia.
Import JudgmentPresentations SubstitutionJudgment TermFormation ConeSubstitution ConePartsSubstitution CylinderEvaluationPostcomposition FibrationSubstitution FibrationCommaFormation MorphismTelescopeFormation PasteSubstitution PullConeSubstitution PullbackConeBaseNaturality PullbackEndpointProjectionPasting SignatureOverCellPartsSubstitution SelfPullDataSubstitution.
Import ChiCommaEndomorphism ChiCommaProjectionMotive.
Import ChiCommaProjectionTerm.
Import ChiCommaProjectionPoint ChiCommaProjectionShift.
Import ListNotations.
Lemma comma_projection_motive_substitution first f variance side V E a W u y g :
  sub_ty (up_sub 4 f) (comma_projection_motive first variance side V E a W u y g) =
  comma_projection_motive first variance side
    (sub f V) (sub f E) (sub f a) (sub f W) (sub f u) (sub f y) (sub f g).
Proof.
  set (F := up_sub 4 f).
  assert (shift : forall t, sub F (wk 4 t) = wk 4 (sub f t)).
  { intro t. unfold F. apply SourceSubstitution.sub_wk_ambient. }
  pose proof (PullConeSubstitution.part_at_carrier_cone_substitution F
    (comma_sg variance side (wk 4 V) (wk 4 E) (wk 4 a)) (map (wk 4) [g;y;u;W]) (if first then 1 else 2)
    (SignatureOverCellPartsSubstitution.comma_signature_carrier_cone variance side (wk 4 V) (wk 4 E) (wk 4 a))) as part.
  rewrite comma_sig_substitution, !shift in part.
  cbn [sub_args map] in part. rewrite !shift in part.
  specialize (part ltac:(destruct first, variance, side; cbn; lia) ltac:(destruct first, variance, side; cbn; lia)).
  unfold comma_projection_motive. cbv zeta.
  destruct first; cbv iota;
  fold F;
  rewrite subst_eqq;
  unfold cylinder_endpoint_chain, span;
  rewrite !subst_glue, !subst_mH;
  cbn [sub_args map];
  rewrite !subst_glue, !subst_mH;
  cbn [sub_args map];
  rewrite (carried_substitution _ _ _ part), (drop_substitution _ _ _ part);
  cbn [sub_args map];
  unfold PullbackEndpointProjectionPasting.post_path;
  rewrite !PullbackConeBaseNaturality.unary_post_path_substitution, !subst_thenm;
  pose proof (comma_comparison_frame_substitution f variance side V E a W u y g) as compared;
  fold F in compared;
  rewrite compared;
  rewrite !shift;
  rewrite !subst_thenm;
  cbn [sub tr_tm map];
  rewrite !comma_sig_substitution;
  first [rewrite FibrationCommaFormation.first_beta_substitution by reflexivity | rewrite SignatureOverCellPartsSubstitution.comma_cone_beta_substitution by reflexivity];
  reflexivity.
Qed.
End ChiCommaProjectionMotiveAmbient.

Section ChiCommaProjectionFrameProofs.
(* Transport formal frame formation to an arbitrary ambient context. *)
Import ChiCommaProjectionMotiveAmbient.
Import ListNotations.
Local Abbreviation v := var.
Local Strategy 1000 [mor_ctx gens one_mor].

Local Lemma context_instance variance side V E a W u y g :
  sub_ctx (at_ [g;y;u;W;a;E;V])
    (comma_morphism_context variance side (v 6) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0)) =
  comma_morphism_context variance side V E a W u y g.
Proof.
  set (J := comma_sg variance side (v 6) (v 5) (v 4)).
  set (f := at_ [g;y;u;W;a;E;V]).
  assert (ops : operation_entries (entries J)) by
    exact (identity_chi_left_operations variance side (v 5) (v 6) (v 4)).
  pose proof (Logic.proj2 (Logic.proj2 (Logic.proj2 (RecordedSignatureSyntax.operation_entry_properties [] _ ops)))) as placed.
  assert (direction : Sg Last (entries J) = J) by (destruct variance, side; reflexivity).
  assert (width : total entry_size (entries J) = 4) by (destruct variance, side; reflexivity).
  change (sub_ctx f (mor_ctx (Sg Last (entries J))
    [v 0;v 1;v 2;v 3] (gens J) (one_mor Last (entries J) [v 0;v 1;v 2;v 3])) = comma_morphism_context variance side V E a W u y g).
  rewrite (lift_mor_context_placed_substitution f AnySignature Last (entries J) _ _ placed)
    by (rewrite width; reflexivity).
  rewrite direction, LiftRenaming.gens_substitution.
  assert (rows : substitute_entries f (entries J) = entries (sub_sg f J)).
  { symmetry. apply substitute_entries_direction. }
  rewrite rows. unfold J. rewrite comma_sig_substitution.
  unfold comma_morphism_context, ChiCommaEndomorphism.J, ChiCommaEndomorphism.args,
    ChiCommaEndomorphism.universal, ChiCommaEndomorphism.ones, f.
  reflexivity.
Qed.

Local Lemma comma_parameters_arguments Sigma Gamma variance side V E a W u y g :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma V star) ->
  derivable Sigma (j_tm Gamma E star) ->
  derivable Sigma (j_tm Gamma a (mapT V E)) ->
  derivable Sigma (j_tm Gamma W star) ->
  derivable Sigma (j_tm Gamma u (mapT W V)) ->
  derivable Sigma (j_tm Gamma y (mapT W E)) ->
  derivable Sigma (j_tm Gamma g (arrv variance side W E (thenm W V E u a) y)) ->
  derivable Sigma (j_sub Gamma [g;y;u;W;a;E;V] (tel_ctx (ChiCommaProjectionFormalFrame.parameters variance side))).
Proof.
  intros registry V_type E_type a_type W_type u_type y_type g_type.
  set (D := tel_ctx (ChiCommaProjectionFormalFrame.parameters variance side)).
  set (args := [g;y;u;W;a;E;V]).
  assert (source : derivable Sigma (j_ctx D)).
  { change Sigma with ([] ++ Sigma). apply derivable_registry_extension. apply ChiCommaProjectionFormalFrame.parameters_formed. }
  apply substitution_iff. split; [exact source|].
    unfold D, args. repeat (apply arguments_ext_iff; split); try assumption.
    - apply arguments_empty_iff. exact (term_context _ _ _ _ V_type).
    - destruct variance, side; exact g_type.
Qed.

Local Lemma transfer_frame_type Sigma D Gamma F F' args C C' :
  definitions_ok Sigma ->
  derivable Sigma (j_ty (F ++ D) C) ->
  derivable Sigma (j_sub Gamma args D) ->
  sub_ctx (at_ args) F = F' ->
  sub_ty (up_sub (length F) (at_ args)) C = C' ->
  derivable Sigma (j_ty (F' ++ Gamma) C').
Proof.
  intros registry formed input context_image type_image.
  pose proof (derivable_substitution_aligned Sigma registry _ formed D Gamma F (at_ args)
    eq_refl (complete_substitution_action Sigma D Gamma args input)) as image.
  change (derivable Sigma (j_ty (sub_ctx (at_ args) F ++ Gamma)
    (sub_ty (up_sub (length F) (at_ args)) C))) in image.
  now rewrite context_image, type_image in image.
Qed.

Theorem comma_projection_motive_formed first Sigma Gamma variance side V E a W u y g :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma V star) ->
  derivable Sigma (j_tm Gamma E star) ->
  derivable Sigma (j_tm Gamma a (mapT V E)) ->
  derivable Sigma (j_tm Gamma W star) ->
  derivable Sigma (j_tm Gamma u (mapT W V)) ->
  derivable Sigma (j_tm Gamma y (mapT W E)) ->
  derivable Sigma (j_tm Gamma g (arrv variance side W E (thenm W V E u a) y)) ->
  derivable Sigma (j_ty (comma_morphism_context variance side V E a W u y g ++ Gamma)
    (comma_projection_motive first variance side V E a W u y g)).
Proof.
  intros registry V_type E_type a_type W_type u_type y_type g_type.
  set (D := tel_ctx (ChiCommaProjectionFormalFrame.parameters variance side)).
  set (F := comma_morphism_context variance side (v 6) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0)).
  set (args := [g;y;u;W;a;E;V]).
  eapply (transfer_frame_type Sigma D Gamma F _ args (ChiCommaProjectionFormalFrame.template first variance side)).
  - exact registry.
  - change Sigma with ([] ++ Sigma). apply derivable_registry_extension. apply ChiCommaProjectionSecondFrame.comma_projection_frame_formed.
  - exact (comma_parameters_arguments Sigma Gamma variance side V E a W u y g registry
      V_type E_type a_type W_type u_type y_type g_type).
  - apply context_instance.
  - assert (width : length F = 4) by (destruct variance, side; reflexivity).
    rewrite width. unfold ChiCommaProjectionFormalFrame.template.
    rewrite comma_projection_motive_substitution. reflexivity.
Qed.
End ChiCommaProjectionFrameProofs.

Section ChiCommaProjectionCompatibilityProofs.
(* Project the comparison with a supplied comma morphism to its first component. *)
Import ChiCommaProjectionPoint ChiCommaProjectionReadout.
Import ListNotations.
(* Prefer unfolding local formulas when checking the specialized comparison. *)
Local Strategy 1000 [thenm].

Section Compatibility.
Context (variance : sign) (side : side) (V E a W u y g k beta_first beta_second directed : tm).
Local Abbreviation J := (comma_sg variance side V E a).
Local Abbreviation U := (gen J 0).
Local Abbreviation target := (thenm W U V k (gen J 1)).
Local Abbreviation first := (ChiCommaReturn.first variance side V E a W u y g k beta_first).
Local Abbreviation second := (ChiCommaReturn.second variance side V E a W u y g k beta_first beta_second).
Local Abbreviation entry := (ChiCommaReturn.morphism_entry variance side V E a W u y g k beta_first beta_second directed).
Local Abbreviation fields := [entry;second;first;k].
Local Definition comparison :=
  comma_projection_contraction true variance side V E a W u y g fields.
Definition chi_comma_first_projection :=
  comma_first_projection_readout variance side V E a W u y g k beta_first beta_second directed comparison.

Local Definition second_comparison :=
  comma_projection_contraction false variance side V E a W u y g fields.
Definition chi_comma_second_projection :=
  comma_second_projection_readout variance side V E a W u y g k beta_first beta_second directed second_comparison.

Theorem chi_comma_projections_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma V star) -> derivable Sigma (j_tm Gamma E star) ->
  derivable Sigma (j_tm Gamma a (mapT V E)) -> derivable Sigma (j_tm Gamma W star) ->
  derivable Sigma (j_tm Gamma u (mapT W V)) -> derivable Sigma (j_tm Gamma y (mapT W E)) ->
  derivable Sigma (j_tm Gamma g (arrv variance side W E (thenm W V E u a) y)) ->
  derivable Sigma (j_tm Gamma k (mapT W U)) ->
  derivable Sigma (j_tm Gamma beta_first (eqm W V target u)) ->
  derivable Sigma (j_tm Gamma beta_second (eqm W E (thenm W U E k (gen J 2)) y)) ->
  derivable Sigma (j_tm Gamma directed (ChiCommaReturn.directed_cone_type variance side V E a W u y g k beta_first beta_second)) ->
  derivable Sigma (j_tm Gamma chi_comma_first_projection
    (comma_first_projection_type variance side V E a W u y g k beta_first beta_second directed)) /\
  derivable Sigma (j_tm Gamma chi_comma_second_projection
    (comma_second_projection_type variance side V E a W u y g k beta_first beta_second directed)).
Proof.
  intros registry V_type E_type a_type W_type u_type y_type g_type k_type beta_type total_beta_type directed_type.
  destruct (ChiCommaReturn.chi_comma_fields_typed variance side V E a W u y g k beta_first beta_second directed
    Sigma Gamma registry V_type E_type a_type W_type u_type y_type g_type k_type beta_type total_beta_type directed_type)
    as (first_type & second_type & entry_type).
  pose proof (chi_comma_morphism_arguments_typed variance side V E a W u y g Sigma Gamma
    k first second entry registry V_type E_type a_type k_type first_type second_type entry_type) as typed_fields.
  pose proof (chi_comma_cone_comparison_typed variance side V E a W u y g Sigma Gamma
    fields registry V_type E_type a_type W_type u_type y_type g_type typed_fields) as compare_type.
  assert (compat : forall select_first,
    derivable Sigma (j_tm Gamma (comma_projection_contraction select_first variance side V E a W u y g fields)
      (comma_raw_projection_type variance side V E a W u y g select_first fields))).
  { intro select_first.
    pose proof (comma_projection_motive_formed select_first Sigma Gamma variance side V E a W u y g
      registry V_type E_type a_type W_type u_type y_type g_type) as motive_type.
    pose proof (comma_projection_point_typed variance side V E a W u y g select_first Sigma Gamma
      fields registry V_type E_type a_type W_type u_type y_type g_type typed_fields) as point_type.
    pose proof (comma_projection_contraction_typed select_first variance side V E a W u y g Sigma Gamma fields
      compare_type motive_type point_type) as compat_type.
    exact compat_type. }
  split.
  - exact (comma_first_projection_readout_typed variance side V E a W u y g k beta_first beta_second directed
    Sigma Gamma comparison registry V_type E_type a_type W_type u_type y_type g_type k_type beta_type compare_type (compat true)).
  - exact (comma_second_projection_readout_typed variance side V E a W u y g k beta_first beta_second directed
    Sigma Gamma second_comparison registry V_type E_type a_type W_type u_type y_type g_type k_type total_beta_type first_type compare_type (compat false)).
Qed.

Theorem chi_comma_first_projection_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma V star) -> derivable Sigma (j_tm Gamma E star) ->
  derivable Sigma (j_tm Gamma a (mapT V E)) -> derivable Sigma (j_tm Gamma W star) ->
  derivable Sigma (j_tm Gamma u (mapT W V)) -> derivable Sigma (j_tm Gamma y (mapT W E)) ->
  derivable Sigma (j_tm Gamma g (arrv variance side W E (thenm W V E u a) y)) ->
  derivable Sigma (j_tm Gamma k (mapT W U)) ->
  derivable Sigma (j_tm Gamma beta_first (eqm W V target u)) ->
  derivable Sigma (j_tm Gamma beta_second (eqm W E (thenm W U E k (gen J 2)) y)) ->
  derivable Sigma (j_tm Gamma directed (ChiCommaReturn.directed_cone_type variance side V E a W u y g k beta_first beta_second)) ->
  derivable Sigma (j_tm Gamma chi_comma_first_projection
    (comma_first_projection_type variance side V E a W u y g k beta_first beta_second directed)).
Proof.
  intros registry V_type E_type a_type W_type u_type y_type g_type k_type beta_type total_beta_type directed_type.
  exact (Logic.proj1 (chi_comma_projections_typed Sigma Gamma registry V_type E_type a_type W_type u_type y_type
    g_type k_type beta_type total_beta_type directed_type)).
Qed.
Theorem chi_comma_second_projection_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma V star) -> derivable Sigma (j_tm Gamma E star) ->
  derivable Sigma (j_tm Gamma a (mapT V E)) -> derivable Sigma (j_tm Gamma W star) ->
  derivable Sigma (j_tm Gamma u (mapT W V)) -> derivable Sigma (j_tm Gamma y (mapT W E)) ->
  derivable Sigma (j_tm Gamma g (arrv variance side W E (thenm W V E u a) y)) ->
  derivable Sigma (j_tm Gamma k (mapT W U)) ->
  derivable Sigma (j_tm Gamma beta_first (eqm W V target u)) ->
  derivable Sigma (j_tm Gamma beta_second (eqm W E (thenm W U E k (gen J 2)) y)) ->
  derivable Sigma (j_tm Gamma directed (ChiCommaReturn.directed_cone_type variance side V E a W u y g k beta_first beta_second)) ->
  derivable Sigma (j_tm Gamma chi_comma_second_projection
    (comma_second_projection_type variance side V E a W u y g k beta_first beta_second directed)).
Proof.
  intros registry V_type E_type a_type W_type u_type y_type g_type k_type beta_type total_beta_type directed_type.
  exact (Logic.proj2 (chi_comma_projections_typed Sigma Gamma registry V_type E_type a_type W_type u_type y_type
    g_type k_type beta_type total_beta_type directed_type)).
Qed.
End Compatibility.
End ChiCommaProjectionCompatibilityProofs.

Section ChiReverseLeftArrowProofs.
(* Transport the reverse input to the original left cone. *)
Import ListNotations.
Local Abbreviation v := var.
Local Abbreviation post := PullbackEndpointProjectionPasting.post_path.
Local Abbreviation move := PullbackLiftTotalArrow.move_lift_leg.

Section SourcePaths.
Context (W T E a u t rs ns coord reassoc nest : tm).
Local Definition left := thenm W T E u a.
Local Definition right := thenm W T E t a.
Local Definition reverse_source :=
  cylinder_endpoint_chain W E rs right ns
    (unary_map_span W E left rs right reassoc (post W T E a u t coord)) nest.
Local Definition point_source :=
  cylinder_endpoint_chain W E left right ns
    (reverse_map_equality W E right left (post W T E a t u (reverse_map_equality W T u t coord))) nest.
Local Definition source_type :=
  eqq W E left ns (cylinder_endpoint_chain W E left rs ns reassoc reverse_source) point_source.
End SourcePaths.

Local Definition parameters :=
  [star; star; star; mapT (v 1) (v 2); mapT (v 0) (v 1); mapT (v 0) (v 1);
   mapT (v 0) (v 2); mapT (v 0) (v 2); eqm (v 0) (v 1) (v 4) (v 5);
   eqm (v 0) (v 2) (thenm (v 0) (v 1) (v 2) (v 4) (v 3)) (v 6);
   eqm (v 0) (v 2) (thenm (v 0) (v 1) (v 2) (v 5) (v 3)) (v 7)].
Local Definition source_comparison W T E a u t rs ns coord reassoc nest :=
  gencoh parameters (source_type (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) (v 9) (v 10))
    [W; T; E; a; u; t; rs; ns; coord; reassoc; nest].

Local Lemma source_comparison_typed Sigma Gamma W T E a u t rs ns coord reassoc nest :
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma T star) -> derivable Sigma (j_tm Gamma E star) ->
  derivable Sigma (j_tm Gamma a (mapT T E)) -> derivable Sigma (j_tm Gamma u (mapT W T)) ->
  derivable Sigma (j_tm Gamma t (mapT W T)) -> derivable Sigma (j_tm Gamma rs (mapT W E)) ->
  derivable Sigma (j_tm Gamma ns (mapT W E)) -> derivable Sigma (j_tm Gamma coord (eqm W T u t)) ->
  derivable Sigma (j_tm Gamma reassoc (eqm W E (left W T E a u) rs)) ->
  derivable Sigma (j_tm Gamma nest (eqm W E (right W T E a t) ns)) ->
  derivable Sigma (j_tm Gamma (source_comparison W T E a u t rs ns coord reassoc nest)
    (source_type W T E a u t rs ns coord reassoc nest)).
Proof.
  intros W_type T_type E_type a_type u_type t_type rs_type ns_type coord_type reassoc_type nest_type.
  set (D := tel_ctx parameters).
  set (C := source_type (v 10) (v 9) (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0)).
  set (args := [nest; reassoc; coord; ns; rs; t; u; a; E; T; W]).
  lazymatch goal with |- ?result =>
    refine ((_ : derivable Sigma (j_tm Gamma (coh D C args) (C[^ args]))) <: result)
  end.
  apply (PullbackSquarePastingLaws.checked_pasting_coherence Sigma Gamma D C args 64 42).
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - repeat (apply arguments_ext_iff; split; [|assumption]).
    apply arguments_empty_iff. exact (term_context _ _ _ _ W_type).
Qed.

Local Definition target_type W E z :=
  let r := reflT (mapT W E) z in
  eqq W E z z (cylinder_endpoint_chain W E z z z r r) (reverse_map_equality W E z z r).
Local Definition target_comparison W E z :=
  gencoh [star; star; mapT (v 0) (v 1)] (target_type (v 0) (v 1) (v 2)) [W; E; z].
Local Lemma target_comparison_typed Sigma Gamma W E z :
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma E star) ->
  derivable Sigma (j_tm Gamma z (mapT W E)) ->
  derivable Sigma (j_tm Gamma (target_comparison W E z) (target_type W E z)).
Proof.
  intros W_type E_type z_type.
  set (D := tel_ctx [star; star; mapT (v 0) (v 1)]).
  set (C := target_type (v 2) (v 1) (v 0)).
  lazymatch goal with |- ?result =>
    refine ((_ : derivable Sigma (j_tm Gamma (coh D C [z; E; W]) (C[^ [z; E; W]]))) <: result)
  end.
  apply (PullbackSquarePastingLaws.checked_pasting_coherence Sigma Gamma D C [z; E; W] 38 26).
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - repeat (apply arguments_ext_iff; split; [|assumption]).
    apply arguments_empty_iff. exact (term_context _ _ _ _ W_type).
Qed.

Section Arrow.
Context (variance : sign) (side : side) (W T E a u t rs ns z coord reassoc nest w : tm).
Local Definition src := left W T E a u.
Local Definition chireverseleftarrow_first := reverse_source W T E a u t rs ns coord reassoc nest.
Local Definition point := point_source W T E a u t ns coord nest.
Local Definition r := reflT (mapT W E) z.
Local Definition reversed_r := reverse_map_equality W E z z r.
Local Definition partial := move variance side W E ns z rs z chireverseleftarrow_first r w.
Local Definition restored := move variance side W E rs z src z reassoc r partial.
Local Definition combined_source := cylinder_endpoint_chain W E src rs ns reassoc chireverseleftarrow_first.
Local Definition combined_target := cylinder_endpoint_chain W E z z z r r.
Local Definition joined := move variance side W E ns z src z combined_source combined_target w.
Local Definition direct := move variance side W E ns z src z point reversed_r w.
Local Definition regrouped := ChiTriangleTransportCancellation.pair_transport variance side W E
  ns z rs z src z chireverseleftarrow_first r reassoc r w.
Local Definition replaced := directed_endpoint_transport_congruence variance side W E ns z src z
  combined_source combined_target point reversed_r w w
  (source_comparison W T E a u t rs ns coord reassoc nest) (target_comparison W E z) (reflT (arrv variance side W E ns z) w).
Definition chi_reverse_left_arrow :=
  LaxCommaProjectionTransport.chain variance side W E src z restored direct restored
    (directed_arrow_equality_chain variance side W E src z restored joined direct regrouped replaced)
    (reflT (arrv variance side W E src z) restored).

Definition chi_reverse_left_arrow_type := eqT (arrv variance side W E src z) direct restored.

Theorem chi_reverse_left_arrow_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma T star) -> derivable Sigma (j_tm Gamma E star) ->
  derivable Sigma (j_tm Gamma a (mapT T E)) -> derivable Sigma (j_tm Gamma u (mapT W T)) ->
  derivable Sigma (j_tm Gamma t (mapT W T)) -> derivable Sigma (j_tm Gamma rs (mapT W E)) ->
  derivable Sigma (j_tm Gamma ns (mapT W E)) -> derivable Sigma (j_tm Gamma z (mapT W E)) ->
  derivable Sigma (j_tm Gamma coord (eqm W T u t)) ->
  derivable Sigma (j_tm Gamma reassoc (eqm W E src rs)) ->
  derivable Sigma (j_tm Gamma nest (eqm W E (right W T E a t) ns)) ->
  derivable Sigma (j_tm Gamma chireverseleftarrow_first (eqm W E rs ns)) ->
  derivable Sigma (j_tm Gamma w (arrv variance side W E ns z)) ->
  derivable Sigma (j_tm Gamma chi_reverse_left_arrow chi_reverse_left_arrow_type).
Proof.
  intros registry W_type T_type E_type a_type u_type t_type rs_type ns_type z_type
    coord_type reassoc_type nest_type first_type w_type.
  pose proof (thenm_typed Sigma Gamma W T E u a W_type T_type E_type u_type a_type) as src_type.
  pose proof (unary_map_refl_typed Sigma Gamma W E z W_type E_type z_type) as refl_z.
  pose proof (PullbackLiftTotalArrow.move_lift_leg_typed Sigma Gamma variance side W E ns z rs z chireverseleftarrow_first r w
    W_type E_type ns_type z_type rs_type z_type first_type refl_z w_type) as partial_type.
  pose proof (PullbackLiftTotalArrow.move_lift_leg_typed Sigma Gamma variance side W E rs z src z reassoc r partial
    W_type E_type rs_type z_type src_type z_type reassoc_type refl_z partial_type) as restored_type.
  pose proof (ChiTriangleTransportCancellation.pair_transport_typed Sigma Gamma variance side W E ns z rs z src z
    chireverseleftarrow_first r reassoc r w registry W_type E_type restored_type) as grouped.
  destruct (LaxCommaProjectionTransport.directed_equality_endpoints Sigma Gamma variance side W E src z
    _ _ _ registry grouped) as (_ & joined_type).
  pose proof (source_comparison_typed Sigma Gamma W T E a u t rs ns coord reassoc nest W_type T_type E_type
    a_type u_type t_type rs_type ns_type coord_type reassoc_type nest_type) as source_eq.
  pose proof (target_comparison_typed Sigma Gamma W E z W_type E_type z_type) as target_eq.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry source_eq)) as source_formed.
  destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ source_formed) as (_ & source1_type & source2_type & _).
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry target_eq)) as target_formed.
  destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ target_formed) as (_ & target1_type & target2_type & _).
  pose proof (directed_arrow_refl_typed Sigma Gamma variance side W E ns z w registry w_type) as w_refl.
  pose proof (directed_endpoint_transport_congruence_typed Sigma Gamma variance side W E ns z src z _ _ _ _ w w _ _ _
    W_type E_type ns_type z_type src_type z_type source1_type target1_type source2_type target2_type w_type w_type
    source_eq target_eq w_refl) as normalized.
  destruct (LaxCommaProjectionTransport.directed_equality_endpoints Sigma Gamma variance side W E src z
    _ _ _ registry normalized) as (_ & direct_type).
  pose proof (directed_arrow_equality_chain_typed Sigma Gamma variance side W E src z _ _ _ _ _ registry W_type E_type
    src_type z_type restored_type joined_type direct_type grouped normalized) as restore_comparison.
  pose proof (directed_arrow_refl_typed Sigma Gamma variance side W E src z restored registry restored_type) as restored_refl.
  exact (LaxCommaProjectionTransport.chain_typed Sigma Gamma variance side W E src z _ _ _ _ _
    W_type E_type src_type z_type restored_type direct_type restored_type restore_comparison restored_refl).
Qed.
End Arrow.
End ChiReverseLeftArrowProofs.

Section FamilyChiReverseSecondProjectionProofs.
(* The reverse-then-forward χ composite has the original left projection. *)
Import ChiCommaProjectionReadout FamilyChiRestrictionCone FamilyChiRestrictionReverse FamilyChiTriangleArrow.
Import ListNotations.

Section SecondProjection.
Context (variance : sign) (side : side) (S X t : tm) (G : list tm).
Local Abbreviation E := (part_of G 0).
Local Abbreviation p := (part_of G 1).
Local Abbreviation a := (part_of G 2).
Local Abbreviation T := (FamilyChiTriangleCoordinates.T variance side X G).
Local Abbreviation V := (FamilyChiTriangleCoordinates.V variance side S X t G).
Local Abbreviation h := (FamilyChiTriangleCoordinates.h variance side S X t G).
Local Abbreviation L := (FamilyChiTriangleCoordinates.L variance side X G).
Local Abbreviation U := (gen L 0).
Local Abbreviation J := (FamilyChiTriangleCoordinates.J variance side S X t G).
Local Abbreviation W := (gen J 0).
Local Abbreviation A := (FamilyChiTriangleCoordinates.A variance side S X t G).
Local Abbreviation Q := (FamilyChiTriangleCoordinates.Q variance side S X t G).
Local Abbreviation f := (FamilyChiTriangleCoordinates.forward variance side S X t G).
Local Abbreviation b := (FamilyChiTriangleCoordinates.backward variance side S X t G).
Local Abbreviation r := (FamilyChiTriangleCoordinates.restrict_left variance side S X t G).
Local Abbreviation t_R := (FamilyChiTriangleCoordinates.reverse_t variance side S X t G).
Local Abbreviation z := (FamilyChiTriangleCoordinates.reverse_z variance side S X t G).
Local Abbreviation w := (FamilyChiTriangleCoordinates.reverse_w variance side S X t G).
Local Abbreviation d := (gen Q 2).
Local Abbreviation loc := (FamilyChiRestrictionReverse.t_T variance side S X t G).
Local Abbreviation rs := (FamilyChiRestrictionReverse.restricted_start variance side S X t G).
Local Abbreviation ns := (FamilyChiRestrictionReverse.nested_start variance side S X t G).
Local Abbreviation w_d := (FamilyChiRestrictionReverse.original_arrow variance side S X t G).
Local Abbreviation coord := (family_chi_coordinate_comparison variance side S X t G).
Local Definition point_coordinate := thenm A V T t_R h.
Local Definition restored_arrow := restrict_m variance side E T a V h A t_R z w.
Local Definition point_lift := chi_left_restricted_lift variance side E T a V h A t_R z w.
Local Definition beta_point := reverse_map_equality A T point_coordinate loc coord.
Local Definition beta_total := reflT (mapT A E) z.
Local Definition reassociate_source := assoc3 A V T E t_R h a.
Local Definition reassociate_old := assoc3 A U T E d (gen L 1) a.
Local Definition point_arrow_comparison :=
  chi_reverse_left_arrow variance side A T E a point_coordinate loc rs ns z coord reassociate_source reassociate_old w_d.
Local Definition point_comparison :=
  chi_comma_cone_to_map variance side T E a A point_coordinate z restored_arrow d beta_point beta_total point_arrow_comparison.
Local Definition left_composite := family_chi_reverse_through_left variance side S X t G.

Definition family_chi_reverse_then_forward := thenm A W A b f.
Definition family_chi_reverse_second_projection :=
  chain_three_maps A U (thenm A A U family_chi_reverse_then_forward d) (thenm A W U b (thenm W A U f d))
    left_composite d
    (assoc3 A W A U b f d)
    (wh A W U b (thenm W A U f d) r (family_chi_restriction_second_projection variance side S X t G))
    (ChiRightKNormalization.pair_map_comparison A U left_composite point_lift d
      (chi_left_restriction_naturality variance side E T a V h A t_R z w) point_comparison).

Local Opaque thenm assoc3 wh postc glue cone_beta.

Local Lemma reverse_source_shape :
  FamilyChiRestrictionReverse.source_path variance side S X t G =
    chireverseleftarrow_first A T E a point_coordinate loc rs ns coord reassociate_source reassociate_old.
Proof.
  unfold FamilyChiRestrictionReverse.source_path, FamilyChiRestrictionReverse.start_path, FamilyChiRestrictionReverse.end_path,
    FamilyChiRestrictionReverse.original_start, FamilyChiRestrictionReverse.through_T, chireverseleftarrow_first,
    reverse_source, right.
  reflexivity.
Qed.

Local Lemma reverse_arrow_shape :
  w = partial variance side A T E a point_coordinate loc rs ns z
    coord reassociate_source reassociate_old w_d.
Proof.
  unfold FamilyChiTriangleCoordinates.reverse_w, FamilyChiRestrictionReverse.restricted_arrow,
    partial, r.
  now rewrite reverse_source_shape.
Qed.

Local Lemma restored_arrow_shape :
  restored_arrow = restored variance side A T E a point_coordinate loc rs ns z
    coord reassociate_source reassociate_old w_d.
Proof.
  unfold restored_arrow, restrict_m, ChiRestrictionEquation.source, ChiRestrictionEquation.target,
    ChiRestrictionEquation.restrict, ChiRestrictionEquation.tt_, ChiRestrictionEquation.reassociate,
    restored, src, left, r.
  now rewrite reverse_arrow_shape.
Qed.

Local Lemma point_arrow_type :
  ChiCommaReturn.directed_cone_type variance side T E a A point_coordinate z restored_arrow d beta_point beta_total =
  chi_reverse_left_arrow_type variance side A T E a point_coordinate loc rs ns z coord reassociate_source reassociate_old w_d.
Proof.
  rewrite restored_arrow_shape.
  unfold chi_reverse_left_arrow_type, ChiCommaReturn.directed_cone_type, ChiCommaReturn.restricted_arrow,
    ChiCommaReturn.start, ChiCommaReturn.finish, ChiCommaReturn.new_source, ChiCommaReturn.source_of_generator,
    ChiCommaReturn.new_target, ChiCommaReturn.old_source, chi_comma_source_back, direct,
    src, point, reversed_r, r,
    point_source, left, right.
  unfold beta_point, beta_total, FamilyChiTriangleCoordinates.reverse_z,
    FamilyChiRestrictionReverse.z, FamilyChiRestrictionReverse.t_T, FamilyChiRestrictionReverse.nested_start,
    FamilyChiRestrictionReverse.original_arrow, FamilyChiRestrictionReverse.L0, FamilyChiRestrictionReverse.d,
    FamilyChiRestrictionReverse.W, FamilyChiRestrictionReverse.L, FamilyChiRestrictionReverse.Q,
    FamilyChiRestrictionReverse.T, FamilyChiRestrictionReverse.E, FamilyChiRestrictionReverse.p,
    FamilyChiRestrictionReverse.a, FamilyChiTriangleCoordinates.L, FamilyChiTriangleCoordinates.A,
    FamilyChiTriangleCoordinates.Q, FamilyChiTriangleCoordinates.T, FamilyChiTriangleCoordinates.E,
    FamilyChiTriangleCoordinates.p, FamilyChiTriangleCoordinates.a.
  reflexivity.
Qed.

Definition reverse_point_projection :=
  chi_comma_first_projection variance side T E a A point_coordinate z restored_arrow d
    beta_point beta_total point_arrow_comparison.

Definition reverse_point_projection_type :=
  comma_first_projection_type variance side T E a A point_coordinate z restored_arrow d
    beta_point beta_total point_arrow_comparison.

Theorem family_chi_reverse_projections_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma S star) ->
  derivable Sigma (j_tm Gamma t (mapT S X)) ->
  Forall (derivable Sigma) (families_ok Gamma [Fibration X variance side G]) ->
  derivable Sigma (j_tm Gamma family_chi_reverse_second_projection
    (eqm A U (thenm A A U family_chi_reverse_then_forward d) d)) /\
  derivable Sigma (j_tm Gamma reverse_point_projection reverse_point_projection_type).
Proof.
  intros registry X_type S_type t_type family.
  pose proof (fun i => fibration_part_typed Sigma Gamma X variance side G i family) as parts.
  pose proof (parts 0 ltac:(cbv; lia)) as E_type.
  pose proof (parts 1 ltac:(cbv; lia)) as p_type.
  pose proof (parts 2 ltac:(cbv; lia)) as a_type.
  destruct (fibration_comma_typed Sigma Gamma variance side E X p registry E_type X_type p_type) as (T_type & _).
  destruct (family_pullback_comma_typed Sigma Gamma variance side E S X p t registry
    E_type S_type X_type p_type t_type) as (V_type & _ & _ & _ & h_type & _).
  destruct (FamilyChiTriangleArrow.triangle_inputs_typed variance side S X t G Sigma Gamma registry X_type S_type t_type family)
    as (_ & _ & W_type & A_type & endpoint_type & _ & _ & _ & f_type & b_type).
  destruct (family_chi_restriction_reverse_input_typed variance side S X t G Sigma Gamma registry X_type S_type t_type family)
    as [U_type d_type old_source_type z_L_type w_L_type reverse_source_type].
  destruct (family_chi_restriction_reverse_typed variance side S X t G Sigma Gamma registry X_type S_type t_type family)
    as (coordinate_type & _).
  pose proof b_type as lift.
  change (derivable Sigma (j_tm Gamma (lft J [w; z; t_R; A] 0) (mapT A W))) in lift.
  apply term_derivation_iff in lift as (ps & row & premises).
  destruct (lift_rule_inputs _ _ _ _ _ _ _ row premises) as (_ & _ & _ & fields).
  destruct (read_left_cone Sigma Gamma variance side E V (FamilyChiTriangleCoordinates.endpoint variance side S X t G)
    A t_R z w fields) as (_ & t_R_type & z_type & w_type).
  destruct (lax_comma_generators_typed Sigma Gamma variance side T E a registry T_type E_type a_type)
    as (_ & t_L_type & _ & _).
  pose proof (chi_left_restriction_naturality_typed Sigma Gamma variance side E T a V h A t_R z w registry
    E_type T_type a_type V_type h_type fields) as natural.
  pose proof (thenm_typed Sigma Gamma A V T t_R h A_type V_type T_type t_R_type h_type) as point_coordinate_type.
  pose proof (thenm_typed Sigma Gamma A U T d (gen L 1) A_type U_type T_type d_type t_L_type) as loc_type.
  pose proof (thenm_typed Sigma Gamma A V E t_R (FamilyChiTriangleCoordinates.endpoint variance side S X t G)
    A_type V_type E_type t_R_type endpoint_type) as rs_type.
  pose proof (thenm_typed Sigma Gamma A U E d (thenm U T E (gen L 1) a) A_type U_type E_type d_type old_source_type) as ns_type.
  pose proof (thenm_typed Sigma Gamma A T E point_coordinate a A_type T_type E_type point_coordinate_type a_type)
    as point_source_type.
  pose proof (assoc3_typed Sigma Gamma A V T E t_R h a A_type V_type T_type E_type t_R_type h_type a_type) as src_assoc.
  pose proof (assoc3_typed Sigma Gamma A U T E d (gen L 1) a A_type U_type T_type E_type d_type t_L_type a_type) as old_assoc.
  pose proof (unary_map_refl_typed Sigma Gamma A E z A_type E_type z_type) as total_beta_type.
  pose proof (pre_lift_cell_typed Sigma Gamma variance side A U E d (thenm U T E (gen L 1) a) (gen L 2) (gen L 3)
    registry A_type U_type E_type d_type old_source_type z_L_type w_L_type) as w_d_type.
  pose proof (PullbackLiftTotalArrow.move_lift_leg_typed Sigma Gamma variance side A E rs z (thenm A T E point_coordinate a)
    z reassociate_source beta_total w A_type E_type rs_type z_type point_source_type z_type src_assoc total_beta_type w_type)
    as restored_type.
  pose proof (chi_reverse_left_arrow_typed variance side A T E a point_coordinate loc rs ns z
    coord reassociate_source reassociate_old w_d Sigma Gamma registry A_type T_type E_type a_type
    point_coordinate_type loc_type rs_type ns_type z_type coordinate_type src_assoc old_assoc reverse_source_type w_d_type)
    as arrow_agreement.
  rewrite <- point_arrow_type in arrow_agreement.
  pose proof (reverse_map_equality_typed Sigma Gamma A T point_coordinate loc coord A_type T_type
    point_coordinate_type loc_type coordinate_type) as point_beta_type.
  pose proof (chi_comma_cone_to_map_typed variance side T E a A point_coordinate z restored_arrow d
    beta_point beta_total point_arrow_comparison Sigma Gamma registry T_type E_type a_type A_type point_coordinate_type
    z_type restored_type d_type point_beta_type total_beta_type arrow_agreement) as from_point.
  split; [|exact (chi_comma_first_projection_typed variance side T E a A point_coordinate z restored_arrow d
    beta_point beta_total point_arrow_comparison Sigma Gamma registry T_type E_type a_type A_type point_coordinate_type
    z_type restored_type d_type point_beta_type total_beta_type arrow_agreement)].
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry natural)) as natural_formed.
  destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ natural_formed) as (_ & left_type & point_type & _).
  pose proof (ChiRightKNormalization.pair_map_comparison_typed Sigma Gamma A U left_composite point_lift d _ _
    A_type U_type left_type point_type d_type natural from_point) as reverse_left.
  destruct (family_chi_restriction_cone_typed variance side S X t G Sigma Gamma
    registry X_type S_type t_type family) as (_ & _ & second_projection).
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry second_projection)) as projection_formed.
  destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ projection_formed) as (_ & through_forward_type & r_type & _).
  pose proof (thenm_typed Sigma Gamma A W A b f A_type W_type A_type b_type f_type) as composite_type.
  pose proof (thenm_typed Sigma Gamma A A U family_chi_reverse_then_forward d A_type A_type U_type composite_type d_type) as path_start_type.
  pose proof (thenm_typed Sigma Gamma A W U b (thenm W A U f d) A_type W_type U_type b_type through_forward_type) as path_middle_type.
  pose proof (assoc3_typed Sigma Gamma A W A U b f d A_type W_type A_type U_type b_type f_type d_type) as first_edge.
  pose proof (wh_typed Sigma Gamma A W U b (thenm W A U f d) r _
    registry A_type W_type U_type b_type through_forward_type r_type second_projection) as second_edge.
  exact (chain_three_maps_typed Sigma Gamma A U (thenm A A U family_chi_reverse_then_forward d)
    (thenm A W U b (thenm W A U f d)) left_composite d _ _ _ A_type U_type
    path_start_type path_middle_type left_type d_type first_edge second_edge reverse_left).
Qed.
Theorem family_chi_reverse_second_projection_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma S star) ->
  derivable Sigma (j_tm Gamma t (mapT S X)) ->
  Forall (derivable Sigma) (families_ok Gamma [Fibration X variance side G]) ->
  derivable Sigma (j_tm Gamma family_chi_reverse_second_projection
    (eqm A U (thenm A A U family_chi_reverse_then_forward d) d)).
Proof.
  intros registry X_type S_type t_type family.
  exact (Logic.proj1 (family_chi_reverse_projections_typed Sigma Gamma registry X_type S_type t_type family)).
Qed.
End SecondProjection.
End FamilyChiReverseSecondProjectionProofs.
