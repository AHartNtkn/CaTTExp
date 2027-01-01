From Stdlib Require Import List Lia.
From CaTTExp.Facts Require Import Def19FamilyBoundaryActions.
From CaTTExp.Tests Require Import OverStar Def19TransportParameters Def19FillerParameters Def19DependentTargetTyping Def19PlanarTargetTyping Def19FillerArguments Def19FillerContextStages Def19FillerRegistry.
From CaTTExp.Facts Require Import KernelDecidable SignatureOverCellPartsSubstitution
  CompleteSubstitution SharedArgumentSubstitution ConeSubstitution Substitution
  SourceSubstitution StructurePairSubstitution Presupposition RenamingSound
  TypedRenaming RenamingInduction SubstitutionJudgment PasteSubstitution Equality UnaryArrowTransport DisplaySignatureFields
  SubstitutionInduction SignatureContextSubstitution TermFormation.
Import ListNotations.

Local Definition Σ := compact_filler_registry tt.
Local Definition Γ := Def19FillerArguments.fixture_context.
Local Definition G := generic_e_source_context.
Local Definition T := generic_e_source_pair tt.
Local Definition T_at n := wk_pair n T.
Local Definition A := pT T.
Local Definition B :=
  let t := T_at 1 in
  eqT (pT t) (fst_ t) (var 0).
Local Definition moved_context := B :: A :: G.
Local Definition moved_subject :=
  let t := wk_pair 1 (T_at 1) in
  moved (pT t) (pS t) (fst_ t) (snd_ t) (var 1) (var 0).

Local Definition σ := at_ concrete_e_source_arguments.

Local Opaque transport pre thenm.

Local Lemma subst_directed_equation f W X a b x y :
  sub_ty f (cell Eq 0 (unary_arrow 0 W X a b) x y) =
  cell Eq 0 (unary_arrow 0 (sub f W) (sub f X) (sub f a) (sub f b))
    (sub f x) (sub f y).
Proof. reflexivity. Qed.

Local Lemma source_boundary_instance :
  sub_pair σ T = Def19DependentTargetTyping.T.
Proof.
  unfold T, generic_e_source_pair, fam.
  rewrite transport_substitution_raw by reflexivity.
  rewrite Def19DependentTargetTyping.exact_e_transport_shape.
  rewrite <- view_substitution.
  unfold Def19TransportParameters.source_type.
  cbn zeta.
  rewrite subst_directed_equation, Def19DependentTargetTyping.pre_unary_term_substitution, !subst_thenm.
  reflexivity.
Qed.

Local Lemma source_boundary_first_type_exact :
  sub_ty σ A = pT Def19DependentTargetTyping.T.
Proof. exact (f_equal pT source_boundary_instance). Qed.

Local Definition prepend_image x (f : nat -> tm) n :=
  match n with 0 => x | S i => f i end.

Local Lemma prepend_image_pair f x p :
  sub_pair (prepend_image x f) (wk_pair 1 p) = sub_pair f p.
Proof.
  unfold sub_pair, wk_pair. cbn [pT pS fst_ snd_]. f_equal.
  - unfold wk_ty. rewrite ren_ty_as_sub. apply sub_ty_comp. reflexivity.
  - rewrite ren_ty_as_sub. apply sub_ty_comp.
    intros [|i]; [reflexivity|].
    unfold wk_in, up_ren. cbn [Nat.ltb Nat.leb Nat.add Nat.sub]. rewrite Nat.sub_0_r.
    change (up_sub 1 (prepend_image x f) (1 + S i) = up_sub 1 f (1+i)).
    now rewrite !up_sub_shift.
  - rewrite wk_as_sub. apply sub_tm_comp. reflexivity.
  - rewrite wk_as_sub. apply sub_tm_comp. reflexivity.
Qed.

Local Lemma extend_substitution_by_term Δ Ω f U x :
  typed_substitution_action Σ Ω Δ f ->
  derivable Σ (j_ty Ω U) -> derivable Σ (j_tm Δ x (sub_ty f U)) ->
  typed_substitution_action Σ (U :: Ω) Δ (prepend_image x f).
Proof.
  intros (_ & Δformed & images) Uformed x_typed. split.
  - eapply derive; [apply r_ext|now constructor].
  - split; [exact Δformed|]. intros [|i] V lookup.
    + injection lookup as <-.
      rewrite SubstitutionInduction.sub_ty_shift.
      exact x_typed.
    + change (nth_error Ω i = Some V) in lookup.
      specialize (images i V lookup).
      rewrite SubstitutionInduction.sub_ty_shift in images |- *.
      exact images.
Qed.

Local Definition σw := prepend_image Def19DependentTargetTyping.w σ.
Local Definition σw1 := up_sub 1 σw.

Local Lemma source_with_value_instance :
  sub_pair σw (T_at 1) = Def19DependentTargetTyping.T.
Proof. unfold σw, T_at. rewrite prepend_image_pair. exact source_boundary_instance. Qed.

Local Lemma source_with_value_weak_instance :
  sub_pair σw1 (wk_pair 1 (T_at 1)) = wk_pair 1 Def19DependentTargetTyping.T.
Proof. unfold σw1. rewrite wk_pair_substitution. now rewrite source_with_value_instance. Qed.

Local Lemma moved_assumption_type_exact :
  sub_ty σw B = Def19PlanarTargetTyping.first_stage_type.
Proof.
  unfold B, Def19PlanarTargetTyping.first_stage_type. cbn zeta.
  rewrite subst_eqT.
  pose proof (f_equal pT source_with_value_instance) as type_.
  pose proof (f_equal fst_ source_with_value_instance) as term_.
  cbn [sub_pair pT fst_] in type_, term_.
  exact (f_equal2 (fun U l => eqT U l Def19DependentTargetTyping.w) type_ term_).
Qed.

Local Definition moved_type :=
  let t := wk_pair 1 (T_at 1) in
  ty_of (last_gap (view ((pS t)[^ [var 1]]))).

Definition generic_second_source_acceptance (_ : unit) :=
  check_kernel [] (j_tm moved_context moved_subject moved_type).

Local Lemma moved_subject_instance :
  sub σw1 moved_subject =
  let t := wk_pair 1 Def19DependentTargetTyping.T in
  moved (pT t) (pS t) (fst_ t) (snd_ t)
    (wk 1 Def19DependentTargetTyping.w) (var 0).
Proof.
  unfold moved_subject. cbn zeta. rewrite moved_substitution.
  set (f := σw1). set (p := wk_pair 1 (T_at 1)).
  lazymatch goal with |- _ = ?rhs =>
    change (moved (pT (sub_pair f p)) (pS (sub_pair f p))
      (fst_ (sub_pair f p)) (snd_ (sub_pair f p))
      (wk 1 Def19DependentTargetTyping.w) (var 0) = rhs)
  end.
  unfold f, p.
  exact (f_equal (fun t => moved (pT t) (pS t) (fst_ t) (snd_ t)
    (wk 1 Def19DependentTargetTyping.w) (var 0)) source_with_value_weak_instance).
Qed.

Local Lemma moved_type_instance :
  sub_ty σw1 moved_type = Def19DependentTargetTyping.second_target_expected.
Proof.
  unfold moved_type, Def19DependentTargetTyping.second_target_expected. cbn zeta.
  rewrite <- ty_of_substitution, <- last_gap_substitution, <- view_substitution.
  rewrite subst_instantiated_type.
  set (f := σw1). set (p := wk_pair 1 (T_at 1)).
  lazymatch goal with |- _ = ?rhs =>
    change (ty_of (last_gap (view ((pS (sub_pair f p))[^ [wk 1 Def19DependentTargetTyping.w]]))) = rhs)
  end.
  unfold f, p.
  rewrite source_with_value_weak_instance.
  cbn [wk_pair pS].
  now rewrite DisplaySignatureFields.weaken_instantiated_boundary,
    DisplaySignatureFields.weakened_comparison_type.
Qed.

Local Transparent transport.
Local Lemma first_target_type_identified :
  Def19PlanarTargetTyping.first_stage_base = pT Def19DependentTargetTyping.T.
Proof.
  unfold Def19PlanarTargetTyping.first_stage_base.
  fold Def19DependentTargetTyping.T. rewrite Def19DependentTargetTyping.exact_e_transport_shape.
  let left := constr:(transport 1 Def19DependentTargetTyping.F (view Def19DependentTargetTyping.concrete_arrow)
      Def19DependentTargetTyping.concrete_source_cell) in
  let right := constr:(transport 1 Def19DependentTargetTyping.F (view Def19DependentTargetTyping.concrete_arrow)
      (Def19DependentTargetTyping.Q 2)) in
  change (ty_of (last_gap (view (eq_fst left right))) = eq_fst left right).
  unfold eq_fst. apply DisplaySignatureFields.comparison_type_normalized.
Qed.
Local Opaque transport.

Local Lemma second_source_subject_exact :
  prepared_e_type_premise tt 2 1 =
  j_tm (Def19PlanarTargetTyping.first_stage_type :: Γ)
    (let t := wk_pair 1 Def19DependentTargetTyping.T in
     moved (pT t) (pS t) (fst_ t) (snd_ t) (wk 1 Def19DependentTargetTyping.w) (var 0))
    Def19DependentTargetTyping.second_target_expected.
Proof.
  unfold prepared_e_type_premise. rewrite Def19DependentTargetTyping.second_stage_type_exact.
  unfold Def19DependentTargetTyping.exact_second_stage_type, eq_snd_over, eq_snd,
    Def19DependentTargetTyping.second_target_expected.
  cbn [wk_pair pT pS fst_ snd_]. unfold eqT, eq_. cbn beta iota zeta.
  rewrite DisplaySignatureFields.weaken_instantiated_boundary,
    DisplaySignatureFields.weakened_comparison_type. reflexivity.
Qed.

Local Opaque check_kernel.

Theorem fixture_second_source_from_template :
  definitions_ok Σ ->
  derivable Σ (j_sub Γ concrete_e_source_arguments G) ->
  derivable Σ (prepared_e_type_premise tt 1 2) ->
  derivable Σ (prepared_e_stage tt 1) ->
  generic_second_source_acceptance tt = fine ->
  derivable Σ (prepared_e_type_premise tt 2 1).
Proof.
  intros registry args target first moved_accepted.
  pose proof (Def19PlanarTargetTyping.fixture_check_fine_sound [] _ no_definitions moved_accepted)
    as moved_checked.
  pose proof (derivable_registry_extension [] Σ _ moved_checked) as generic.
  pose proof (term_context Σ _ _ _ generic) as formed.
  pose proof (SubstitutionJudgment.context_type Σ _ _ formed) as B_typed.
  pose proof (SubstitutionJudgment.context_type Σ G A (type_context Σ _ _ B_typed)) as A_typed.
  pose proof (complete_substitution_action Σ _ _ _ args) as action.
  rewrite Def19PlanarTargetTyping.first_target_subject_exact, first_target_type_identified in target.
  pose proof (extend_substitution_by_term Γ G σ A Def19DependentTargetTyping.w action A_typed
    (eq_ind_r (fun U => derivable Σ (j_tm Γ Def19DependentTargetTyping.w U))
      target source_boundary_first_type_exact)) as with_value.
  change (typed_substitution_action Σ (A :: G) Γ σw) in with_value.
  rewrite Def19PlanarTargetTyping.first_stage_type_exact in first.
  assert (B_img : derivable Σ (j_ty Γ (sub_ty σw B))).
  { exact (eq_ind_r (fun U => derivable Σ (j_ty Γ U)) first moved_assumption_type_exact). }
  pose proof (typed_substitution_action_extend Σ (A :: G) Γ σw B registry with_value B_typed B_img) as lifted.
  rewrite moved_assumption_type_exact in lifted.
  pose proof (derivable_substitution_aligned Σ registry _ generic moved_context
    (Def19PlanarTargetTyping.first_stage_type :: Γ) [] σw1 eq_refl lifted) as instantiated.
  cbn [app length sub_ctx] in instantiated.
  rewrite (SourceSubstitution.sub_agree moved_subject _ _ (SignatureContextSubstitution.up_sub_zero σw1)),
    (StructureSourceSubstitution.sub_ty_agree_globally _ _ moved_type (SignatureContextSubstitution.up_sub_zero σw1)) in instantiated.
  rewrite second_source_subject_exact.
  now rewrite moved_subject_instance, moved_type_instance in instantiated.
Qed.
