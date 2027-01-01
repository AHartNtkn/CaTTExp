From Stdlib Require Import List Lia.
From CaTTExp.Facts Require Import PreparedOverCellTypes SharedTermSubstitution.
From CaTTExp.Facts Require Import Def19FamilyBoundaryActions.
From CaTTExp.Tests Require Import OverStar Def19TensorShape Def19FillerClassifier Def19RestrictedFullnessClassifier Def19FillerParameters Def19FillerRegistry Def19RecordedTensor Def19FillerContextStages Def19GenericFillerComparison Def19GenericFirstComparisonExact Def19FillerArguments Def19PlanarTargetTyping.
From CaTTExp.Facts Require Import TransportFamilyRestriction.
From CaTTExp.Facts Require Import ConeSubstitution PasteSubstitution StructurePairSubstitution StructurePairInstantiation
  UnaryArrowTransport DisplaySignatureFields SharedPullbackSignature RenamingSound
  GenericTemplateInstantiation ReflexivityTemplate.
From CaTTExp.Facts Require Import SourceSubstitution Substitution SubstitutionJudgment TypedRenaming.
From CaTTExp.Tests Require Import Def19TransportParameters.
Import ListNotations.

Local Definition Γ := Def19FillerArguments.fixture_context.
Local Definition k := Def19FillerArguments.fixture_depth.
Local Definition H := Def19FillerArguments.fixture_H.
Local Definition Q := Def19FillerArguments.fixture_Q.
Local Definition F := Def19FillerArguments.fixture_F.
Local Definition X := Def19FillerArguments.fixture_X.
Local Definition w := recorded_first tt.
Local Definition c := op (S symbol_count) opaque_filler_arguments.
Local Definition σ := at_ opaque_filler_arguments.
Local Definition T := cell_transport Def19FillerClassifier.fullness_e.

Local Lemma pre_unary_term_substitution f W h V Z a b d :
  sub f (term (pre W h (Cel (view (unary_arrow 0 V Z a b)) d))) =
  term (pre (sub f W) (sub f h) (Cel (view (unary_arrow 0 (sub f V) (sub f Z)
    (sub f a) (sub f b))) (sub f d))).
Proof.
  exact (f_equal term (subst_pre_unary f W h V Z 0 [(To,a,b)] d ltac:(simpl; lia) ltac:(lia))).
Qed.

Local Definition concrete_arrow :=
  unary_arrow 0 (Q 0) X (thenm (Q 0) (H 0) X (Q 1) (H 1))
    (thenm (Q 0) (H 0) X (Q 1) (H 2)).
Local Definition concrete_source_cell :=
  term (pre (Q 0) (Q 1) (Cel (view (unary_arrow 0 (H 0) X (H 1) (H 2))) (var 3))).
Local Definition concrete_body :=
  eq_snd (transport 1 F (view concrete_arrow) concrete_source_cell)
    (transport 1 F (view concrete_arrow) (Q 2)) w.

Local Lemma exact_w_instance :
  sub σ (Def19FillerContextStages.generic_first_w tt) = w.
Proof.
  unfold w, σ, recorded_first, Def19FillerContextStages.generic_first_w.
  symmetry. apply shared_sub_tm_eq.
Qed.

Local Opaque thenm transport pre recorded_first.

Local Lemma concrete_filler_body_exact :
  sub_ty σ (filler_body_type (Def19FillerContextStages.generic_first_w tt)) = concrete_body.
Proof.
  unfold filler_body_type, Def19FillerParameters.f, Def19FillerParameters.wa,
    Def19FillerParameters.wb, fam.
  cbn zeta.
  rewrite eq_snd_substitution, !filler_unary_transport_substitution by reflexivity.
  rewrite !subst_thenm, pre_unary_term_substitution, exact_w_instance.
  unfold σ. rewrite Def19FillerArguments.concrete_sub_arguments.
  reflexivity.
Qed.

Local Lemma opaque_filler_result_symbol :
  symbol (compact_filler_registry tt) (S symbol_count) =
  Some (filler_context, filler_body_type (Def19FillerContextStages.generic_first_w tt)).
Proof.
  unfold symbol.
  assert (outside : nth_error kernel_symbol_ids (S symbol_count) = None).
  { apply nth_error_None. unfold kernel_symbol_ids. rewrite length_seq. lia. }
  rewrite outside. replace (S symbol_count - symbol_count) with 1 by lia.
  unfold compact_filler_registry, declared_opaque_filler,
    Def19FillerRegistry.declared_opaque_filler_values, Def19FillerRegistry.compact_generic_value.
  cbn [Streams.hd SharedArgumentSubstitution.tabulate]. cbn zeta.
  rewrite surjective_pairing with (p := compact_filler_comparison_in_context
    (Def19FillerParameters.f 13) (Def19FillerParameters.x 13)
    (var 12) (var 11) (var 10) (var 9) (var 8) (var 7) (var 6)
    (var 5) (var 4) (var 3) (var 2) (var 1) (var 0)).
  unfold Def19FillerContextStages.generic_first_w, Def19FillerParameters.f.
  now rewrite <- compact_first_matches_generic_body.
Qed.

Theorem opaque_fixture_body_from_substitution :
  derivable (compact_filler_registry tt) (j_sub Γ opaque_filler_arguments filler_context) ->
  derivable (compact_filler_registry tt) (j_tm Γ c concrete_body).
Proof.
  intro args. unfold c.
  apply term_derivation_iff. exists [j_sub Γ opaque_filler_arguments filler_context].
  split; [|now constructor].
  cbn [rule_tm]. rewrite opaque_filler_result_symbol. cbn [option_map].
  exact (f_equal (fun U => Some ([j_sub Γ opaque_filler_arguments filler_context], U)) concrete_filler_body_exact).
Qed.

From CaTTExp.Facts Require Import Equality SharedArgumentSubstitution.

Local Definition exact_second_stage_type :=
  eq_snd_over T (Pair (pT T) (pS T) w c).

Local Transparent recorded_first.
Local Lemma second_stage_type_exact :
  prepared_e_stage tt 2 =
    j_ty (Def19PlanarTargetTyping.first_stage_type :: Γ) exact_second_stage_type.
Proof.
  unfold prepared_e_stage, exact_second_stage_type, Def19PlanarTargetTyping.first_stage_type, T.
  cbn zeta.
  rewrite prepared_cell_declaration_types_with_arguments_exact, prepare_instantiated_argument_exact.
  rewrite (prepared_cell_declaration_types_exact _ _ _ [] (Some 2)).
  cbn [map nth part_ty cell_over].
  unfold w, c, recorded_first, Def19FillerContextStages.generic_first_w, Def19FillerContextStages.fixture_arguments.
  now rewrite shared_sub_tm_eq.
Qed.

Local Definition second_target_expected :=
  wk_ty 1 (ty_of (last_gap (view ((pS T)[^ [w]])))).

Local Lemma second_target_subject_exact :
  prepared_e_type_premise tt 2 2 =
  j_tm (Def19PlanarTargetTyping.first_stage_type :: Γ) (wk 1 c) second_target_expected.
Proof.
  unfold prepared_e_type_premise. rewrite second_stage_type_exact.
  unfold exact_second_stage_type, eq_snd_over, eq_snd, second_target_expected.
  cbn [wk_pair pT pS fst_ snd_].
  unfold eqT, eq_. cbn beta iota zeta.
  rewrite DisplaySignatureFields.weaken_instantiated_boundary,
    DisplaySignatureFields.weakened_comparison_type. reflexivity.
Qed.

Definition second_target_body_check (_ : unit) :=
  match prepared_e_type_premise tt 2 2 with
  | j_tm _ _ expected =>
      eqty (wk_ty 1 (shared_sub_ty opaque_filler_arguments
        (filler_body_type (Def19FillerContextStages.generic_first_w tt)))) expected
  | _ => false
  end.

Theorem second_target_from_filler_substitution :
  definitions_ok (compact_filler_registry tt) ->
  derivable (compact_filler_registry tt) (prepared_e_stage tt 1) ->
  derivable (compact_filler_registry tt) (j_sub Γ opaque_filler_arguments filler_context) ->
  second_target_body_check tt = true ->
  derivable (compact_filler_registry tt) (prepared_e_type_premise tt 2 2).
Proof.
  intros registry first args matches.
  rewrite Def19PlanarTargetTyping.first_stage_type_exact in first.
  assert (formed : derivable (compact_filler_registry tt)
    (j_ctx (Def19PlanarTargetTyping.first_stage_type :: Γ))).
  { eapply derive; [apply r_ext|now constructor]. }
  pose proof (opaque_fixture_body_from_substitution args) as body.
  pose proof (weaken_typed_term_aligned (compact_filler_registry tt) Γ
    [Def19PlanarTargetTyping.first_stage_type] c concrete_body registry formed body) as weakened.
  unfold second_target_body_check in matches. rewrite second_target_subject_exact in matches.
  apply eqty_eq in matches. rewrite shared_sub_ty_eq in matches. fold σ in matches. rewrite concrete_filler_body_exact in matches.
  rewrite second_target_subject_exact.
  exact (eq_ind _ (fun U => derivable (compact_filler_registry tt) (j_tm
    (Def19PlanarTargetTyping.first_stage_type :: Γ) (wk 1 c) U)) weakened _ matches).
Qed.

Local Definition arrow_at n :=
  let Hn := gen (wk_sg n fullness_arrows) in
  let Qn := gen (wk_sg n fullness_fillers) in
  let Xn := var (fib_size + n) in
  unary_arrow 0 (Qn 0) Xn (thenm (Qn 0) (Hn 0) Xn (Qn 1) (Hn 1))
    (thenm (Qn 0) (Hn 0) Xn (Qn 1) (Hn 2)).
Local Definition prefix_cell_at n :=
  let Hn := gen (wk_sg n fullness_arrows) in
  let Qn := gen (wk_sg n fullness_fillers) in
  let Xn := var (fib_size + n) in
  term (pre (Qn 0) (Qn 1)
    (Cel (view (unary_arrow 0 (Hn 0) Xn (Hn 1) (Hn 2))) (var 2))).
Local Definition equation_at n :=
  cell Eq 0 (arrow_at n) (prefix_cell_at n) (gen (wk_sg n fullness_fillers) 2).

Local Lemma filler_gen_raise n P i :
  sub (fun j => var (1 + j)) (gen (wk_sg n P) i) =
  gen (wk_sg (S n) P) i.
Proof.
  rewrite <- wk_as_sub.
  change (wk 1 (wk n (gen P i)) = wk (S n) (gen P i)).
  apply wk_add.
Qed.

Local Lemma subst_filler_unary_arrow f W X a b :
  sub_ty f (unary_arrow 0 W X a b) =
  unary_arrow 0 (sub f W) (sub f X) (sub f a) (sub f b).
Proof. reflexivity. Qed.

Local Lemma filler_equation_raise n :
  wk_ty 1 (equation_at n) =
  cell Eq 0 (arrow_at (S n))
    (let Hn := gen (wk_sg (S n) fullness_arrows) in
     let Qn := gen (wk_sg (S n) fullness_fillers) in
     let Xn := var (fib_size + S n) in
     term (pre (Qn 0) (Qn 1)
       (Cel (view (unary_arrow 0 (Hn 0) Xn (Hn 1) (Hn 2))) (var 3))))
    (gen (wk_sg (S n) fullness_fillers) 2).
Proof.
  unfold wk_ty. rewrite ren_ty_as_sub.
  lazymatch goal with
  | |- _ = ?rhs =>
      change (cell Eq 0 (sub_ty (fun j => var (1+j)) (arrow_at n))
        (sub (fun j => var (1+j)) (prefix_cell_at n))
        (sub (fun j => var (1+j)) (gen (wk_sg n fullness_fillers) 2)) = rhs)
  end.
  unfold arrow_at, prefix_cell_at. cbn zeta.
  rewrite subst_filler_unary_arrow, pre_unary_term_substitution,
    !subst_thenm, !filler_gen_raise.
  change (sub (fun j => var (1+j)) (var (fib_size+n))) with (var (1 + (fib_size+n))).
  now rewrite Nat.add_succ_r.
Qed.

Local Lemma fullness_argument_type :
  sub_ty (at_ (tl concrete_e_source_arguments)) (Def19TransportParameters.source_type 7) =
  wk_ty 1 (equation_at Def19FillerClassifier.d_components).
Proof.
  rewrite filler_equation_raise.
  unfold Def19TransportParameters.source_type. cbn zeta.
  lazymatch goal with
  | |- sub_ty ?s (cell Eq 0 ?A ?l ?r) = ?rhs =>
      change (cell Eq 0 (sub_ty s A) (sub s l) (sub s r) = rhs)
  end.
  rewrite subst_filler_unary_arrow, pre_unary_term_substitution, !subst_thenm.
  reflexivity.
Qed.

Theorem source_substitution_from_filler_arguments Sigma :
  derivable Sigma (j_ctx generic_e_source_context) ->
  derivable Sigma (j_args Γ Def19FillerArguments.concrete_sub11 Def19FillerParameters.g11) ->
  derivable Sigma (j_sub Γ concrete_e_source_arguments generic_e_source_context).
Proof.
  intros target checked.
  pose proof (arguments_source _ _ _ _ checked) as source.
  do 4 (apply arguments_ext_iff in checked as [checked _]).
  assert (lookup : nth_error Γ 0 =
    Some (equation_at Def19FillerClassifier.d_components)) by reflexivity.
  pose proof (variable_derivable _ _ _ _ source lookup) as head.
  apply substitution_iff. split; [exact target|].
  change (derivable Sigma (j_args Γ (var 0 :: tl concrete_e_source_arguments)
    (Def19TransportParameters.source_type 7 :: Def19FillerParameters.g7))).
  apply arguments_ext_iff. split; [exact checked|].
  now rewrite fullness_argument_type.
Qed.

Local Lemma exact_e_transport_shape :
  T = transport 2 F (view (cell Eq 0 concrete_arrow concrete_source_cell (Q 2))) (var 0).
Proof.
  unfold T, cell_transport.
  change (let '(A, _, i) := declared Def19FillerClassifier.fullness_e in
    transport (dim (view A)) (target_fam Def19FillerClassifier.fullness_e A) (view A) (var i)) with
    (let A := wk_ty 1 (equation_at Def19FillerClassifier.d_components) in
    transport (dim (view A)) (target_fam Def19FillerClassifier.fullness_e A) (view A) (var 0)).
  rewrite filler_equation_raise. reflexivity.
Qed.

Local Lemma empty_sub_pair p : sub_pair (at_ []) p = p.
Proof.
  assert (empty : forall i, at_ [] i = var i).
  { intro i. unfold at_. rewrite nth_overflow by (cbn; lia). now rewrite Nat.sub_0_r. }
  unfold sub_pair. destruct p as [A B l r]. cbn [pT pS fst_ snd_]. f_equal.
  - now apply sub_ty_identity.
  - apply sub_ty_identity. intros [|i]; [reflexivity|].
    change (up_sub 1 (at_ []) (1+i) = var (S i)). rewrite up_sub_shift, empty. reflexivity.
  - now apply sub_tm_identity.
  - now apply sub_tm_identity.
Qed.

Local Transparent transport.
Local Lemma transport_two_equation_boundary F_ W X_ a b x y e :
  let A := unary_arrow 0 W X_ a b in
  pS (transport 2 F_ (view (cell Eq 0 A x y)) e) =
    eq_snd_over (transport 1 F_ (view A) x) (transport 1 F_ (view A) y).
Proof. reflexivity. Qed.
Local Opaque transport.

Local Lemma concrete_body_expected_exact :
  wk_ty 1 concrete_body = second_target_expected.
Proof.
  unfold second_target_expected.
  assert (body : (pS T)[^ [w]] = concrete_body).
  {
    rewrite exact_e_transport_shape. unfold concrete_arrow at 1.
    rewrite transport_two_equation_boundary.
    fold concrete_arrow.
    change (at_ [w]) with (at_ (w :: [])).
    rewrite StructurePairInstantiation.instantiate_eq_snd_over.
    unfold concrete_body.
    exact (f_equal2 (fun l r => eq_snd l r w) (empty_sub_pair _) (empty_sub_pair _)).
  }
  rewrite body.
  unfold concrete_body at 2. unfold eq_snd.
  rewrite DisplaySignatureFields.comparison_type_normalized. reflexivity.
Qed.

Theorem second_target_body_readback_exact : second_target_body_check tt = true.
Proof.
  unfold second_target_body_check. rewrite second_target_subject_exact.
  apply eqty_eq. rewrite shared_sub_ty_eq. fold σ.
  rewrite concrete_filler_body_exact. exact concrete_body_expected_exact.
Qed.
