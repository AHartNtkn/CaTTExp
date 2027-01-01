From Stdlib Require Import List Bool Lia.
From CaTTExp.Facts Require Import SharedTermSubstitution ProjectedTransportSources.
From CaTTExp.Tests Require Import OverStar Def19TensorShape Def19FillerClassifier Def19RestrictedFullnessClassifier Def19FillerRegistry Def19RecordedTensor Def19FillerContextStages Def19FillerTargetTyping Def19FillerParameters Def19FillerArguments Def19FullnessValueWeakening Def19TensorClosure Def19StageVerdicts Def19PlanarTargetTyping.
From CaTTExp.Facts Require Import TransportFamilyRestriction.
From CaTTExp.Checker Require Import Check FreeVariableTests.
From CaTTExp.Kernel Require Import Scope.
From CaTTExp.Facts Require Import PlaceChecks FreeVariableTestsCorrect SourceSubstitution
  Substitution FiniteSubstitution TypingScope KernelDecidable.
Import ListNotations.

Local Definition Σ := compact_filler_registry tt.

Local Lemma args_in_weakening k s t :
  Forall (over_ctx k) s -> scoped_tm (length s) t -> over_ctx k (sub (at_ s) t).
Proof.
  intros scopes scope.
  exists (sub (at_ (map (unwk k) s)) t).
  rewrite wk_as_sub.
  transitivity (sub (compose_sub (at_ (map (unwk k) s)) (fun i => var (k+i))) t).
  - apply sub_tm_comp. reflexivity.
  - apply (sub_tm_agree _ (length s)); [exact scope|].
    intros i inside.
    change (sub (fun j => var (k+j)) (at_ (map (unwk k) s) i) = at_ s i).
    assert (point : at_ (map (unwk k) s) i = unwk k (at_ s i)).
    { unfold at_. rewrite (@nth_indep tm (map (unwk k) s) i (var (i - length (map (unwk k) s)))
        (unwk k (var (i - length s)))) by now rewrite length_map.
      apply map_nth. }
    rewrite point, <- wk_as_sub.
    assert (member : In (at_ s i) s) by (unfold at_; now apply nth_In).
    apply Forall_forall with (x := at_ s i) in scopes; [|exact member].
    destruct scopes as [original <-]. now rewrite unwk_wk.
Qed.

Local Lemma fixture_var_earlier i :
  0 < i -> over_ctx 1 (var i).
Proof. intros positive. exists (var (i-1)). change (var (1+(i-1)) = var i). f_equal. lia. Qed.

Local Lemma fixture_gen_earlier P i :
  over_ctx 1 (gen (wk_sg Def19FillerArguments.fixture_depth P) i).
Proof.
  exists (gen (wk_sg Def19FillerClassifier.d_components P) i).
  change (wk 1 (wk Def19FillerClassifier.d_components (gen P i)) =
    wk (S Def19FillerClassifier.d_components) (gen P i)).
  apply wk_add.
Qed.

Local Lemma fixture_d_earlier :
  over_ctx 1 (fst (d_value_at Def19FillerArguments.fixture_depth)) /\
  over_ctx 1 (snd (d_value_at Def19FillerArguments.fixture_depth)).
Proof.
  rewrite filler_d_value_weakening.
  destruct (d_value_at 0) as [a b]. cbn [fst snd].
  unfold Def19FillerArguments.fixture_depth. split.
  - exists (wk Def19FillerClassifier.d_components a). apply wk_add.
  - exists (wk Def19FillerClassifier.d_components b). apply wk_add.
Qed.

Local Lemma opaque_args_earlier : Forall (over_ctx 1) opaque_filler_arguments.
Proof.
  rewrite Def19FillerArguments.concrete_sub_arguments.
  unfold Def19FillerArguments.concrete_sub12, Def19FillerArguments.concrete_sub11,
    Def19FillerArguments.fixture_Q, Def19FillerArguments.fixture_H. cbn zeta.
  do 13 (constructor; [first [apply fixture_gen_earlier | apply fixture_var_earlier; lia
    | exact (Logic.proj1 fixture_d_earlier) | exact (Logic.proj2 fixture_d_earlier)]|]).
  apply Forall_forall. intros x member. unfold vs in member.
  apply in_map_iff in member as (i & <- & inside).
  apply in_seq in inside. apply fixture_var_earlier.
  unfold Def19FillerArguments.fixture_depth in inside. lia.
Qed.

Local Lemma opaque_symbol_earlier h s :
  Forall (over_ctx 1) s -> over_ctx 1 (op h s).
Proof.
  intro earlier. exists (op h (map (unwk 1) s)).
  change (op h (map (wk 1) (map (unwk 1) s)) = op h s).
  f_equal. rewrite map_map. induction earlier as [|t s spaced tail IH]; [reflexivity|].
  cbn [map]. rewrite IH. destruct spaced as [raw <-]. now rewrite unwk_wk.
Qed.

Local Opaque check_kernel infer_kernel_result.

Local Lemma fixture_pair_earlier :
  definitions_ok Σ ->
  generic_target_matches_fixture tt = true ->
  over_ctx 1 Def19TensorClosure.w /\ over_ctx 1 Def19TensorClosure.c.
Proof.
  intros registry matches.
  destruct (Def19StageVerdicts.target_readback_infers matches) as [A inferred].
  pose proof (Def19PlanarTargetTyping.fixture_infer_fine_sound Σ filler_context
    (Def19FillerContextStages.generic_first_w tt) A registry inferred) as checked.
  pose proof (Logic.proj1 (Logic.proj2 (checked_term_scope Σ registry _ _ _ checked))) as scope.
  split.
  - unfold Def19TensorClosure.w, recorded_first.
    rewrite shared_sub_tm_eq.
    apply args_in_weakening; [exact opaque_args_earlier|exact scope].
  - unfold Def19TensorClosure.c. now apply opaque_symbol_earlier, opaque_args_earlier.
Qed.

Local Fixpoint outer_placement_prefix n es :=
  match n, es with
  | S h, e :: rest => Def19TensorClosure.placement_entry 33 rest e && outer_placement_prefix h rest
  | _, _ => true
  end.

Definition full_outer_placement_prepared (_ : unit) :=
  let es := entries Def19TensorClosure.P in
  outer_placement_prefix 4 es &&
  projected_cell_fits_fast Def19FillerClassifier.fullness_e (Some []) (Some 2) &&
  Def19TensorClosure.placement_entries 32 Def19FillerClassifier.fullness_e &&
  forallb full_entry_b es && closed_b es.

Local Lemma outer_placement_prefix_split n es :
  Def19TensorClosure.placement_entries 32 es =
    outer_placement_prefix n es && Def19TensorClosure.placement_entries 32 (skipn n es).
Proof.
  revert es. induction n as [|n IH]; intros [|e es]; try reflexivity.
  cbn [outer_placement_prefix Def19TensorClosure.placement_entries skipn].
  now rewrite IH, andb_assoc.
Qed.

Local Opaque projected_cell_fits_fast.

Local Lemma prepared_e_placement_scope w c :
  over_ctx 1 w -> over_ctx 1 c ->
  Def19TensorClosure.placement_entry 33 Def19FillerClassifier.fullness_e (over_cell w c [] (Some 2)) =
  projected_cell_fits_fast Def19FillerClassifier.fullness_e (Some []) (Some 2).
Proof.
  intros left right.
  assert (left_b : fast_over_last 1 w = true)
    by (rewrite fast_over_last_eq; now apply over_last_iff).
  assert (right_b : fast_over_last 1 c = true)
    by (rewrite fast_over_last_eq; now apply over_last_iff).
  change (fast_over_last 1 w && (fast_over_last 1 c && true) && true &&
    projected_cell_fits_fast Def19FillerClassifier.fullness_e (Some []) (Some 2) =
    projected_cell_fits_fast Def19FillerClassifier.fullness_e (Some []) (Some 2)).
  exact (f_equal2 (fun p q => p && (q && true) && true &&
    projected_cell_fits_fast Def19FillerClassifier.fullness_e (Some []) (Some 2)) left_b right_b).
Qed.

Local Lemma exact_e_prefix_shape : skipn 4 (entries Def19TensorClosure.P) = Def19TensorClosure.e_prefix.
Proof. reflexivity. Qed.
Local Opaque Def19TensorClosure.P.

Local Lemma placement_entries_cons e es :
  Def19TensorClosure.placement_entries 32 (e :: es) =
  (Def19TensorClosure.placement_entry 33 es e && Def19TensorClosure.placement_entries 32 es).
Proof. reflexivity. Qed.
Local Opaque Def19TensorClosure.placement_entries Def19TensorClosure.placement_entry.

Theorem full_outer_placement_prepared_sound :
  definitions_ok Σ ->
  generic_target_matches_fixture tt = true ->
  full_outer_placement_prepared tt = true ->
  first_or_last Def19TensorClosure.P.
Proof.
  intros registry target placement.
  destruct (fixture_pair_earlier registry target) as [left right].
  apply full_outer_placement_sound.
  unfold full_outer_placement. rewrite (outer_placement_prefix_split 4).
  rewrite exact_e_prefix_shape.
  assert (head : Def19TensorClosure.placement_entries 32 Def19TensorClosure.e_prefix =
    (projected_cell_fits_fast Def19FillerClassifier.fullness_e (Some []) (Some 2) &&
       Def19TensorClosure.placement_entries 32 Def19FillerClassifier.fullness_e)).
  {
    refine (eq_trans (placement_entries_cons
      (over_cell Def19TensorClosure.w Def19TensorClosure.c [] (Some 2)) Def19FillerClassifier.fullness_e) _).
    exact (f_equal (fun accepted => accepted &&
      Def19TensorClosure.placement_entries 32 Def19FillerClassifier.fullness_e)
      (prepared_e_placement_scope _ _ left right)).
  }
  rewrite head, andb_assoc.
  exact placement.
Qed.
