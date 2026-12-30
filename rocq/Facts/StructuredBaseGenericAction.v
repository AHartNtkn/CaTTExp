(* The generic core-base action is the ordinary recorded-object action in
   the checked morphism frame. *)
From Stdlib Require Import List Lia.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import AmbientOperationFormation BasedOrdinaryFormation BasedSourceActions
  LastCommaCovariance MorphismSourceWeakening MorphismTelescopeFormation OrdinaryMorphismFormation
  PlacesAmbientSyntax RecordedOperationFormation RecordedSignatureSyntax RecordedSourceActions
  RenamingSyntax RuleWidths SimultaneousWhiskArguments SourceSubstitution StructureSourceSubstitution StructuredValueTransport Substitution SubstitutionJudgment.
Import ListNotations.

Local Lemma weakened_source_instance n k σ S :
  length σ = n -> sub (at_ (map (wk k) σ)) (ren (wk_in n k) S) = wk k (sub (at_ σ) S).
Proof.
  intro width. rewrite ren_tm_as_sub, wk_as_sub at 1.
  transitivity (sub (fun i => wk k (at_ σ i)) S); [|symmetry; apply sub_tm_comp; intro i; symmetry; apply wk_as_sub].
  apply sub_tm_comp. intro i.
  change (at_ (map (wk k) σ) (wk_in n k i) = wk k (at_ σ i)).
  unfold wk_in, up_ren. destruct (i <? n) eqn:local.
  - apply Nat.ltb_lt in local. unfold at_. rewrite length_map.
    rewrite (@nth_indep tm (map (wk k) σ) i (var (i - length σ)) (wk k (var (i - length σ))))
      by (rewrite length_map, width; exact local).
    now rewrite map_nth.
  - apply Nat.ltb_ge in local. unfold at_. rewrite length_map, width.
    rewrite !nth_overflow by (try rewrite length_map; lia).
    change (var (n + (k + (i - n)) - n) = var (k + (i - n))). f_equal. lia.
Qed.

Local Lemma generic_base_weakening n m k S :
  wk m (ren (wk_in n k) S) = ren (wk_in (n + m) k) (wk m S).
Proof.
  unfold wk. transitivity (ren (fun i => m + wk_in n k i) S); [apply ren_ren; reflexivity|].
  symmetry. apply ren_ren. intro i. unfold wk_in, up_ren.
  destruct (Nat.lt_ge_cases i n) as [local|outside].
  - rewrite (Logic.proj2 (Nat.ltb_lt i n) local),
      (Logic.proj2 (Nat.ltb_lt (m+i) (n+m)) ltac:(lia)). reflexivity.
  - rewrite (Logic.proj2 (Nat.ltb_ge i n) outside),
      (Logic.proj2 (Nat.ltb_ge (m+i) (n+m)) ltac:(lia)). lia.
Qed.

Theorem structured_base_action_in_generic_frame Σ Γ d es σ Z P :
  definitions_ok Σ -> any_signature (Sg d es) -> Forall (derivable Σ) (sg_ok Γ (Sg d es)) ->
  over_core Z (entries P) -> derivable Σ (j_args Γ σ (sg_ctx es)) ->
  let Q := Sg d es in let F := morphism_frame Q σ in
  let n := sg_size Q in let m := sg_mor Q in let k := n + m in
  let Q' := wk_sg k Q in
  let w := structure Z P in let S := val_source w in
  let Y := val_source (sub_value (at_ σ) w) in
  let C := structured_base_motive d es σ w in
  checked_suffix_frames Σ (F ++ Γ) d (entries Q') -> derivable Σ (j_ctx (F ++ Γ)) ->
  derivable Σ (j_tm (sg_ctx es ++ Γ) S star) ->
  cov es [] None S -> cov (dummies m ++ es) [] None (wk m S) ->
  derivable Σ (j_tm (F ++ Γ)
    (con (ordinary_motive (eMor Q' (map (wk k) σ)))
      (ren_ty (wk_in k k) C) (id_ob (wk k Y)) (vs 0 k))
    (maps [wk k Y] (wk m S))).
Proof.
  intros checked any premises core source Q F n m k Q' w S Y C frames frame typed covariance guard.
  assert (width : length σ = n).
  { unfold n, Q, sg_size. rewrite <- sg_ctx_length. now apply (arguments_length Σ Γ). }
  set (r := length es). set (S' := ren (wk_in n k) S).
  assert (recorded : operation_source es S (Some r)).
  {
    apply recorded_operation_source; [|exact covariance|].
    - split; [apply Nat.le_refl|]. unfold r. rewrite Nat.sub_diag. exists S. apply wk_zero.
    - unfold recorded_motive_target, source_at_record, source_later, source_earlier, r.
      rewrite Nat.sub_diag. cbn [firstn skipn total].
      replace (unwk 0 S) with S; [exact guard|].
      pose proof (unwk_wk 0 S) as cancel. rewrite wk_zero in cancel. now symmetry.
  }
  assert (inputs : Forall (fun X => derivable Σ (j_tm (sg_ctx es ++ Γ) X star)) [S]) by now constructor.
  assert (records : Forall2 (operation_source es) [S] [Some r]) by now constructor.
  pose proof (checked_frame_generic_plugs Σ Γ d es σ [S] [Some r] checked any premises
    records source inputs frames frame) as plugs.
  cbn [map with_records combine] in plugs.
  change (typed_input_plugs Σ (F ++ Γ) [sub (at_ (vs m n)) S']
    [source_map self_pull d (entries Q') (map (wk k) σ) (vs m n) (vs 0 m)
      (map (wk k) (one_mor d es σ)) (of_ty S' (Some r))]) in plugs.
  assert (target : sub (at_ (vs m n)) S' = wk m S).
  { exact (RecordedOperationFormation.operation_generic_target n m S). }
  rewrite target in plugs.
  assert (full : length (entries Q') = r) by apply MorphismSourceWeakening.weakened_signature_length.
  assert (not_component : source_comp_index (entries Q') S' = None).
  { unfold S', S, w. rewrite structure_source_is_core by exact core. reflexivity. }
  assert (action : source_map self_pull d (entries Q') (map (wk k) σ) (vs m n) (vs 0 m)
      (map (wk k) (one_mor d es σ)) (of_ty S' (Some r)) =
    Some ([wk k Y], con (ordinary_motive (eMor Q' (map (wk k) σ)))
      (ren_ty (wk_in k k) C) (id_ob (wk k Y)) (vs 0 m ++ vs m n))).
  {
    cbn [source_map]. rewrite full, Nat.sub_diag. cbn [firstn skipn total].
    replace (unwk 0 S') with S'.
    2: { pose proof (unwk_wk 0 S') as cancel. rewrite wk_zero in cancel. now symmetry. }
    unfold object_source_map. rewrite not_component. cbv beta iota zeta.
    pose proof (weakened_source_instance n k σ S width) as source_inst.
    change (sub (at_ (map (wk k) σ)) S' = wk k (sub (at_ σ) S)) in source_inst.
    rewrite source_inst.
    assert (source_base : sub (at_ σ) S = Y).
    { symmetry. exact (structure_source_substitution (at_ σ) Z P core). }
    rewrite source_base.
    rewrite (RecordedSourceActions.object_source_body
      (total entry_size (entries Q')) (total mor_size (entries Q')) S').
    assert (m' : total mor_size (entries Q') = m).
    { exact (weakened_signature_mor_size d es k). }
    rewrite m'.
    unfold S'. rewrite generic_base_weakening.
    assert (motive : C = maps [wk k Y] (wk m S)).
    { exact (structured_base_motive_as_maps d es σ Z P core). }
    assert (left : ren (wk_in k k) (wk k Y) = wk k (wk k Y)).
    {
      unfold wk. transitivity (ren (fun i => k + (k + i)) Y).
      - apply ren_ren. intro i. unfold wk_in. rewrite shift_lookup. lia.
      - symmetry. now apply ren_ren.
    }
    assert (lifted : ren_ty (wk_in k k) C = maps [wk k (wk k Y)] (ren (wk_in k k) (wk m S))).
    {
      rewrite motive.
      change (maps [ren (wk_in k k) (wk k Y)] (ren (wk_in k k) (wk m S)) =
        maps [wk k (wk k Y)] (ren (wk_in k k) (wk m S))).
      now rewrite left.
    }
    assert (widthQ' : total entry_size (entries Q') = n).
    { exact (weakened_signature_size d es k). }
    rewrite lifted, widthQ'. reflexivity.
  }
  rewrite action in plugs.
  assert (variables : vs 0 m ++ vs m n = vs 0 k).
  {
    unfold vs, k. rewrite <- map_app.
    change (map var (seq 0 m ++ seq (0+m) n) = map var (seq 0 (n+m))).
    now rewrite <- seq_app, (Nat.add_comm m n).
  }
  rewrite variables in plugs.
  now inversion plugs.
Qed.
