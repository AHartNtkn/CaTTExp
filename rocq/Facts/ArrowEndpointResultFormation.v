(* Formation of the displayed endpoint result from its lower coherences. *)
From CaTTExp.Kernel Require Import Rules Scope.
From CaTTExp.Facts Require Import ArrowEndpointFormation ArrowEndpointTyping
  ContractionReflexivityTyping FiniteSubstitution NamedScope Presupposition ReflexivityTemplate
  RenamingInduction RenamingSubstitution RenamingSyntax ScopeTraversal Substitution CompleteSubstitution
  SubstitutionJudgment TypedRenaming WhiskScope.
Import ListNotations.

Local Definition endpoint_display H := nullary_template_A H :: nullary_template_D H.

Local Lemma endpoint_display_width H :
  length (endpoint_display H) = S (nullary_template_depth H).
Proof.
  unfold endpoint_display, nullary_template_D. cbn [length].
  rewrite tel_ctx_length. f_equal. apply ArrowEndpointFormation.nullary_template_levels_length.
Qed.

Local Lemma endpoint_display_formed Σ Γ Xs Z g fs :
  g <= length Xs -> derivable Σ (j_ty Γ (ty_of (Hom (Some (Xs,Z)) g fs))) ->
  derivable Σ (j_ctx (endpoint_display (Hom (Some (Xs,Z)) g fs))).
Proof.
  intros bound formed.
  destruct (nullary_template_typed_context Σ Γ Xs Z g fs bound formed) as (ctx & weaken).
  apply reflexivity_context_extend. specialize (weaken [] ctx).
  unfold wk_ty in weaken. now rewrite ren_ty_id in weaken.
Qed.

Local Lemma endpoint_base_object_lookup H i left X right Z :
  H = Hom (Some (left ++ X :: right,Z)) (length left) [] ->
  2 <= i <= S (S (length (inputs H))) -> nth_error (endpoint_display H) i = Some star.
Proof.
  intros -> bound. unfold endpoint_display. rewrite (Logic.proj1 (nullary_template_base _ _ _)).
  destruct i as [|[|i]]; try lia. cbn [nth_error]. apply nth_error_repeat.
  cbn [inputs base_of] in bound. lia.
Qed.

Lemma nullary_template_result_base_formed Σ Γ left X right Z :
  let H := Hom (Some (left ++ X :: right,Z)) (length left) [] in
  derivable Σ (j_ty Γ (ty_of H)) ->
  derivable Σ (j_ty (nullary_template_A H :: nullary_template_D H) (nullary_template_result H)).
Proof.
  cbn zeta. set (H := Hom _ _ _). intros formed.
  assert (bound : length left <= length (left ++ X :: right)) by (rewrite length_app; lia).
  pose proof (endpoint_display_formed Σ Γ (left ++ X :: right) Z (length left) [] bound formed) as ctx.
  fold H in ctx. unfold H. rewrite nullary_template_result_base. fold H. fold (endpoint_display H).
  eapply derive; [apply r_maps|]. constructor; [exact ctx|]. apply Forall_map. constructor.
  - apply (variable_derivable Σ _ 2 star); [exact ctx|].
    eapply endpoint_base_object_lookup; [reflexivity|lia].
  - apply Forall_map, Forall_forall. intros x inside.
    unfold nullary_template_left, nullary_template_right in inside.
    apply in_app_iff in inside.
    assert (pos : exists i, x = var i /\ i <= length (inputs H)).
    { destruct inside as [inside|inside]; unfold vs in inside;
        apply in_map_iff in inside as (i & <- & inside); apply in_seq in inside;
        exists i; split; try reflexivity.
      all: change (gap_of H) with (length left) in inside.
      all: unfold H in * || idtac.
      all: cbn [inputs base_of] in *; rewrite ?length_app in *; cbn [length] in *; lia. }
    destruct pos as (i & -> & range).
    change (derivable Σ (j_tm (endpoint_display H)
      (var (S (nullary_template_depth H) - 1 - i)) star)).
    apply (variable_derivable Σ _ _ star); [exact ctx|].
    eapply endpoint_base_object_lookup; [reflexivity|].
    unfold nullary_template_depth, nullary_template_offset. change (dim H) with 0. lia.
Qed.

Local Lemma nullary_template_result_directed left X right Z fs :
  let H := Hom (Some (left ++ X :: right,Z)) (length left) fs in
  directed (ty_of H) -> directed (nullary_template_result H).
Proof.
  cbn zeta. induction fs as [|[[k t] u] fs IH] using rev_ind.
  - rewrite nullary_template_result_base. exact (fun _ => I).
  - change (Hom _ _ (fs ++ [(k,t,u)])) with
      (with_face (Hom (Some (left ++ X :: right,Z)) (length left) fs) k t u).
    rewrite nullary_template_result_snoc, reflexivity_type_add_face.
    cbn [directed]. intros [-> dir].
    assert (weak : forall T, directed T -> directed (wk_ty 2 T)).
    { induction T; cbn [directed wk_ty ren_ty tr_ty] in *; tauto. }
    split; [reflexivity|]. now apply weak, IH.
Qed.

Local Lemma nullary_template_result_gap left X right Z fs k :
  let H := Hom (Some (left ++ X :: right,Z)) (length left) fs in
  directed (ty_of H) ->
  side_holds (s_gap k (length left) (nullary_template_result H)).
Proof.
  cbn zeta. intro dir. split.
  - intro k_dir. now apply nullary_template_result_directed.
  - destruct fs as [|[[r a] b] fs] using rev_ind.
    + rewrite nullary_template_result_base. cbn [side_holds].
      unfold nullary_template_left, nullary_template_right.
      rewrite length_map, length_app, !vs_length. cbn [gap_of]. lia.
    + change (Hom _ _ (fs ++ [(r,a,b)])) with
        (with_face (Hom (Some (left ++ X :: right,Z)) (length left) fs) r a b).
      now rewrite nullary_template_result_snoc.
Qed.

Local Definition endpoint_face_ren (b : bool) i :=
  match i with 0 => if b then 1 else 2 | S i => S (S (S i)) end.

Local Lemma endpoint_face_renaming Σ C A P b :
  derivable Σ (j_ctx (A :: C)) -> derivable Σ (j_ctx (P :: wk_ty 1 A :: A :: C)) ->
  typed_renaming Σ (A :: C) (P :: wk_ty 1 A :: A :: C) (endpoint_face_ren b).
Proof.
  intros source target. split; [exact source|]. split; [exact target|].
  assert (weaken : forall i T, ren_ty (endpoint_face_ren b) (wk_ty (S i) T) = wk_ty (2 + S i) T).
  { intros i T. unfold wk_ty. apply ren_ty_ren. reflexivity. }
  intros [|i] B binding.
  - injection binding as <-. rewrite weaken. destruct b.
    + exists (wk_ty 1 A). split; [reflexivity|]. rewrite wk_ty_plus. reflexivity.
    + exists A. split; reflexivity.
  - exists B. split; [exact binding|]. apply weaken.
Qed.

Local Lemma endpoint_face_arguments b n :
  ren_args (endpoint_face_ren b) (ids (S n)) =
  var (if b then 1 else 2) :: vs 3 n.
Proof.
  unfold ren_args, ids. rewrite map_map.
  change (var (if b then 1 else 2) :: map (fun i => var (endpoint_face_ren b i)) (seq 1 n) =
    var (if b then 1 else 2) :: map var (seq 3 n)).
  f_equal. transitivity (map (fun i => var (S (S i))) (seq 1 n)).
  - apply map_ext_in. intros [|i] inside; [apply in_seq in inside; lia|reflexivity].
  - now rewrite <- (map_map S (fun i => var (S i))), seq_shift, <- (map_map S var), seq_shift.
Qed.

Local Lemma endpoint_result_with_face_args left X right Z fs b :
  let H := Hom (Some (left ++ X :: right,Z)) (length left) fs in
  (nullary_template_result H)[^ var b :: vs 3 (nullary_template_depth H)] =
  wk_ty 2 (nullary_template_result H).
Proof.
  cbn zeta. set (H := Hom _ _ _). set (n := nullary_template_depth H).
  assert (scope : scoped_ty n (ty_of (nullary_template_output H))).
  { apply ty_of_scope. unfold H, n. apply ArrowEndpointTyping.nullary_template_output_scope. }
  assert (weaken : nullary_template_result H =
    wk_ty 1 (lower_ty n (ty_of (nullary_template_output H)))).
  { unfold nullary_template_result. change (nullary_template_depth H) with n.
    replace (S n) with (n + 1) by lia. now apply reflexivity_lower_ambient. }
  rewrite !weaken, wk_ty_plus.
  change ((wk_ty (length [var b]) (lower_ty n (ty_of (nullary_template_output H))))
      [^ [var b] ++ vs 3 n] = wk_ty 3 (lower_ty n (ty_of (nullary_template_output H)))).
  rewrite reflexivity_substitute_outer.
  assert (lower_scope : scoped_ty n (lower_ty n (ty_of (nullary_template_output H)))).
  { eapply (rename_ty_scope _ n); [intros i inside; lia|exact scope]. }
  unfold wk_ty. rewrite ren_ty_as_sub. apply (sub_ty_agree _ _ _ _ lower_scope).
  intros i inside. unfold at_, vs. rewrite length_map, length_seq.
  rewrite (@nth_indep _ _ i (var (i - n)) (var 0)) by now rewrite length_map, length_seq.
  rewrite (@nth_indep _ _ i (var 0) (var 3)) by now rewrite length_map, length_seq.
  now rewrite map_nth, seq_nth by exact inside.
Qed.

Lemma nullary_template_result_step_formed Σ Γ left X right Z fs k t u :
  let H := Hom (Some (left ++ X :: right,Z)) (length left) fs in
  let D := nullary_template_A H :: nullary_template_D H in
  let H' := with_face H k t u in
  let D' := nullary_template_A H' :: nullary_template_D H' in
  definitions_ok Σ -> directed (ty_of H) ->
  derivable Σ (j_ty Γ (ty_of H')) ->
  derivable Σ (j_ty D (nullary_template_result H)) -> coherent D (nullary_template_result H) ->
  derivable Σ (j_ty D' (nullary_template_result H')).
Proof.
  cbn zeta. set (H := Hom _ _ _). set (H' := with_face H k t u).
  set (D := endpoint_display H). set (D' := endpoint_display H').
  intros checked directed_base formed result_lower coherent_lower.
  change (derivable Σ (j_ty D (nullary_template_result H))) in result_lower.
  change (coherent D (nullary_template_result H)) in coherent_lower.
  assert (bound : length left <= length (left ++ X :: right)) by (rewrite length_app; lia).
  pose proof (endpoint_display_formed Σ Γ (left ++ X :: right) Z (length left) (fs ++ [(k,t,u)]) bound formed)
    as full_context.
  change (derivable Σ (j_ctx D')) in full_context.
  assert (sub : forall b : bool, derivable Σ (j_sub D'
    (var (if b then 1 else 2) :: vs 3 (nullary_template_depth H)) D)).
  { intros b. rewrite <- endpoint_face_arguments, <- endpoint_display_width.
    apply (typed_renaming_iff_substitution Σ D D' _ checked).
    unfold D', endpoint_display. change H' with (with_face H k t u).
    unfold H at 2. rewrite nullary_D_snoc. fold H.
    change (typed_renaming Σ D (nullary_template_A H' :: wk_ty 1 (nullary_template_A H) ::
      nullary_template_A H :: nullary_template_D H) (endpoint_face_ren b)).
    apply endpoint_face_renaming.
    - exact (type_context Σ D _ result_lower).
    - unfold D', endpoint_display, H', H in full_context.
      now rewrite nullary_D_snoc in full_context. }
  assert (face_term : forall b : bool, derivable Σ (j_tm D'
    (coh D (nullary_template_result H)
      (var (if b then 1 else 2) :: vs 3 (nullary_template_depth H)))
    (wk_ty 2 (nullary_template_result H)))).
  { intro b. pose proof (endpoint_result_with_face_args left X right Z fs (if b then 1 else 2)) as inst.
    cbn zeta in inst. fold H in inst. rewrite <- inst.
    now apply reflexivity_apply_coherence. }
  change (derivable Σ (j_ty D' (nullary_template_result H'))).
  pose proof (nullary_template_result_snoc left X right Z fs k t u) as result_shape.
  cbn zeta in result_shape. fold H in result_shape. fold H' in result_shape.
  rewrite result_shape.
  pose proof (nullary_symbolic_endpoint_lower left X right Z fs false) as src.
  pose proof (nullary_symbolic_endpoint_lower left X right Z fs true) as tgt.
  cbn zeta in src, tgt. fold H in src, tgt.
  change (lower (S (nullary_template_depth H + 2))
    (nullary_symbolic_endpoint H (var (nullary_template_depth H))) =
      coh D (nullary_template_result H) (var 2 :: vs 3 (nullary_template_depth H))) in src.
  change (lower (S (nullary_template_depth H + 2))
    (nullary_symbolic_endpoint H (var (S (nullary_template_depth H)))) =
      coh D (nullary_template_result H) (var 1 :: vs 3 (nullary_template_depth H))) in tgt.
  rewrite src, tgt.
  apply reflexivity_cell_formation.
  - pose proof (endpoint_result_with_face_args left X right Z fs 2) as inst.
    cbn zeta in inst. fold H in inst. rewrite <- inst.
    apply (substitute_complete_type Σ checked D D' _ _ (sub false) result_lower).
  - exact (face_term false).
  - exact (face_term true).
  - apply rename_gap. now apply (nullary_template_result_gap left X right Z fs k).
Qed.
