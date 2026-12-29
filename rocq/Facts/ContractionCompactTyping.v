(* Formation of the compact context of a finished contraction. *)
From CaTTExp.Kernel Require Import CompactContext PastingDeclarations Rules Scope.
From CaTTExp.Facts Require Import ContractionChecks ContractionCompactContext ContractionComparison ContractionJoining ContractionPastingOrder ContractionNameSupport ContractionNames ContractionRank
  ContractionSurvivorSupport ContractionTypedAgreement ContractionTypedSupport FiniteSubstitution LocalTypingActions NamedScope ScopeTraversal
  Substitution SubstitutionInduction SubstitutionJudgment TypedRenaming TypingScope.

Local Definition realizes_label (D : look) A :=
  forall n Σ Γ f,
  scoped_ty n A ->
  derivable Σ (j_ctx Γ) ->
  (forall x, In x (ty_names n A) -> derivable Σ (j_tm Γ (f x) (sub_ty f (D x)))) ->
  derivable Σ (j_ty Γ (sub_ty f A)).

Local Lemma realizes_star D : realizes_label D star.
Proof.
  intros n Σ Γ f _ formed _.
  eapply derive; [apply r_star|now constructor].
Qed.

Local Lemma realizes_maps D Xs Z :
  (forall x, In x (Z :: Xs) -> D x = star) ->
  realizes_label D (maps (map var Xs) (var Z)).
Proof.
  intros objects n Σ Γ f [input_scope output_scope] formed assigned.
  assert (bounded : forall x, In x (Z :: Xs) -> x < n).
  { intros x [<-|input]; [exact output_scope|].
    apply scoped_all_iff_Forall in input_scope. rewrite Forall_map in input_scope.
    exact (Logic.proj1 (Forall_forall _ _) input_scope x input). }
  assert (typed : forall x, In x (Z :: Xs) -> derivable Σ (j_tm Γ (f x) star)).
  { intros x input.
    assert (used : In x (ty_names n (maps (map var Xs) (var Z)))).
    { apply (Logic.proj2 (maps_support n (map var Xs) (var Z) x)).
      apply in_flat_map. exists (var x). split.
      - change (In (var x) (map var (Z :: Xs))). now apply in_map.
      - apply endpoint_variable_name. now apply bounded. }
    pose proof (assigned x used) as image.
    now rewrite (objects x input) in image. }
  change (derivable Σ (j_ty Γ (maps (map (sub f) (map var Xs)) (f Z)))).
  eapply derive; [apply r_maps|constructor; [exact formed|]].
  rewrite Forall_map, map_map.
  change (Forall (fun t => derivable Σ (j_tm Γ t star)) (map f (Z :: Xs))).
  now rewrite Forall_map; apply Forall_forall.
Qed.

Local Lemma realizes_directed_cell D g A x y :
  D x = A -> D y = A ->
  realizes_label D A ->
  side_holds (s_gap To g A) ->
  realizes_label D (cell To g A (var x) (var y)).
Proof.
  intros left right base gap n Σ Γ f [scoped [x_bound y_bound]] formed assigned.
  change (derivable Σ (j_ty Γ (sub_ty f (cell To g A (var x) (var y))))).
  eapply substitute_cell_row; [| | |exact gap].
  - apply (base n Σ Γ f scoped formed). intros v inside.
    apply assigned. apply (Logic.proj2 (cell_support n To g A (var x) (var y) v)).
    apply in_or_app. now left.
  - change (derivable Σ (j_tm Γ (f x) (sub_ty f A))). rewrite <- left.
    apply assigned. apply (Logic.proj2 (cell_support n To g A (var x) (var y) x)).
    apply in_or_app. right. apply in_or_app. left. now apply endpoint_variable_name.
  - change (derivable Σ (j_tm Γ (f y) (sub_ty f A))). rewrite <- right.
    apply assigned. apply (Logic.proj2 (cell_support n To g A (var x) (var y) y)).
    apply in_or_app. right. apply in_or_app. right. now apply endpoint_variable_name.
Qed.

Local Lemma extend_legal_gap g A x y :
  side_holds (s_gap To g A) ->
  side_holds (s_gap To g (cell To g A (var x) (var y))).
Proof.
  intros [directed_A _]. split; [|reflexivity].
  intros _. split; [reflexivity|exact (directed_A eq_refl)].
Qed.

Scheme compact_globular_ind := Induction for globular Sort Prop
with compact_globulars_ind := Induction for globulars Sort Prop.
Combined Scheme compact_globe_ind from compact_globular_ind, compact_globulars_ind.

Local Lemma globular_realizes_labels D g :
  (forall A P, globular D g A P ->
    realizes_label D A -> side_holds (s_gap To g A) ->
    forall x, In x (globe_vars P) -> realizes_label D (D x)) /\
  (forall A x Ps, globulars D g A x Ps ->
    D x = A -> realizes_label D A -> side_holds (s_gap To g A) ->
    forall y, In y (globe_vars (Glob x Ps)) -> realizes_label D (D y)).
Proof.
  apply compact_globe_ind.
  - intros A x Ps at_x _ IH base gap y inside. exact (IH at_x base gap y inside).
  - intros A x at_x base gap y inside. destruct inside as [<-|[]]. now rewrite at_x.
  - intros A x P y Ps at_P IH_P at_y _ IH_Ps at_x base gap z inside.
    change (In z (x :: (globe_vars P ++ globe_vars (Glob y Ps)))) in inside.
    destruct inside as [<-|inside].
    { now rewrite at_x. }
    apply in_app_or in inside as [in_P|in_Ps].
    + apply IH_P; [|exact (extend_legal_gap g A x y gap)|exact in_P].
      exact (realizes_directed_cell D g A x y at_x at_y base gap).
    + exact (IH_Ps at_y base gap z in_Ps).
Qed.

Local Lemma planar_root_object D T : planar D T -> D (root T) = star.
Proof. now destruct 1. Qed.

Local Lemma planar_realizes_labels D T :
  planar D T -> forall x, In x (tree_vars T) -> realizes_label D (D x).
Proof.
  revert T. fix go 2. intros T pasting.
  destruct pasting as [X object|P g Y Ts output gap globe children].
  - intros x [<-|[]]. rewrite object. apply realizes_star.
  - assert (labels : Forall (fun T => forall x, In x (tree_vars T) -> realizes_label D (D x)) Ts).
    { clear output gap globe. induction children as [|T Ts tree tails IH]; constructor; [now apply go|exact IH]. }
    assert (objects : forall x, In x (Y :: map root Ts) -> D x = star).
    { intros x [<-|inside]; [exact output|].
      apply in_map_iff in inside as (T & <- & subtree).
      apply planar_root_object. exact (Logic.proj1 (Forall_forall _ _) children _ subtree). }
    intros x [<-|inside].
    + rewrite output. apply realizes_star.
    + apply in_app_or in inside as [in_globe|in_trees].
      * eapply (Logic.proj1 (globular_realizes_labels D g)); [exact globe| | |exact in_globe].
        -- replace (map (fun T => var (root T)) Ts) with (map var (map root Ts)) by now rewrite map_map.
           exact (realizes_maps D (map root Ts) Y objects).
        -- split.
           ++ intros _. exact I.
           ++ change (g <= length (map (fun T => var (root T)) Ts)). now rewrite length_map.
      * apply in_flat_map in in_trees as (T & child & label).
        exact (Logic.proj1 (Forall_forall _ _) labels _ child _ label).
Qed.

Local Lemma compact_variable_typable Σ D st names x :
  scoped_ctx 0 D -> scoped_state D st ->
  NoDup names -> compact_dependency_order (current_dependencies D st) names ->
  derivable Σ (j_ctx (compact_context D st names)) ->
  In x names ->
  derivable Σ (j_tm (compact_context D st names) (compact_name names x)
    (sub_ty (compact_name names) (now D st x))).
Proof.
  intros formed scoped distinct order target present.
  destruct (ContractionSurvivorSupport.surviving_name_index_exists names x present) as [i found].
  unfold compact_name at 1. rewrite found.
  rewrite <- (compact_type_lookup D st names x i formed scoped distinct order found).
  assert (bound : i < length names).
  { apply nth_error_Some.
    now rewrite (ContractionSurvivorSupport.surviving_name_index_lookup names x i found). }
  assert (declared : i < length (compact_context D st names)).
  { now rewrite ContractionCompactContext.compact_context_length. }
  apply nth_error_Some in declared.
  unfold tyat. destruct (nth_error (compact_context D st names) i) as [A|] eqn:looked;
    [now apply variable_derivable|contradiction].
Qed.

Theorem compact_pasting_context_formed Σ D st names :
  scoped_ctx 0 D -> scoped_state D st ->
  pasting (now D st) (rest st) ->
  List.incl names (rest st) ->
  NoDup names -> compact_dependency_order (current_dependencies D st) names ->
  derivable Σ (j_ctx (compact_context D st names)).
Proof.
  intros ctx scoped (T & pasting & uses).
  induction names as [|x names IH]; intros included distinct order.
  - eapply derive; [apply r_empty|constructor].
  - destruct order as [older order].
    inversion distinct as [|? ? fresh tail_distinct]; subst.
    assert (tail_included : List.incl names (rest st)).
    { intros y inside. apply included. now right. }
    pose proof (IH tail_included tail_distinct order) as formed.
    cbn [compact_context]. eapply derive; [apply r_ext|constructor; [|constructor]].
    assert (used : In x (tree_vars T)).
    { apply (Permutation_in x (Permutation_sym uses)), included. now left. }
    apply (planar_realizes_labels (now D st) T pasting x used (length D) Σ
      (compact_context D st names) (compact_name names)).
    + now apply now_scoped.
    + exact formed.
    + intros y in_decl. apply compact_variable_typable; try assumption.
      now apply older.
Qed.

Corollary formed_contraction_compact_target Σ D st names :
  definitions_ok Σ -> derivable Σ (j_ctx D) ->
  ct D st -> Permutation (rest st) names ->
  compact_dependency_order (current_dependencies D st) names ->
  derivable Σ (j_ctx (compact_context D st names)).
Proof.
  intros checked formed contracted reorder order.
  pose proof (checked_context_scope Σ checked D formed) as ctx.
  destruct (ranked_prefixes_from_endpoint_closure Σ D st formed ctx
    (formed_contraction_endpoint_closure Σ D checked formed) (Logic.proj1 (Logic.proj1 contracted)))
    as [scope _].
  apply compact_pasting_context_formed; try assumption.
  - exact (Logic.proj2 contracted).
  - intros x inside. exact (Permutation_in x (Permutation_sym reorder) inside).
  - apply (Permutation_NoDup reorder). exact (ContractionChecks.contracts_rest_nodup D st (Logic.proj1 contracted)).
Qed.

Theorem variable_compact_image_typed Σ D st names x y :
  definitions_ok Σ -> derivable Σ (j_ctx D) ->
  ct D st -> Permutation (rest st) names ->
  compact_dependency_order (current_dependencies D st) names ->
  x < length D -> kappa st x = var y ->
  derivable Σ (j_tm (compact_context D st names)
    (sub (compact_name names) (kappa st x)) (sub_ty (compact_name names) (now D st x))).
Proof.
  intros checked formed contracted reorder order bound image.
  pose proof (checked_context_scope Σ checked D formed) as ctx.
  pose proof (Logic.proj1 (Logic.proj1 contracted)) as steps_taken.
  destruct (ranked_prefixes_from_endpoint_closure Σ D st formed ctx
    (formed_contraction_endpoint_closure Σ D checked formed) steps_taken) as [scope _].
  destruct (contraction_preserves_declaration_types Σ D st formed steps_taken x y bound image)
    as [_ declaration].
  assert (same : now D st y = now D st x) by (unfold now; now rewrite declaration).
  rewrite image, <- same.
  change (derivable Σ (j_tm (compact_context D st names) (compact_name names y)
    (sub_ty (compact_name names) (now D st y)))).
  apply compact_variable_typable; try assumption.
  - apply (Permutation_NoDup reorder).
    exact (contracts_rest_nodup D st (Logic.proj1 contracted)).
  - exact (formed_contraction_compact_target Σ D st names checked formed contracted reorder order).
  - apply (Permutation_in y reorder).
    exact (contraction_variable_images_survive Σ D st formed steps_taken x y bound image).
Qed.

Local Lemma arguments_from_pointwise_typing Σ Γ T s :
  length s = length T ->
  derivable Σ (j_ctx Γ) ->
  (forall i A, nth_error T i = Some A ->
    derivable Σ (j_tm Γ (at_ s i) (sub_ty (at_ s) (wk_ty (S i) A)))) ->
  derivable Σ (j_args Γ s T).
Proof.
  revert T. induction s as [|t s IH]; intros [|A T] size formed images;
    cbn [length] in size; try discriminate.
  - now apply arguments_empty_iff.
  - apply arguments_ext_iff. split.
    + apply IH; [lia|exact formed|].
      intros i B found. pose proof (images (S i) B found) as later.
      rewrite !SubstitutionInduction.sub_ty_shift in later |- *.
      exact later.
    + pose proof (images 0 A eq_refl) as first.
      rewrite SubstitutionInduction.sub_ty_shift in first.
      exact first.
Qed.

Local Lemma compact_arguments_at D st names i :
  i < length D ->
  at_ (compact_arguments D st names) i = sub (compact_name names) (kappa st i).
Proof.
  intros bound. unfold at_, compact_arguments.
  apply nth_error_nth. rewrite nth_error_map, nth_error_seq.
  now rewrite (Logic.proj2 (Nat.ltb_lt _ _) bound).
Qed.

Theorem compact_substitution_from_nonvariable_images Σ D st names :
  definitions_ok Σ -> derivable Σ (j_ctx D) ->
  ct D st -> Permutation (rest st) names ->
  compact_dependency_order (current_dependencies D st) names ->
  (forall x, x < length D -> nonvariable (kappa st x) ->
    derivable Σ (j_tm (compact_context D st names)
      (sub (compact_name names) (kappa st x)) (sub_ty (compact_name names) (now D st x)))) ->
  derivable Σ (j_sub (compact_context D st names) (compact_arguments D st names) D).
Proof.
  intros checked formed contracted reorder order typed_nonvariable.
  apply substitution_iff. split; [exact formed|].
  apply arguments_from_pointwise_typing.
  - unfold compact_arguments. now rewrite length_map, length_seq.
  - exact (formed_contraction_compact_target Σ D st names checked formed contracted reorder order).
  - intros i A found.
    assert (bound : i < length D) by (apply nth_error_Some; congruence).
    assert (same : wk_ty (S i) A = tyat D i) by (unfold tyat; now rewrite found).
    rewrite same, compact_arguments_at by exact bound.
    rewrite (sub_ty_agree _ (length D) (at_ (compact_arguments D st names))
      (compose_sub (kappa st) (compact_name names))).
    + rewrite <- (sub_ty_comp (tyat D i) (kappa st) (compact_name names)
        (compose_sub (kappa st) (compact_name names))) by reflexivity.
      fold (now D st i).
      destruct (ContractionComparison.variable_or_nonvariable (kappa st i)) as [(y & image)|other].
      * exact (variable_compact_image_typed Σ D st names i y checked formed contracted reorder order bound image).
      * exact (typed_nonvariable i bound other).
    + apply tyat_scoped. exact (checked_context_scope Σ checked D formed).
    + intros j j_bound. now rewrite compact_arguments_at.
Qed.

Corollary contraction_pasting_target_formed Σ D st T :
  definitions_ok Σ -> derivable Σ (j_ctx D) -> contracts D st ->
  planar (now D st) T -> Permutation (tree_vars T) (rest st) ->
  derivable Σ (j_ctx (compact_context D st (rev (tree_declarations T)))).
Proof.
  intros checked formed contracted tree used.
  destruct (contraction_pasting_compact_order D st T tree used) as [names order].
  apply formed_contraction_compact_target; try assumption.
  split; [exact contracted|]. exists T. now split.
Qed.
