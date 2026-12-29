(* A context contraction step can be replayed under a bijection of its current names. *)
From CaTTExp.Kernel Require Import Renaming Scope.
From CaTTExp.Facts Require Import ContractionChecks ContractionJoining
  ContractionNameSupport ContractionRank ContractionReindexNames ContractionSurvivorSupport
  ContractionTrace ContractionTypedAgreement RenamingSyntax Substitution TypingScope.

Definition contraction_reindex_on D E (ρ : nat -> nat) s t (φ : nat -> nat) : Prop :=
  renames_names φ (rest s) (rest t) /\
  (forall x, In x (rest s) -> now E t (φ x) = ren_ty φ (now D s x)) /\
  (forall i, i < length D -> ren φ (kappa s i) = kappa t (ρ i)).

Lemma reindex_renamed_equality φ A : is_eq (ren_ty φ A) <-> is_eq A.
Proof. destruct A as [|Xs Z|[|] g B l r]; reflexivity. Qed.

Lemma reindex_name_preimage φ xs ys y :
  renames_names φ xs ys -> In y ys -> exists x, In x xs /\ φ x = y.
Proof.
  intros [permutation _] present.
  apply (Permutation_in y (Permutation_sym permutation)) in present.
  now apply in_map_iff in present as (x & image & inside); exists x.
Qed.

Local Lemma reindex_name_image φ xs ys x :
  renames_names φ xs ys -> In x xs -> In (φ x) ys.
Proof.
  intros [permutation _] present.
  eapply Permutation_in; [exact permutation|now apply in_map].
Qed.

Local Lemma eqb_on_names φ xs ys x y :
  renames_names φ xs ys -> In x xs -> In y xs ->
  (φ x =? φ y) = (x =? y).
Proof.
  intros [_ injective] x_here y_here.
  destruct (Nat.eqb_spec x y) as [->|distinct].
  - apply Nat.eqb_refl.
  - apply Nat.eqb_neq. intros same. exact (distinct (injective x y x_here y_here same)).
Qed.

Local Lemma rename_refl_at φ g B u :
  ren φ (refl_at g B u) = refl_at g (ren_ty φ B) (ren φ u).
Proof. rewrite !ren_tm_as_sub, ren_ty_as_sub. apply subst_refl_at. Qed.

Local Lemma rename_update_on φ names images c y g B u :
  renames_names φ names images -> In c names -> In y names ->
  forall x, In x names ->
  ren φ (contraction_update c y g B u x) =
  contraction_update (φ c) (φ y) g (ren_ty φ B) (ren φ u) (φ x).
Proof.
  intros names_match c_here y_here x x_here. unfold contraction_update.
  rewrite (eqb_on_names φ names images x y names_match x_here y_here),
    (eqb_on_names φ names images x c names_match x_here c_here).
  destruct (x =? y), (x =? c); try reflexivity. apply rename_refl_at.
Qed.

Local Lemma rename_update_flip_on φ names images c y z g B :
  renames_names φ names images -> In c names -> In y names -> In z names ->
  c <> y -> c <> z -> y <> z ->
  ren_ty (replace_name φ z (φ y)) B = ren_ty φ B ->
  forall x, In x names ->
  ren (replace_name φ z (φ y)) (contraction_update c y g B (var z) x) =
  contraction_update (φ c) (φ z) g (ren_ty φ B) (var (φ y)) (φ x).
Proof.
  intros names_match c_here y_here z_here c_y c_z y_z base x x_here.
  unfold contraction_update.
  rewrite (eqb_on_names φ names images x z names_match x_here z_here),
    (eqb_on_names φ names images x c names_match x_here c_here).
  destruct (Nat.eq_dec x y) as [->|x_y].
  - rewrite Nat.eqb_refl, (Logic.proj2 (Nat.eqb_neq y z) y_z),
      (Logic.proj2 (Nat.eqb_neq y c) ltac:(congruence)).
    change (var (replace_name φ z (φ y) z) = var (φ y)).
    unfold replace_name. now rewrite Nat.eqb_refl.
  - rewrite (Logic.proj2 (Nat.eqb_neq x y) x_y).
    destruct (Nat.eq_dec x c) as [->|x_c].
    + rewrite Nat.eqb_refl, (Logic.proj2 (Nat.eqb_neq c z) c_z), rename_refl_at, base.
      change (refl_at g (ren_ty φ B) (var (replace_name φ z (φ y) z)) =
        refl_at g (ren_ty φ B) (var (φ y))).
      unfold replace_name. now rewrite Nat.eqb_refl.
    + rewrite (Logic.proj2 (Nat.eqb_neq x c) x_c).
      change (var (replace_name φ z (φ y) x) =
        (if x =? z then var (φ y) else var (φ x))).
      unfold replace_name. now destruct (x =? z).
Qed.

Local Lemma commute_term_update n u names φ φ' f h :
  scoped_tm n u -> List.incl (tm_names n u) names ->
  (forall x, In x names -> ren φ' (f x) = h (φ x)) ->
  ren φ' (sub f u) = sub h (ren φ u).
Proof.
  intros scope supported updates.
  rewrite !ren_tm_as_sub.
  rewrite (sub_tm_comp u f (fun i => var (φ' i)) (fun i => ren φ' (f i)))
    by (intros i; symmetry; apply ren_tm_as_sub).
  rewrite (sub_tm_comp u (fun i => var (φ i)) h (fun i => h (φ i))) by reflexivity.
  apply (substitute_agree_on_tm_names n); [exact scope|].
  intros x used. exact (updates x (supported x used)).
Qed.

Local Lemma commute_type_update n A names φ φ' f h :
  scoped_ty n A -> List.incl (ty_names n A) names ->
  (forall x, In x names -> ren φ' (f x) = h (φ x)) ->
  ren_ty φ' (sub_ty f A) = sub_ty h (ren_ty φ A).
Proof.
  intros scope supported updates.
  rewrite !ren_ty_as_sub.
  rewrite (sub_ty_comp A f (fun i => var (φ' i)) (fun i => ren φ' (f i)))
    by (intros i; symmetry; apply ren_tm_as_sub).
  rewrite (sub_ty_comp A (fun i => var (φ i)) h (fun i => h (φ i))) by reflexivity.
  apply (substitute_agree_on_ty_names n); [exact scope|].
  intros x used. exact (updates x (supported x used)).
Qed.

Local Definition advance st c y g B u :=
  State (compose_sub (kappa st) (contraction_update c y g B u)) (without c y (rest st)).

Local Lemma advance_reindex_on D E ρ s t φ φ' c y c' y' g B B' u u' rank :
  scoped_ctx 0 D ->
  scoped_state D s ->
  survivor_support D s ->
  dependency_rank (current_dependencies D s) (rest s) rank ->
  contraction_reindex_on D E ρ s t φ ->
  renames_names φ' (without c y (rest s)) (without c' y' (rest t)) ->
  (forall x, In x (without c y (rest s)) -> now E t (φ' x) = ren_ty φ (now D s x)) ->
  (forall x, In x (rest s) -> ren φ' (contraction_update c y g B u x) =
    contraction_update c' y' g B' u' (φ x)) ->
  contraction_reindex_on D E ρ (advance s c y g B u) (advance t c' y' g B' u') φ'.
Proof.
  intros ctx scope supported ranked [_ [_ images]] names lookup updates.
  split; [exact names|]. split.
  - intros x here. change (In x (without c y (rest s))) in here.
    unfold advance, now. cbn [kappa].
    rewrite <- (sub_ty_comp (tyat E (φ' x)) (kappa t) (contraction_update c' y' g B' u')
      (compose_sub (kappa t) (contraction_update c' y' g B' u'))) by reflexivity.
    rewrite <- (sub_ty_comp (tyat D x) (kappa s) (contraction_update c y g B u)
      (compose_sub (kappa s) (contraction_update c y g B u))) by reflexivity.
    fold (now E t (φ' x)) (now D s x). rewrite (lookup x here).
    symmetry. eapply commute_type_update; [exact (now_scoped D s x ctx scope)| |exact updates].
    intros d used. apply survives_removal in here as [previous _].
    exact (Logic.proj1 (ranked x d previous used)).
  - intros i bound. unfold advance. cbn [kappa]. unfold compose_sub.
    rewrite <- (images i bound).
    exact (commute_term_update (length D) (kappa s i) (rest s) φ φ'
      (contraction_update c y g B u) (contraction_update c' y' g B' u')
      (scope i bound) (supported i bound) updates).
Qed.

Local Lemma renamed_dimension φ A :
  contraction_dimension (ren_ty φ A) = contraction_dimension A.
Proof. rewrite ren_ty_as_sub. apply contraction_dimension_substitution. Qed.

Local Lemma rename_maximal D E s t φ c :
  renames_names φ (rest s) (rest t) ->
  (forall x, In x (rest s) -> now E t (φ x) = ren_ty φ (now D s x)) ->
  In c (rest s) ->
  (forall x, In x (rest s) -> is_eq (now D s x) ->
    contraction_dimension (now D s x) <= contraction_dimension (now D s c)) ->
  forall d, In d (rest t) -> is_eq (now E t d) ->
    contraction_dimension (now E t d) <= contraction_dimension (now E t (φ c)).
Proof.
  intros names lookup c_here maximal d present equality.
  destruct (reindex_name_preimage φ _ _ d names present) as (x & x_here & <-).
  rewrite (lookup x x_here) in equality.
  rewrite (lookup x x_here), (lookup c c_here), !renamed_dimension.
  exact (maximal x x_here (Logic.proj1 (reindex_renamed_equality φ _) equality)).
Qed.

Theorem contraction_reindex_step Σ D E ρ s t φ out :
  definitions_ok Σ -> derivable Σ (j_ctx D) ->
  steps D (State var (seq 0 (length D))) s ->
  step D s out ->
  contraction_reindex_on D E ρ s t φ ->
  exists target φ', step E t target /\ contraction_reindex_on D E ρ out target φ'.
Proof.
  intros checked formed prefix next.
  destruct next as [s c y u g B l r c_here y_here declaration ends absent highest earlier].
  intros [names [lookup images]].
  pose proof (checked_context_scope Σ checked D formed) as ctx.
  pose proof (formed_contraction_endpoint_closure Σ D checked formed) as closure.
  destruct (ranked_prefixes_from_endpoint_closure Σ D s formed ctx closure prefix)
    as [scope [rank ranked]].
  pose proof (survivor_support_from_endpoint_closure Σ D s checked formed closure prefix) as supported.
  pose proof (now_scoped D s c ctx scope) as type_scope.
  rewrite declaration in type_scope. destruct type_scope as [base_scope [left_scope right_scope]].
  assert (u_scope : scoped_tm (length D) u).
  { destruct ends as [[<- _]|[_ <-]]; assumption. }
  assert (u_supported : List.incl (tm_names (length D) u) (rest s)).
  { intros x used.
    apply (ranked_endpoint_names D s c y g B l r u rank ranked c_here declaration ends).
    unfold endpoint_support. apply in_or_app. now right. }
  assert (image_type : now E t (φ c) =
    cell Eq g (ren_ty φ B) (ren φ l) (ren φ r)).
  { now rewrite (lookup c c_here), declaration. }
  pose proof (rename_maximal D E s t φ c names lookup c_here highest) as target_maximal.
  pose proof (reindex_name_image φ _ _ c names c_here) as target_c.
  pose proof (reindex_name_image φ _ _ y names y_here) as target_y.
  assert (aligned : (forall z, ren φ u = var z -> φ y < z) ->
    exists target φ', step E t target /\
      contraction_reindex_on D E ρ (advance s c y g B u) target φ').
  { intros order.
    exists (advance t (φ c) (φ y) g (ren_ty φ B) (ren φ u)), φ. split.
    - unfold advance, compose_sub, contraction_update.
      eapply step_at with (l := ren φ l) (r := ren φ r); try eassumption.
      + destruct ends as [[-> ->]|[-> ->]]; [left|right]; split; reflexivity.
      + exact (renamed_misses (length D) φ (rest s) y u u_scope u_supported y_here
          (Logic.proj2 names) absent).
    - eapply advance_reindex_on with (rank := rank) (φ := φ); try eassumption.
      + exact (conj names (conj lookup images)).
      + exact (rename_names_without φ _ _ c y names c_here y_here).
      + intros x here. apply survives_removal in here as [previous _]. exact (lookup x previous).
      + exact (rename_update_on φ _ _ c y g B u names c_here y_here). }
  destruct (Nat.lt_ge_cases (φ y) (match u with var z => φ z | _ => S (φ y) end))
    as [same_order|reversed].
  - apply aligned. intros z image.
    rewrite ren_tm_as_sub in image.
    apply variable_before_substitution in image as (w & at_var & at_z).
    subst u. change (var (φ w) = var z) in at_z. now injection at_z as <-.
  - assert (variable_end : exists z, u = var z).
    { destruct u; try (cbn in reversed; lia). now exists n. }
    destruct variable_end as [z ->]. cbn in reversed.
    assert (z_here : In z (rest s)).
    { apply u_supported, endpoint_variable_name. exact u_scope. }
    assert (y_z : y <> z) by (intros ->; specialize (earlier z eq_refl); lia).
    assert (c_y : c <> y).
    { exact (contraction_end_distinct Σ D s c y g B l r formed prefix declaration ltac:(tauto)). }
    assert (c_z : c <> z).
    { exact (contraction_end_distinct Σ D s c z g B l r formed prefix declaration ltac:(tauto)). }
    assert (image_order : φ z < φ y).
    { pose proof (Logic.proj2 names y z y_here z_here) as injective. lia. }
    assert (base_y : now D s y = B).
    { exact (surviving_endpoint_original_type Σ D s c y g B l r formed prefix declaration ltac:(tauto)). }
    assert (base_z : now D s z = B).
    { exact (surviving_endpoint_original_type Σ D s c z g B l r formed prefix declaration ltac:(tauto)). }
    assert (base_no_z : ~ In z (ty_names (length D) B)).
    { intros used. rewrite <- base_z in used.
      destruct (ranked z z z_here used) as [_ impossible]. lia. }
    set (φ' := replace_name φ z (φ y)).
    assert (renamed_base : ren_ty φ' B = ren_ty φ B).
    { rewrite !ren_ty_as_sub. apply (substitute_agree_on_ty_names (length D)); [exact base_scope|].
      intros x used. unfold φ', replace_name.
      destruct (Nat.eqb_spec x z) as [->|distinct]; [contradiction|reflexivity]. }
    assert (distinct : NoDup (rest s)).
    { exact (Logic.proj1 (steps_rest D _ _ prefix (seq_NoDup _ _))). }
    exists (advance t (φ c) (φ z) g (ren_ty φ B) (var (φ y))), φ'. split.
    + unfold advance, compose_sub, contraction_update.
      eapply step_at with (l := ren φ l) (r := ren φ r).
      * exact target_c.
      * exact (reindex_name_image φ _ _ z names z_here).
      * exact image_type.
      * destruct ends as [[-> ->]|[-> ->]]; [right|left]; split; reflexivity.
      * apply misses_variable. lia.
      * exact target_maximal.
      * intros w [= <-]. exact image_order.
    + eapply advance_reindex_on with (rank := rank) (φ := φ); try eassumption.
      * exact (conj names (conj lookup images)).
      * exact (rename_names_without_flip φ _ _ c y z distinct names c_here y_here z_here c_y c_z y_z).
      * intros x here. apply survives_removal in here as [previous _].
        unfold φ', replace_name. destruct (Nat.eqb_spec x z) as [->|other].
        -- now rewrite (lookup y y_here), base_y, base_z.
        -- exact (lookup x previous).
      * exact (rename_update_flip_on φ _ _ c y z g B
          names c_here y_here z_here c_y c_z y_z renamed_base).
Qed.
