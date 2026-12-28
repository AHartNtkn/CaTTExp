(* Scope of the source maps used by morphism components. *)
From CaTTExp.Kernel Require Import Rules Scope.
From CaTTExp.Facts Require Import NamedScope ScopeTraversal SourceSubstitution.

Local Lemma substituting_arguments_scope n s t :
  scoped_args n s -> scoped_tm (length s + n) t -> scoped_tm n (sub (at_ s) t).
Proof.
  intros args scope. eapply substitute_tm_scope; [|exact scope].
  intros i bound. destruct (Nat.lt_ge_cases i (length s)) as [inside|outside].
  - now apply scoped_args_nth.
  - unfold at_. rewrite nth_overflow by exact outside. cbn [scoped_tm]. lia.
Qed.

Local Lemma identity_object_scope n t :
  scoped_tm n t -> scoped_tm n (id_ob t).
Proof.
  intro input.
  change (scoped_ctx 0 [star] /\ scoped_ty 1 (maps [var 0] (var 0)) /\ scoped_args n [t]).
  exact (conj (conj I I) (conj (conj (conj (Nat.lt_0_succ 0) I)
    (Nat.lt_0_succ 0)) (conj input I))).
Qed.

Lemma object_source_map_scope n d es σ τ h t :
  scoped_sg n (Sg d es) ->
  length σ = total entry_size es -> scoped_args n σ ->
  scoped_args n τ ->
  length h = total mor_size es -> scoped_args n h ->
  scoped_tm (total entry_size es + n) t ->
  scoped_args n (fst (object_source_map d es σ τ h t)) /\
  scoped_tm n (snd (object_source_map d es σ τ h t)).
Proof.
  intros signature σ_width σ_scope τ_scope h_width h_scope scope.
  assert (source : scoped_tm n (sub (at_ σ) t)).
  { apply substituting_arguments_scope; [exact σ_scope|now rewrite σ_width]. }
  unfold object_source_map.
  destruct (source_comp_index es t) as [j|] eqn:found.
  - split; [exact (conj source I)|].
    assert (j < length h) by (rewrite h_width; now apply source_component_in_bounds in found).
    pose proof (scoped_args_nth _ _ _ h_scope H) as term.
    unfold at_ in term. cbn [snd].
    now rewrite (nth_indep h (var (j - length h)) (var 0) H) in term.
  - split; [exact (conj source I)|].
    cbn [snd scoped_tm]. split; [now split|].
    split.
    + cbn [tel_size sg_mor sg_size entries].
      split.
      * split; [|exact I]. now apply wk_tm_scope_iff.
      * eapply substitute_tm_scope; [|exact scope].
        intros i bound. destruct (i <? total entry_size es); cbn [scoped_tm]; unfold sg_size, sg_mor; cbn [entries]; lia.
    + split; [now apply identity_object_scope|]. apply scoped_all_app; now split.
Qed.

Local Lemma signature_scope_drop n d k es :
  scoped_sg n (Sg d es) -> scoped_sg n (Sg d (skipn k es)).
Proof.
  revert es. induction k as [|k IH]; intros [|e es]; try exact (fun scoped => scoped).
  intros [_ tail]. now apply IH.
Qed.

Local Lemma recorded_source_scope n es r t :
  scoped_tm (total entry_size es + n) t -> recorded es t (Some r) ->
  scoped_tm (total entry_size (skipn (length es - r) es) + n)
    (unwk (total entry_size (firstn (length es - r) es)) t).
Proof.
  intros scope [_ [u <-]].
  set (a := total entry_size (firstn (length es - r) es)) in *.
  set (b := total entry_size (skipn (length es - r) es)) in *.
  assert (a + b = total entry_size es) by apply total_split.
  replace (total entry_size es + n) with (a + (b + n)) in scope by lia.
  rewrite unwk_wk. now apply wk_tm_scope_iff in scope.
Qed.

Lemma recorded_object_source_scope n self d es σ τ h ones t r result :
  scoped_sg n (Sg d es) ->
  length σ = total entry_size es -> scoped_args n σ ->
  scoped_args n τ ->
  length h = total mor_size es -> scoped_args n h ->
  scoped_tm (total entry_size es + n) t ->
  recorded es t (Some r) ->
  source_map self d es σ τ h ones (of_ty t (Some r)) = Some result ->
  scoped_args n (fst result) /\ scoped_tm n (snd result).
Proof.
  intros signature σ_width σ_scope τ_scope h_width h_scope scope record [= <-].
  apply object_source_map_scope.
  - now apply signature_scope_drop.
  - rewrite length_skipn, σ_width.
    pose proof (total_split entry_size (length es - r) es). lia.
  - now apply scoped_args_skipn.
  - now apply scoped_args_skipn.
  - rewrite length_skipn, h_width.
    pose proof (total_split mor_size (length es - r) es). lia.
  - now apply scoped_args_skipn.
  - now apply recorded_source_scope.
Qed.

Lemma pull_signature_scope n E S X p t :
  scoped_tm n E -> scoped_tm n S -> scoped_tm n X -> scoped_tm n p -> scoped_tm n t ->
  scoped_sg n (pull_sg E S X p t).
Proof.
  intros E_scope S_scope X_scope p_scope t_scope.
  change (scoped_tm n ((gen (pull_sg (var 4) (var 3) (var 2) (var 1) (var 0)) 0)
    [! [t; p; X; S; E]])).
  apply (substitute_tm_scope _ 5 n (at_ [t; p; X; S; E])).
  - intros i bound. apply scoped_args_nth; [repeat split; try assumption|exact bound].
  - apply pull_template_scope.
Qed.

Local Lemma explicit_family_part_scope n v s G i :
  scoped_fam n (Fam v s G) -> length G = fib_size -> i < fib_size ->
  scoped_tm n (part_of G i).
Proof.
  intros parts width inside.
  assert (7 - i < length G) by (rewrite width; unfold fib_size; lia).
  pose proof (scoped_args_nth _ _ _ parts H) as scope.
  unfold part_of, at_ in *. now rewrite (nth_indep G (var (7 - i - length G)) (var 0) H) in scope.
Qed.

Lemma value_projections_scope n w :
  scoped_value n w ->
  Forall (fun F => length (data F) = fib_size) (value_families w) ->
  scoped_tm n (val_total w) /\ scoped_tm n (val_map w).
Proof.
  revert w. fix recurse 1.
  intros [S t X F|X F|Z P] scope lengths.
  - destruct scope as (S_scope & t_scope & X_scope & F_scope).
    assert (base_scope : scoped_tm n (fam_total F) /\ scoped_tm n (fam_map F)).
    { destruct F as [v s G|w]; [|exact (recurse w F_scope lengths)].
      pose proof (Forall_inv lengths) as width.
      change (length G = fib_size) in width.
      split; apply (explicit_family_part_scope n v s G); try assumption; unfold fib_size; lia. }
    destruct base_scope as [E_scope p_scope].
    pose proof (pull_signature_scope n (fam_total F) S X (fam_map F) t
      E_scope S_scope X_scope p_scope t_scope) as signature.
    exact (conj signature signature).
  - destruct scope as [_ F_scope].
    destruct F as [v s G|w]; [|exact (recurse w F_scope lengths)].
    pose proof (Forall_inv lengths) as width.
    change (length G = fib_size) in width.
    split; apply (explicit_family_part_scope n v s G); try assumption; unfold fib_size; lia.
  - destruct scope as [_ signature]. exact (conj signature signature).
Qed.

Lemma recorded_nonstructure_source_scope n self d es σ τ h ones w r result :
  (forall Z P, w <> structure Z P) ->
  scoped_sg n (Sg d es) ->
  length σ = total entry_size es -> scoped_args n σ ->
  scoped_args n τ ->
  length h = total mor_size es -> scoped_args n h ->
  scoped_value (total entry_size es + n) w ->
  Forall (fun F => length (data F) = fib_size) (value_families w) ->
  recorded es (val_total w) (Some r) ->
  source_map self d es σ τ h ones (of_value w (Some r)) = Some result ->
  scoped_args n (fst result) /\ scoped_tm n (snd result).
Proof.
  intros nonstructure signature σ_width σ_scope τ_scope h_width h_scope scope lengths recorded mapped.
  destruct (value_projections_scope _ _ scope lengths) as [total_scope _].
  apply (recorded_object_source_scope n self d es σ τ h ones (val_total w) r result);
    try assumption.
  destruct w as [S t X F|X F|Z P]; try exact mapped.
  now destruct (nonstructure Z P eq_refl).
Qed.
