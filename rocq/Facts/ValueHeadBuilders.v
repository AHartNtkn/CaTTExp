(* Bounds for the syntax operations used by morphisms of recorded sources. *)
From CaTTExp.Kernel Require Import Rules.
From CaTTExp.Facts Require Import OperationHeadBounds OperationHeadTraversal NamedHeadBounds
  SignatureHeadBounds PrimitiveBuilderHeadBounds PrimitiveCoreHeadBounds.

Lemma bounded_nth_term n ts i :
  bounded_terms n ts -> term_head_bound (nth i ts (var 0)) <= n.
Proof.
  intros all. unfold bounded_terms in all. destruct (Nat.lt_ge_cases i (length ts)) as [within|outside].
  - rewrite Forall_forall in all. apply all. now apply nth_In.
  - rewrite nth_overflow by exact outside. apply bounded_var.
Qed.

Lemma bounded_skip_terms n ts i : bounded_terms n ts -> bounded_terms n (skipn i ts).
Proof.
  intro all. rewrite <- (firstn_skipn i ts) in all. now apply Forall_app in all as [_ suffix].
Qed.

Lemma bounded_skip_entries n es i : bounded_entries n es -> bounded_entries n (skipn i es).
Proof.
  intro all. rewrite <- (firstn_skipn i es) in all. now apply Forall_app in all as [_ suffix].
Qed.

Lemma bounded_renamed_value n f w :
  value_head_bound w <= n -> value_head_bound (tr_value _ (fun f i => var (f i)) up_ren f w) <= n.
Proof.
  destruct (traversal_head_bound n false (fun f i => var (f i)) up_ren
    (fun width f _ i => OperationHeadTraversal.variable_renaming_bound n false (up_ren width f) i))
    as (_ & _ & _ & _ & _ & bound & _).
  exact (bound w f (OperationHeadTraversal.variable_renaming_bound n false f)).
Qed.

Lemma bounded_substituted_value n f w :
  (forall i, term_head_bound (f i) <= n) ->
  value_head_bound w <= n -> value_head_bound (sub_value f w) <= n.
Proof.
  intro args.
  destruct (traversal_head_bound n false (fun f i => f i) up_sub
    (OperationHeadTraversal.substitute_under_bound n false)) as (_ & _ & _ & _ & _ & bound & _).
  exact (bound w f (fun i _ => args i)).
Qed.

Lemma bounded_weakened_signature n k P :
  signature_head_bound P <= n -> signature_head_bound (wk_sg k P) <= n.
Proof.
  destruct (traversal_head_bound n false (fun f i => var (f i)) up_ren
    (fun width f _ i => OperationHeadTraversal.variable_renaming_bound n false (up_ren width f) i))
    as (_ & _ & _ & bound & _).
  exact (bound P (Nat.add k) (OperationHeadTraversal.variable_renaming_bound n false (Nat.add k))).
Qed.

Lemma bounded_weakened_terms n k s : bounded_terms n s -> bounded_terms n (map (wk k) s).
Proof.
  intro bounds. apply Forall_map. eapply Forall_impl; [|exact bounds].
  intros t known. unfold wk. now apply rename_term_head_bound.
Qed.

Lemma bounded_values_and_families n :
  (forall w, value_head_bound w <= n ->
    term_head_bound (val_total w) <= n /\ term_head_bound (val_map w) <= n) /\
  (forall F, family_head_bound F <= n ->
    term_head_bound (fam_total F) <= n /\ term_head_bound (fam_map F) <= n).
Proof.
  assert (paired : forall w, value_head_bound w <= n ->
    term_head_bound (val_total w) <= n /\ term_head_bound (val_map w) <= n).
  { fix Values 1 with
      (Families F (bound : family_head_bound F <= n) {struct F} :
        term_head_bound (fam_total F) <= n /\ term_head_bound (fam_map F) <= n).
    - intros [S t N F|N F|Z P] bounds.
      + change (Nat.max (args_head_bound [S;t;N]) (family_head_bound F) <= n) in bounds.
        apply Nat.max_lub_iff in bounds as [args family].
        apply list_head_bound_iff in args.
        destruct (Families F family) as [total map_bound].
        assert (signature : signature_head_bound (pull_sg (fam_total F) S N (fam_map F) t) <= n).
        { apply bounded_pull_sg.
          constructor; [exact total|]. constructor; [exact (Forall_inv args)|].
          constructor; [exact (Forall_inv (Forall_inv_tail (Forall_inv_tail args)))|].
          constructor; [exact map_bound|].
          constructor; [exact (Forall_inv (Forall_inv_tail args))|constructor]. }
        split.
        * exact (bounded_gen n _ 0 signature).
        * exact (bounded_gen n _ 2 signature).
      + change (Nat.max (term_head_bound N) (family_head_bound F) <= n) in bounds.
        apply Nat.max_lub_iff in bounds as [_ family]. exact (Families F family).
      + change (Nat.max (term_head_bound Z) (signature_head_bound P) <= n) in bounds.
        apply Nat.max_lub_iff in bounds as [_ signature].
        exact (conj (bounded_gen n P 0 signature) (bounded_gen n P 1 signature)).
    - intros F bound. destruct F as [v s ts|w]; [|exact (Values w bound)].
      change (args_head_bound ts <= n) in bound. apply list_head_bound_iff in bound.
      exact (conj (bounded_nth_term n ts 7 bound) (bounded_nth_term n ts 6 bound)). }
  split; [exact paired|].
  intros [v s ts|w] bounds; [|exact (paired w bounds)].
  change (args_head_bound ts <= n) in bounds. apply list_head_bound_iff in bounds.
  exact (conj (bounded_nth_term n ts 7 bounds) (bounded_nth_term n ts 6 bounds)).
Qed.

Lemma bounded_value_source n w :
  value_head_bound w <= n -> term_head_bound (val_source w) <= n.
Proof.
  destruct w as [S t N F|N F|Z [d es]]; intro bounds; cbn [value_head_bound val_source entries] in *.
  - apply Nat.max_lub_iff in bounds as [args _].
    apply list_head_bound_iff in args. exact (Forall_inv args).
  - exact (Logic.proj1 (Logic.proj1 (Nat.max_lub_iff _ _ _) bounds)).
  - apply Nat.max_lub_iff in bounds as [base signature].
    destruct (nth_error (rev es) 1) as [e|] eqn:found; [|exact base].
    assert (member : In e es).
    { apply (Logic.proj2 (in_rev _ _)). now apply nth_error_In in found. }
    change (list_head_bound entry_head_bound es <= n) in signature.
    apply list_head_bound_iff in signature. rewrite Forall_forall in signature.
    specialize (signature e member).
    destruct e; try exact base.
    + unfold unwk. apply rename_term_head_bound. exact signature.
    + destruct A; try exact base.
      unfold unwk. apply rename_term_head_bound. apply bounded_maps in signature. exact (Logic.proj2 signature).
Qed.
