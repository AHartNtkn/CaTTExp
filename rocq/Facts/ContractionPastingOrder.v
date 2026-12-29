(* Chronological pasting declarations supply a valid compact context order. *)
From CaTTExp.Kernel Require Import CompactContext Rules.
From CaTTExp.Facts Require Import ContractionRank PastingDeclarationScope.

Local Lemma compact_order_from_positions deps names :
  (forall pre x post, names = pre ++ x :: post -> List.incl (deps x) post) ->
  compact_dependency_order deps names.
Proof.
  induction names as [|x names IH]; intros ordered; [exact I|].
  split.
  - exact (ordered [] x names eq_refl).
  - apply IH. intros pre y post position.
    apply (ordered (x :: pre) y post). cbn [app]. now rewrite position.
Qed.

Theorem planar_compact_context_order D st T :
  planar (now D st) T ->
  compact_dependency_order (current_dependencies D st) (rev (tree_declarations T)).
Proof.
  intros tree. apply compact_order_from_positions.
  intros pre c post position x used.
  assert (forward : tree_declarations T = rev post ++ c :: rev pre).
  { apply (f_equal (@rev nat)) in position.
    rewrite rev_involutive, rev_app_distr in position.
    cbn [rev] in position. now rewrite <- app_assoc in position. }
  apply in_rev. exact (tree_declarations_scope (now D st) T (length D)
    tree (rev post) c (rev pre) forward x used).
Qed.

Corollary contraction_pasting_compact_order D st T :
  planar (now D st) T ->
  Permutation (tree_vars T) (rest st) ->
  Permutation (rest st) (rev (tree_declarations T)) /\
  compact_dependency_order (current_dependencies D st) (rev (tree_declarations T)).
Proof.
  intros tree names. split.
  - eapply Permutation_trans; [exact (Permutation_sym names)|].
    eapply Permutation_trans; [apply Permutation_sym, tree_declarations_permutation|apply Permutation_rev].
  - exact (planar_compact_context_order D st T tree).
Qed.
