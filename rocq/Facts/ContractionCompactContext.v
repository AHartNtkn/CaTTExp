(* Compact declaration lists for a contracted state. *)
From CaTTExp.Kernel Require Import CompactContext Rules Scope.
From CaTTExp.Facts Require Import ContractionChecks ContractionEndpointClosure
  ContractionNameSupport ContractionRank ContractionSurvivorSupport ContractionTypedAgreement
  ContractionTypedSupport
  RenamingSyntax ScopeTraversal Substitution TypingScope.

Corollary formed_contraction_survivor_support Σ D st :
  definitions_ok Σ -> derivable Σ (j_ctx D) -> ct D st -> survivor_support D st.
Proof.
  intros checked formed [[run _] _].
  exact (survivor_support_from_endpoint_closure Σ D st checked formed
    (formed_contraction_endpoint_closure Σ D checked formed) run).
Qed.

Lemma compact_context_length D st names :
  length (compact_context D st names) = length names.
Proof. induction names; cbn [compact_context length]; now rewrite ?IHnames. Qed.

Local Lemma compact_scope D st names :
  scoped_ctx 0 D -> scoped_state D st ->
  compact_dependency_order (current_dependencies D st) names ->
  scoped_ctx 0 (compact_context D st names).
Proof.
  intros ctx state. induction names as [|x names IH]; [exact (fun _ => I)|].
  intros [older order].
  change (scoped_ty (length (compact_context D st names) + 0)
    (sub_ty (compact_name names) (now D st x)) /\ scoped_ctx 0 (compact_context D st names)).
  rewrite compact_context_length, Nat.add_0_r. split; [|now apply IH].
  apply (compact_type_scope (length D)); [now apply now_scoped|exact older].
Qed.

Local Lemma compact_order_members deps names x :
  compact_dependency_order deps names -> In x names -> List.incl (deps x) names.
Proof.
  induction names as [|y names IH]; [now intros _ []|].
  intros [head tail] [<-|inside] dep used.
  - right. now apply head.
  - right. exact (IH tail inside dep used).
Qed.

Local Lemma compact_type_add_name D st x y suffix :
  scoped_ctx 0 D -> scoped_state D st ->
  ~ In x suffix ->
  List.incl (current_dependencies D st y) suffix ->
  wk_ty 1 (sub_ty (compact_name suffix) (now D st y)) =
    sub_ty (compact_name (x :: suffix)) (now D st y).
Proof.
  intros formed state fresh older. unfold wk_ty. rewrite ren_ty_as_sub.
  rewrite (sub_ty_comp _ _ _ (compose_sub (compact_name suffix) (fun i => var (1+i))))
    by reflexivity.
  apply (substitute_agree_on_ty_names (length D)); [now apply now_scoped|].
  intros d used. pose proof (older d used) as in_suffix.
  assert (different : d <> x) by (intros ->; contradiction).
  destruct (ContractionSurvivorSupport.surviving_name_index_exists suffix d in_suffix) as [i found].
  unfold compose_sub, compact_name. cbn [surviving_name_index].
  now rewrite (Logic.proj2 (Nat.eqb_neq _ _) different), found.
Qed.

Lemma compact_type_lookup D st names x i :
  scoped_ctx 0 D -> scoped_state D st ->
  NoDup names ->
  compact_dependency_order (current_dependencies D st) names ->
  surviving_name_index x names = Some i ->
  tyat (compact_context D st names) i = sub_ty (compact_name names) (now D st x).
Proof.
  revert i. induction names as [|y suffix IH]; [discriminate|].
  intros i ctx state distinct [head tail] found. inversion distinct as [|? ? fresh tail_distinct]; subst.
  cbn [surviving_name_index] in found.
  destruct (x =? y) eqn:at_head.
  - apply Nat.eqb_eq in at_head as ->. injection found as <-.
    change (wk_ty 1 (sub_ty (compact_name suffix) (now D st y)) =
      sub_ty (compact_name (y :: suffix)) (now D st y)).
    exact (compact_type_add_name D st y y suffix ctx state fresh head).
  - destruct (surviving_name_index x suffix) as [j|] eqn:in_tail; [|discriminate].
    injection found as <-. change (S j) with (1+j).
    rewrite ContractionTypedSupport.type_at_suffix.
    change (wk_ty 1 (tyat (compact_context D st suffix) j) =
      sub_ty (compact_name (y :: suffix)) (now D st x)).
    rewrite (IH j ctx state tail_distinct tail) by reflexivity.
    apply compact_type_add_name; try assumption.
    apply compact_order_members; [exact tail|].
    apply nth_error_In with (n := j).
    exact (ContractionSurvivorSupport.surviving_name_index_lookup suffix x j in_tail).
Qed.

Theorem formed_contraction_compact_scope Σ D st names :
  definitions_ok Σ -> derivable Σ (j_ctx D) -> ct D st ->
  Permutation (rest st) names ->
  compact_dependency_order (current_dependencies D st) names ->
  scoped_ctx 0 (compact_context D st names) /\
  (forall x, x < length D ->
    scoped_tm (length names) (sub (compact_name names) (kappa st x)) /\
    sub (surviving_name names) (sub (compact_name names) (kappa st x)) = kappa st x).
Proof.
  intros checked formed contracted reorder order.
  pose proof (checked_context_scope Σ checked D formed) as ctx.
  destruct (ranked_prefixes_from_endpoint_closure Σ D st formed ctx
    (formed_contraction_endpoint_closure Σ D checked formed) (Logic.proj1 (Logic.proj1 contracted)))
    as [scope _].
  split; [now apply compact_scope|].
  pose proof (formed_contraction_survivor_support Σ D st checked formed contracted) as support.
  assert (renamed : survivor_support D (State (kappa st) names)).
  { intros x bound d present. apply (Permutation_in d reorder). exact (support _ bound _ present). }
  exact (compact_contraction_images D (State (kappa st) names) scope renamed).
Qed.
