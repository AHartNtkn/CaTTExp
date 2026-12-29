(* Removing a formed prefix from a judgment weakened over that prefix. *)
From Stdlib Require Import List Lia.
From CaTTExp.Kernel Require Import Rules Scope.
From CaTTExp.Facts Require Import ContractionEndpointClosure ContractionNameSupport
  ContractionRank ContractionTypedSupport Presupposition RenamingSyntax ScopeTraversal
  SourceSubstitution Substitution SupportedSignatureContractions SupportedSubstitution
  SupportedSubstitutionRows TypedRenaming TypingScope.
Import ListNotations.

Local Definition drop_prefix k i := var (i - k).

Local Lemma prefix_retraction_term k t : sub (drop_prefix k) (wk k t) = t.
Proof.
  rewrite wk_as_sub. transitivity (sub var t).
  - apply sub_tm_comp. intro i. change (var (k + i - k) = var i). f_equal. lia.
  - now apply sub_tm_identity.
Qed.

Local Lemma prefix_retraction_type k A : sub_ty (drop_prefix k) (wk_ty k A) = A.
Proof.
  unfold wk_ty. rewrite ren_ty_as_sub. transitivity (sub_ty var A).
  - apply sub_ty_comp. intro i. change (var (k + i - k) = var i). f_equal. lia.
  - now apply sub_ty_identity.
Qed.

Local Lemma skip_prefix {X : Type} (prefix tail : list X) :
  skipn (length prefix) (prefix ++ tail) = tail.
Proof. now rewrite skipn_app, skipn_all, Nat.sub_diag. Qed.

Local Lemma weakened_name_in_suffix k n A i :
  scoped_ty n A -> In i (ty_names (k + n) (wk_ty k A)) -> In i (seq k n).
Proof.
  intros scoped used.
  pose proof (ty_name_bound _ _ _ used) as upper.
  apply in_seq. split; [|exact upper].
  unfold wk_ty in used. rewrite ren_ty_as_sub in used.
  apply (names_after_type_substitution n) in used; [|exact scoped].
  apply in_flat_map in used as (j & _ & image).
  apply variable_names in image. destruct image as [<-|[]]. lia.
Qed.

Local Lemma suffix_substitution Σ prefix Γ :
  definitions_ok Σ ->
  derivable Σ (j_ctx (prefix ++ Γ)) ->
  supported_substitution Σ (prefix ++ Γ) Γ (seq (length prefix) (length Γ))
    (drop_prefix (length prefix)).
Proof.
  intros checked formed.
  pose proof (context_suffix Σ prefix Γ formed) as tail.
  constructor; [exact formed|exact tail| | |].
  - intros i used. apply in_seq in used. now rewrite length_app.
  - intros i used d dep. apply in_seq in used as [lower upper].
    set (j := i - length prefix).
    assert (index : i = length prefix + j) by (unfold j; lia).
    rewrite index in dep. unfold original_dependencies in dep.
    rewrite type_at_suffix, skip_prefix, length_app in dep.
    apply weakened_name_in_suffix with (A := tyat Γ j).
    + apply tyat_scoped. exact (checked_context_scope Σ checked _ tail).
    + exact dep.
  - intros i used. apply in_seq in used as [lower upper].
    set (j := i - length prefix).
    assert (index : i = length prefix + j) by (unfold j; lia).
    change (derivable Σ (j_tm Γ (var j)
      (sub_ty (drop_prefix (length prefix)) (tyat (prefix ++ Γ) i)))).
    rewrite index, type_at_suffix, skip_prefix, prefix_retraction_type.
    assert (found : nth_error Γ j <> None).
    { apply nth_error_Some. unfold j. lia. }
    destruct (nth_error Γ j) as [B|] eqn:at_j; [|contradiction].
    unfold tyat. rewrite at_j. exact (variable_derivable Σ Γ j B tail at_j).
Qed.

Theorem strengthen_weakened_term Σ prefix Γ t A :
  definitions_ok Σ ->
  derivable Σ (j_tm (prefix ++ Γ) (wk (length prefix) t) (wk_ty (length prefix) A)) ->
  derivable Σ (j_tm Γ t A).
Proof.
  intros checked typed.
  pose proof (term_context Σ _ _ _ typed) as formed.
  pose proof (suffix_substitution Σ prefix Γ checked formed) as suffix.
  pose proof (Logic.proj2 (supported_type_and_term_substitution Σ checked) _ _ _ typed)
    as substitute.
  change (forall Δ W f, supported_substitution Σ (prefix ++ Γ) Δ W f ->
    List.incl (endpoint_support (prefix ++ Γ) (wk_ty (length prefix) A)
      (wk (length prefix) t)) W ->
    derivable Σ (j_tm Δ (sub f (wk (length prefix) t))
      (sub_ty f (wk_ty (length prefix) A)))) in substitute.
  specialize (substitute Γ _ _ suffix).
  rewrite prefix_retraction_term, prefix_retraction_type in substitute.
  apply substitute. intros i occurs.
  pose proof (Logic.proj2 (checked_term_scope Σ checked _ _ _ typed)) as [term_scope type_scope].
  rewrite length_app in term_scope, type_scope.
  apply wk_tm_scope_iff in term_scope.
  apply wk_ty_scope_iff in type_scope.
  assert (bound : length prefix <= length (prefix ++ Γ)) by (rewrite length_app; lia).
  pose proof (endpoint_support_weakening (prefix ++ Γ) (length prefix) A t i bound)
    as support.
  rewrite skip_prefix in support.
  apply (Logic.proj1 (support type_scope term_scope)) in occurs.
  apply in_map_iff in occurs as (j & <- & used).
  apply in_seq. split; [lia|].
  unfold endpoint_support in used. apply in_app_or in used as [used|used].
  - pose proof (ty_name_bound _ _ _ used). lia.
  - pose proof (tm_name_bound _ _ _ used). lia.
Qed.
