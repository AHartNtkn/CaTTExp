(* Extract an endpoint from its declaration and transport it in the
   original declaration's suffix. *)
From CaTTExp.Kernel Require Import CompactContext PastingDeclarations Rules Scope.
From CaTTExp.Facts Require Import
  ContractionImageTyping ContractionJoining ContractionRank ContractionReflexivityTyping
  ContractionTypedAgreement ContractionTypedSupport LocalTypingActions PlacesAmbientPlacement Presupposition
  RenamingInduction RenamingSyntax Substitution SubstitutionInduction SupportedSubstitution
  SupportedSubstitutionRows SupportedSignatureContractions TypingScope.

Local Lemma sub_tm_shift f k t :
  sub f (wk k t) = sub (fun i => f (k + i)) t.
Proof.
  unfold wk. rewrite ren_tm_as_sub. apply sub_tm_comp. reflexivity.
Qed.

Theorem declaration_endpoint_action_from_supported_substitution Σ D :
  definitions_ok Σ ->
  (forall Δ B, derivable Σ (j_ty Δ B) -> supported_substitution_preserves_at Σ (j_ty Δ B)) ->
  (forall Δ t B, derivable Σ (j_tm Δ t B) -> supported_substitution_preserves_at Σ (j_tm Δ t B)) ->
  declaration_endpoint_action Σ D.
Proof.
  intros checked transport_type transport_term Γ f c g A l r t formed target declaration ends assignment.
  unfold tyat in declaration.
  destruct (nth_error D c) as [[|Xs Z|[|] h B a b]|] eqn:found; try discriminate.
  change (cell Eq h (wk_ty (S c) B) (wk (S c) a) (wk (S c) b) =
    cell Eq g A l r) in declaration.
  injection declaration as <- <- <- <-.
  set (Δ := skipn (S c) D).
  pose proof (typed_declaration_suffix Σ D c _ formed found) as typed.
  change (derivable Σ (j_ty Δ (cell Eq h B a b))) in typed.
  destruct (ContractionReflexivityTyping.reflexivity_cell_premises _ _ _ _ _ _ _ typed)
    as (base & left & right & gap).
  pose proof (type_context Σ Δ B base) as suffix.
  pose proof (Logic.proj2 (checked_type_scope Σ checked Δ B base)) as base_scope.
  assert (bound : S c <= length D) by (apply Nat.le_succ_l, nth_error_Some; congruence).
  assert (endpoint : forall v,
    derivable Σ (j_tm Δ v B) ->
    (forall i, In i (endpoint_support D (wk_ty (S c) B) (wk (S c) v)) ->
      derivable Σ (j_tm Γ (f i) (sub_ty f (tyat D i)))) ->
    derivable Σ (j_ty Γ (cell Eq h (sub_ty f (wk_ty (S c) B))
      (sub f (wk (S c) v)) (sub f (wk (S c) v))))).
  { intros v term images.
    destruct (checked_term_scope Σ checked Δ v B term) as [_ [term_scope _]].
    set (W := endpoint_support Δ B v).
    set (f' := fun i => f (S c + i)).
    assert (typed_images : supported_substitution Σ Δ Γ W f').
    { constructor; try assumption.
      - intros i used. apply in_app_or in used as [used|used].
        + exact (ty_name_bound _ _ _ used).
        + exact (tm_name_bound _ _ _ used).
      - exact (formed_derivation_support Σ (j_tm Δ v B) checked term).
      - intros i used. unfold f'.
        assert (lifted : In (S c + i) (endpoint_support D (wk_ty (S c) B) (wk (S c) v))).
        { apply (Logic.proj2 (ContractionTypedSupport.endpoint_support_weakening
            D (S c) B v (S c + i) bound base_scope term_scope)).
          now apply in_map. }
        pose proof (images _ lifted) as image.
        rewrite type_at_suffix, SubstitutionInduction.sub_ty_shift in image.
        exact image. }
    rewrite SubstitutionInduction.sub_ty_shift, !sub_tm_shift. fold f'.
    pose proof (transport_type _ _ base Γ W f' typed_images) as mapped_base.
    pose proof (transport_term _ _ _ term Γ W f' typed_images (fun i used => used)) as mapped_term.
    apply (substitute_cell_row Σ Γ f' Eq h B v v); try assumption.
    apply mapped_base. intros i used. apply in_or_app. now left. }
  destruct ends as [-> | ->]; now apply endpoint.
Qed.

Local Lemma original_equality_gap Σ D c g A l r :
  derivable Σ (j_ctx D) ->
  tyat D c = cell Eq g A l r ->
  side_holds (s_gap Eq g A).
Proof.
  intros formed declaration. unfold tyat in declaration.
  destruct (nth_error D c) as [[|Xs Z|[|] h B a b]|] eqn:found; try discriminate.
  change (cell Eq h (wk_ty (S c) B) (wk (S c) a) (wk (S c) b) =
    cell Eq g A l r) in declaration.
  injection declaration as <- <- <- <-.
  pose proof (typed_declaration_suffix Σ D c _ formed found) as typed.
  destruct (reflexivity_cell_premises _ _ _ _ _ _ _ typed) as (_ & _ & _ & gap).
  unfold wk_ty. now apply rename_gap.
Qed.

Lemma declaration_endpoint_action_for_object_variables Σ D :
  (forall c g A l r t, tyat D c = cell Eq g A l r -> (t = l \/ t = r) ->
    A = star /\ exists i, t = var i) ->
  declaration_endpoint_action Σ D.
Proof.
  intros objects Γ f c g A l r t formed target declaration ends images.
  destruct (objects c g A l r t declaration ends) as [-> [i ->]].
  destruct (original_equality_variable_endpoints Σ D c g star l r formed declaration)
    as [left right].
  assert (at_i : i < length D /\ tyat D i = star).
  { destruct ends as [same|same]; symmetry in same; [exact (left i same)|exact (right i same)]. }
  destruct at_i as [bound type_i].
  assert (used : In i (endpoint_support D star (var i))).
  { apply in_or_app. right. now apply endpoint_variable_name. }
  pose proof (images i used) as image.
  rewrite type_i in image.
  apply (substitute_cell_row Σ Γ f Eq g star (var i) (var i)); try exact image.
  - eapply derive; [apply r_star|now constructor].
  - exact (original_equality_gap Σ D c g star l r formed declaration).
Qed.

Corollary contraction_pasting_substitution_for_object_variables Σ D st T :
  definitions_ok Σ -> derivable Σ (j_ctx D) ->
  (forall c g A l r t, tyat D c = cell Eq g A l r -> (t = l \/ t = r) ->
    A = star /\ exists i, t = var i) ->
  contracts D st -> planar (now D st) T -> Permutation (tree_vars T) (rest st) ->
  let names := rev (tree_declarations T) in
  derivable Σ (j_sub (compact_context D st names) (compact_arguments D st names) D).
Proof.
  intros checked formed objects.
  apply (contraction_pasting_substitution_from_endpoint_action Σ D st T checked formed).
  now apply declaration_endpoint_action_for_object_variables.
Qed.

Corollary contraction_pasting_substitution_from_ambient_transport
    (slices : aligned_slice_ambient_transport) Σ D st T :
  definitions_ok Σ -> supported_naturality_with_missing_names Σ ->
  derivable Σ (j_ctx D) ->
  contracts D st -> planar (now D st) T -> Permutation (tree_vars T) (rest st) ->
  let names := rev (tree_declarations T) in
  derivable Σ (j_sub (compact_context D st names) (compact_arguments D st names) D).
Proof.
  intros checked naturality formed.
  destruct (supported_type_and_term_substitution slices Σ checked naturality)
    as [transport_type transport_term].
  apply (contraction_pasting_substitution_from_endpoint_action Σ D st T checked formed).
  exact (declaration_endpoint_action_from_supported_substitution Σ D checked transport_type transport_term).
Qed.
