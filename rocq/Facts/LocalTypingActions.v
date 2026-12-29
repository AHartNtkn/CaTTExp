(* Structural, coherence and operation typing under ambient renaming and substitution. *)
From CaTTExp.Kernel Require Import Scope.
From CaTTExp.Facts Require Import ConeSubstitution FiniteSubstitution RenamingInduction RenamingSyntax
  RuleResultScope SubstitutionJudgment SymbolScope TypedRenaming TypingScope.

Lemma rename_star_row Σ Γ Δ ρ : typed_renaming Σ Γ Δ ρ ->
  derivable Σ (j_ty Δ (ren_ty ρ star)).
Proof.
  intros typed. eapply derive; [apply r_star|].
  constructor; [exact (typed_renaming_target _ _ _ _ typed) | constructor].
Qed.

Lemma rename_maps_row Σ Γ Δ ρ Xs Z : typed_renaming Σ Γ Δ ρ ->
  Forall (fun X => derivable Σ (j_tm Δ (ren ρ X) star)) (Z :: Xs) ->
  derivable Σ (j_ty Δ (ren_ty ρ (maps Xs Z))).
Proof.
  intros typed parts. eapply derive; [apply r_maps|]. constructor.
  - exact (typed_renaming_target _ _ _ _ typed).
  - change (Forall (derivable Σ) (map (fun X => j_tm Δ X star) (map (ren ρ) (Z :: Xs)))).
    now rewrite map_map, Forall_map.
Qed.

Lemma substitute_cell_row Σ Δ f k g A t u :
  derivable Σ (j_ty Δ (sub_ty f A)) ->
  derivable Σ (j_tm Δ (sub f t) (sub_ty f A)) ->
  derivable Σ (j_tm Δ (sub f u) (sub_ty f A)) ->
  side_holds (s_gap k g A) ->
  derivable Σ (j_ty Δ (sub_ty f (cell k g A t u))).
Proof.
  intros base first second gap.
  eapply derive; [apply r_cell|].
  repeat (apply Forall_cons; [assumption|]).
  apply Forall_cons; [|constructor].
  eapply derive; [apply r_side, substitute_gap, gap|constructor].
Qed.

Lemma substitute_arguments_extend_row Σ Δ f s E t A :
  length s = length E ->
  derivable Σ (j_args Δ (sub_args f s) (sub_ctx f E)) ->
  derivable Σ (j_tm Δ (sub f t) (sub_ty f (A[^ s]))) ->
  derivable Σ (j_args Δ (sub_args f (t :: s)) (sub_ctx f (A :: E))).
Proof.
  intros size tail head. apply arguments_ext_iff. split; [exact tail|].
  rewrite subst_instantiated_type, size in head. exact head.
Qed.

Lemma rename_cell_row Σ Δ ρ k g A t u :
  derivable Σ (j_ty Δ (ren_ty ρ A)) ->
  derivable Σ (j_tm Δ (ren ρ t) (ren_ty ρ A)) ->
  derivable Σ (j_tm Δ (ren ρ u) (ren_ty ρ A)) ->
  side_holds (s_gap k g A) ->
  derivable Σ (j_ty Δ (ren_ty ρ (cell k g A t u))).
Proof. rewrite !ren_ty_as_sub, !ren_tm_as_sub. apply substitute_cell_row. Qed.

Lemma rename_arguments_empty_row Σ Γ Δ ρ : typed_renaming Σ Γ Δ ρ ->
  derivable Σ (j_args Δ (ren_args ρ []) (ren_prefix ρ [])).
Proof.
  intros typed. apply arguments_empty_iff. exact (typed_renaming_target _ _ _ _ typed).
Qed.

Lemma rename_arguments_extend_row Σ Δ ρ s E t A :
  length s = length E ->
  derivable Σ (j_args Δ (ren_args ρ s) (ren_prefix ρ E)) ->
  derivable Σ (j_tm Δ (ren ρ t) (ren_ty ρ (A[^ s]))) ->
  derivable Σ (j_args Δ (ren_args ρ (t :: s)) (ren_prefix ρ (A :: E))).
Proof.
  unfold ren_prefix. rewrite !ren_args_as_sub_args, !ren_tm_as_sub, !ren_ty_as_sub.
  apply substitute_arguments_extend_row.
Qed.

Lemma rename_substitution_row Σ Δ ρ s E : scoped_ctx 0 E ->
  derivable Σ (j_ctx E) ->
  derivable Σ (j_args Δ (ren_args ρ s) (ren_prefix ρ E)) ->
  derivable Σ (j_sub Δ (ren_args ρ s) E).
Proof.
  intros scope target args. rewrite ren_prefix_closed in args by assumption.
  now apply substitution_iff.
Qed.

Local Lemma symbol_scope Σ h Θ A : definitions_ok Σ -> symbol Σ h = Some (Θ, A) ->
  scoped_ty (length Θ) A.
Proof.
  intros defined row. unfold symbol in row.
  destruct (h <? symbol_count) eqn:primitive.
  - apply Nat.ltb_lt in primitive. injection row as stored.
    pose proof (kernel_symbols_scoped h primitive) as scope. now rewrite stored in scope.
  - destruct (nth_error Σ (h - symbol_count)) as [o|] eqn:found; [|discriminate].
    injection row as <- <-.
    pose proof (definitions_ok_scoped_registry scoped_registry_term_results Σ defined) as scope.
    unfold scoped_opaque_registry in scope. rewrite Forall_forall in scope.
    apply scope. now apply nth_error_In in found.
Qed.

Local Lemma substitute_instantiated_closed_type f s A :
  scoped_ty (length s) A -> sub_ty f (A[^ s]) = A[^ sub_args f s].
Proof. intros scope. now rewrite subst_instantiated_type, substitute_protected_type. Qed.

Lemma substitute_coherence_row Σ Δ f Θ A s : definitions_ok Σ ->
  derivable Σ (j_ty Θ A) -> derivable Σ (j_side (s_coherent Θ A)) ->
  derivable Σ (j_sub Δ (sub_args f s) Θ) ->
  derivable Σ (j_tm Δ (sub f (coh Θ A s)) (sub_ty f (A[^ s]))).
Proof.
  intros checked formed side args.
  assert (length s = length Θ).
  { pose proof (substitution_length _ _ _ _ args) as width.
    unfold sub_args in width. now rewrite length_map in width. }
  rewrite substitute_instantiated_closed_type by
    (rewrite H; exact (Logic.proj2 (checked_type_scope Σ checked Θ A formed))).
  eapply derive; [apply r_tm; reflexivity|now repeat constructor].
Qed.

Lemma substitute_operation_row Σ Δ f h Θ A s : definitions_ok Σ ->
  symbol Σ h = Some (Θ, A) -> derivable Σ (j_sub Δ (sub_args f s) Θ) ->
  derivable Σ (j_tm Δ (sub f (op h s)) (sub_ty f (A[^ s]))).
Proof.
  intros checked lookup args.
  assert (length s = length Θ).
  { pose proof (substitution_length _ _ _ _ args) as width.
    unfold sub_args in width. now rewrite length_map in width. }
  rewrite substitute_instantiated_closed_type by
    (rewrite H; exact (symbol_scope _ _ _ _ checked lookup)).
  eapply derive; [apply r_tm; cbn [sub tr_tm rule_tm]; now rewrite lookup|now repeat constructor].
Qed.

Lemma rename_coherence_row Σ Δ ρ Θ A s : definitions_ok Σ ->
  derivable Σ (j_ty Θ A) -> derivable Σ (j_side (s_coherent Θ A)) ->
  derivable Σ (j_sub Δ (ren_args ρ s) Θ) ->
  derivable Σ (j_tm Δ (ren ρ (coh Θ A s)) (ren_ty ρ (A[^ s]))).
Proof.
  rewrite ren_args_as_sub_args, ren_tm_as_sub, ren_ty_as_sub. apply substitute_coherence_row.
Qed.

Lemma rename_operation_row Σ Δ ρ h Θ A s : definitions_ok Σ ->
  symbol Σ h = Some (Θ, A) -> derivable Σ (j_sub Δ (ren_args ρ s) Θ) ->
  derivable Σ (j_tm Δ (ren ρ (op h s)) (ren_ty ρ (A[^ s]))).
Proof.
  rewrite ren_args_as_sub_args, ren_tm_as_sub, ren_ty_as_sub. apply substitute_operation_row.
Qed.
