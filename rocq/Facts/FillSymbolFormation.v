(* Thm 6(6). Formation of the fill symbols and of their applications. *)
From CaTTExp.Kernel Require Import Judgments Scope.
From CaTTExp.Facts Require Import ContractionReflexivityTyping
  EqualityTelescopeFormation FillPremiseFormation FillPremiseSubstitution ObjectArrowTyping
  RenamingSyntax ResidualFormation RuleResultScope SymbolApplicationFormation TypedRenaming TypedSubstitutionLaws.
Import ListNotations.
Local Abbreviation v := var.

Local Definition fill_parameters := [maps [v 1] (v 0);star;star].
Local Definition fill_parameters_with_object := fill_inverse_object (v 2) (v 1) (v 0) :: fill_parameters.
Local Definition fill_arity :=
  fill_inverse_comparison (v 3) (v 2) (v 1) (v 0) :: fill_parameters_with_object.

Local Lemma fill_symbol_arities_agree : fst (kernel_symbol 6) = fst (kernel_symbol 7).
Proof. reflexivity. Qed.

Section Formation.
Context (Σ : list opaque) (registry : definitions_ok Σ).
Local Abbreviation holds := (derivable Σ).
Local Lemma fill_arity_shape : fst (kernel_symbol 6) = fill_arity.
Proof.
  change ([lower_ty 4 (fill_inverse_comparison (v 0) (v 1) (v 2) (v 3));
    lower_ty 3 (fill_inverse_object (v 0) (v 1) (v 2));maps [v 1] (v 0);star;star] = fill_arity).
  unfold lower_ty. rewrite !ren_ty_as_sub.
  now rewrite fill_inverse_comparison_substitution, fill_inverse_object_substitution.
Qed.

Local Lemma fill_two_objects : holds (j_ctx [star;star]).
Proof.
  do 2 (apply reflexivity_context_extend; eapply derive; [apply r_star|constructor; [|constructor]]).
  eapply derive; [apply r_empty|constructor].
Qed.

Local Lemma fill_parameters_formed : holds (j_ctx fill_parameters).
Proof.
  apply reflexivity_context_extend, maps_formation_iff.
  split; [exact fill_two_objects|]. split.
  - exact (variable_derivable Σ _ 0 star fill_two_objects eq_refl).
  - constructor; [exact (variable_derivable Σ _ 1 star fill_two_objects eq_refl)|constructor].
Qed.

Local Lemma fill_inverse_object_formed : holds (j_ctx fill_parameters_with_object).
Proof.
  pose proof (variable_derivable Σ _ 2 star fill_parameters_formed eq_refl) as X_typed.
  pose proof (variable_derivable Σ _ 1 star fill_parameters_formed eq_refl) as Y_typed.
  pose proof (variable_derivable Σ _ 0 (maps [v 1] (v 0)) fill_parameters_formed eq_refl) as a_typed.
  destruct (fill_premise_formed Σ registry _ _ _ _
    X_typed Y_typed a_typed) as (source & target & _).
  apply reflexivity_context_extend, equality_type_formation_at_last_gap.
  - eapply derive; [apply r_star|now constructor; [exact fill_parameters_formed|constructor]].
  - exact source.
  - exact target.
Qed.

Theorem fill_arity_formed : holds (j_ctx (fst (kernel_symbol 6))).
Proof.
  rewrite fill_arity_shape.
  pose proof (variable_derivable Σ _ 3 star fill_inverse_object_formed eq_refl) as X_typed.
  pose proof (variable_derivable Σ _ 2 star fill_inverse_object_formed eq_refl) as Y_typed.
  pose proof (variable_derivable Σ _ 1 (maps [v 1] (v 0)) fill_inverse_object_formed eq_refl) as a_typed.
  pose proof (variable_derivable Σ _ 0 (fill_inverse_object (v 2) (v 1) (v 0))
    fill_inverse_object_formed eq_refl) as c_typed.
  unfold wk_ty in c_typed. rewrite ren_ty_as_sub, fill_inverse_object_substitution in c_typed.
  destruct (fill_premise_formed Σ registry _ _ _ _
    X_typed Y_typed a_typed) as (source & target & inclusion).
  apply reflexivity_context_extend, equality_type_formation_at_last_gap.
  - apply maps_formation_iff. split; [exact fill_inverse_object_formed|].
    split; [exact target|now constructor].
  - exact (object_arrow_typed Σ _ _ _ _ source target c_typed).
  - exact inclusion.
Qed.

Local Lemma fill_symbol_parameters_typed :
  let Γ := fst (kernel_symbol 6) in
  holds (j_tm Γ (v 4) star) /\ holds (j_tm Γ (v 3) star) /\
  holds (j_tm Γ (v 2) (maps [v 4] (v 3))).
Proof.
  cbn zeta. pose proof fill_arity_formed as context.
  rewrite fill_arity_shape in context |- *.
  split; [exact (variable_derivable Σ _ 4 star context eq_refl)|].
  split; [exact (variable_derivable Σ _ 3 star context eq_refl)|].
  exact (variable_derivable Σ _ 2 (maps [v 1] (v 0)) context eq_refl).
Qed.

Local Lemma fill_first_result_shape : snd (kernel_symbol 6) = Inv1 (v 4) (v 3).
Proof. reflexivity. Qed.

Local Lemma fill_second_result_shape :
  snd (kernel_symbol 7) = Inv2 (v 4) (v 3) (v 2) (op 6 (ids 5)).
Proof. reflexivity. Qed.

Local Lemma fill_first_result_formed :
  holds (j_ty (fst (kernel_symbol 6)) (snd (kernel_symbol 6))).
Proof.
  destruct fill_symbol_parameters_typed as (X_typed & Y_typed & _).
  rewrite fill_first_result_shape. apply equality_type_formation_at_last_gap; try assumption.
  eapply derive; [apply r_star|now constructor; [exact fill_arity_formed|constructor]].
Qed.

Theorem fill_first_symbol_formation :
  holds (j_ctx (fst (kernel_symbol 6))) /\ holds (j_ty (fst (kernel_symbol 6)) (snd (kernel_symbol 6))).
Proof. exact (conj fill_arity_formed fill_first_result_formed). Qed.

Local Definition symbol_context := fst (kernel_symbol 6).

Local Lemma fill_inverse_typed : holds (j_tm symbol_context (op 6 (ids 5)) (Inv1 (v 4) (v 3))).
Proof.
  pose proof (typed_substitution_identity Σ registry _ fill_arity_formed) as identity.
  change (holds (j_sub symbol_context (ids 5) symbol_context)) in identity.
  pose proof (typed_ty_identity Σ registry _ _ fill_first_result_formed) as instance.
  change ((snd (kernel_symbol 6))[^ ids 5] = snd (kernel_symbol 6)) in instance.
  assert (application : holds (j_tm symbol_context (op 6 (ids 5)) ((snd (kernel_symbol 6))[^ ids 5]))).
  { apply (derive Σ _ [j_sub symbol_context (ids 5) symbol_context]).
    - apply r_tm. cbn [rule_tm]. rewrite symbol_check_equation. reflexivity.
    - now constructor. }
  now rewrite instance, fill_first_result_shape in application.
Qed.

Theorem fill_second_symbol_formation :
  holds (j_ctx (fst (kernel_symbol 7))) /\ holds (j_ty (fst (kernel_symbol 7)) (snd (kernel_symbol 7))).
Proof.
  rewrite <- fill_symbol_arities_agree. split; [exact fill_arity_formed|].
  destruct fill_symbol_parameters_typed as (X_typed & Y_typed & a_typed).
  rewrite fill_second_result_shape.
  apply equality_type_formation_at_last_gap.
  - apply maps_formation_iff. split; [exact fill_arity_formed|].
    split; [exact Y_typed|now constructor].
  - exact (object_arrow_typed Σ _ _ _ _ X_typed Y_typed fill_inverse_typed).
  - exact a_typed.
Qed.

Theorem fill_symbols_formation h :
  6 <= h < 8 -> holds (j_ctx (fst (kernel_symbol h))) /\
  holds (j_ty (fst (kernel_symbol h)) (snd (kernel_symbol h))).
Proof.
  intros range. assert (which : h = 6 \/ h = 7) by lia.
  destruct which as [-> | ->]; [exact fill_first_symbol_formation|exact fill_second_symbol_formation].
Qed.

Theorem fill_rule_formation Γ h s A ps :
  6 <= h < 8 -> rule_tm Σ Γ (op h s) = Some (ps, A) ->
  Forall holds ps -> holds (j_ty Γ A).
Proof.
  intros range row premises.
  apply (kernel_symbol_rule_formation_from_type Σ Γ h s A ps registry); try assumption.
  - unfold symbol_count. lia.
  - exact (Logic.proj2 (fill_symbols_formation h range)).
Qed.
End Formation.
