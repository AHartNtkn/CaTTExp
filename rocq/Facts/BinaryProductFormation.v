(* Thm 6(6). Formation of the binary product symbols and their applications. *)
From CaTTExp.Kernel Require Import Judgments Scope.
From CaTTExp.Facts Require Import BinaryPostcompositionTyping CommaObjectFormation
  CompleteSubstitution ContractionReflexivityTyping EqualityTelescopeFormation
  FiniteSubstitution NullaryProductFormation ObjectArrowTyping ProductComparisonTyping ProductMixFormation
  ResidualFormation RuleResultScope SubstitutionJudgment TensorFormation TypedRenaming TypingScope.
Import ListNotations.

Section Formation.
Context (Σ : list opaque) (checked : definitions_ok Σ).
Local Abbreviation holds := (derivable Σ).
Local Abbreviation v := var.

Local Lemma binary_parameter_context : holds (j_ctx [star; star]).
Proof.
  do 2 (apply reflexivity_context_extend; eapply derive; [apply r_star|constructor; [|constructor]]).
  eapply derive; [apply r_empty|constructor].
Qed.

Local Lemma first_parameter_typed : holds (j_tm [star; star] (v 0) star).
Proof. exact (variable_derivable Σ [star;star] 0 star binary_parameter_context eq_refl). Qed.

Local Lemma second_parameter_typed : holds (j_tm [star; star] (v 1) star).
Proof. exact (variable_derivable Σ [star;star] 1 star binary_parameter_context eq_refl). Qed.

Local Lemma binary_parameter_swap : holds (j_sub [star;star] [v 1;v 0] [star;star]).
Proof.
  apply substitution_iff. split; [apply binary_parameter_context|].
  apply arguments_ext_iff. split; [|exact second_parameter_typed].
  apply arguments_ext_iff. split; [|exact first_parameter_typed].
  apply arguments_empty_iff. exact binary_parameter_context.
Qed.

Local Lemma binary_lowering A :
  scoped_ty 2 A -> lower_ty 2 A = A[^ [v 1;v 0]].
Proof.
  intros scope. unfold lower_ty. rewrite ren_ty_as_sub.
  apply (sub_ty_agree A 2); [exact scope|].
  intros [|[|i]] bound; [reflexivity|reflexivity|lia].
Qed.

Local Lemma binary_lowering_formation A :
  holds (j_ty [star;star] A) -> holds (j_ty [star;star] (lower_ty 2 A)).
Proof.
  intros formed.
  rewrite binary_lowering by exact (Logic.proj2 (checked_type_scope Σ checked _ _ formed)).
  exact (substitute_complete_type Σ checked _ _ _ _ binary_parameter_swap formed).
Qed.

Local Lemma binary_lowering_cancel A :
  scoped_ty 2 A -> (lower_ty 2 A)[^ [v 1;v 0]] = A.
Proof.
  intros scope. rewrite binary_lowering by exact scope.
  rewrite finite_ty_comp by exact scope.
  exact (finite_ty_identity 2 A scope).
Qed.

Local Lemma binary_inverse_formed :
  holds (j_ty [star;star] (Inv1 (gen (mix_sg (v 0) (v 1)) 0) (times (v 0) (v 1)))).
Proof.
  apply equality_type_formation_at_last_gap.
  - eapply derive; [apply r_star|now constructor; [apply binary_parameter_context|constructor]].
  - exact (product_mix_object_typed Σ _ _ _ checked first_parameter_typed second_parameter_typed).
  - exact (times_typed Σ _ _ _ checked first_parameter_typed second_parameter_typed).
Qed.

Theorem binary_product_first_symbol_formation :
  holds (j_ctx (fst (kernel_symbol 2))) /\
  holds (j_ty (fst (kernel_symbol 2)) (snd (kernel_symbol 2))).
Proof.
  split; [exact binary_parameter_context|].
  exact (binary_lowering_formation _ binary_inverse_formed).
Qed.

Local Lemma binary_inverse_typed :
  holds (j_tm [star;star] (op 2 [v 1;v 0])
    (Inv1 (gen (mix_sg (v 0) (v 1)) 0) (times (v 0) (v 1)))).
Proof.
  pose proof (Logic.proj2 (checked_type_scope Σ checked _ _ binary_inverse_formed)) as scope.
  rewrite <- (binary_lowering_cancel _ scope) at 1.
  apply (derive Σ _ [j_sub [star;star] [v 1;v 0] [star;star]]).
  - apply r_tm. cbn [rule_tm]. rewrite symbol_check_equation. reflexivity.
  - now constructor; [exact binary_parameter_swap|constructor].
Qed.

Local Lemma binary_comparison_formed :
  holds (j_ty [star;star] (snd (prod1 (v 0) (v 1) (op 2 [v 1;v 0])))).
Proof.
  set (A := v 0). set (B := v 1).
  set (P := gen (mix_sg A B) 0). set (T := tensor A B). set (AB := times A B).
  pose proof (product_mix_object_typed Σ _ _ _ checked first_parameter_typed second_parameter_typed) as P_typed.
  pose proof (tensor_typed Σ _ _ _ checked first_parameter_typed second_parameter_typed) as T_typed.
  pose proof (times_typed Σ _ _ _ checked first_parameter_typed second_parameter_typed) as AB_typed.
  pose proof (product_mix_generator_typed Σ _ _ _ checked first_parameter_typed second_parameter_typed) as mix_typed.
  pose proof (tensor_generator_typed Σ _ _ _ checked first_parameter_typed second_parameter_typed) as tensor_map_typed.
  pose proof (object_arrow_typed Σ _ _ _ _ P_typed AB_typed binary_inverse_typed) as inv_map_typed.
  pose proof (can_typed Σ _ _ _ checked first_parameter_typed second_parameter_typed) as comparison_map_typed.
  change (holds (j_ty [star;star] (eqT (maps [A;B] AB)
    (term (postc (map_cel [A;B] P (gen (mix_sg A B) 1)) AB (cong_T star P AB (op 2 [B;A]))))
    (term (postc (map_cel [A;B] T (gen (tensor_sg A B) 1)) AB (can A B)))))).
  apply equality_type_formation_at_last_gap.
  - apply maps_formation_iff. split; [exact binary_parameter_context|].
    split; [exact AB_typed|].
    constructor; [exact first_parameter_typed|].
    constructor; [exact second_parameter_typed|constructor].
  - exact (binary_postcomposition_typed Σ _ _ _ _ _ _ _ checked
      first_parameter_typed second_parameter_typed P_typed AB_typed mix_typed inv_map_typed).
  - exact (binary_postcomposition_typed Σ _ _ _ _ _ _ _ checked
      first_parameter_typed second_parameter_typed T_typed AB_typed tensor_map_typed comparison_map_typed).
Qed.

Theorem binary_product_second_symbol_formation :
  holds (j_ctx (fst (kernel_symbol 3))) /\
  holds (j_ty (fst (kernel_symbol 3)) (snd (kernel_symbol 3))).
Proof.
  split; [exact binary_parameter_context|].
  exact (binary_lowering_formation _ binary_comparison_formed).
Qed.

Theorem binary_product_symbols_formation h :
  2 <= h < 4 -> holds (j_ctx (fst (kernel_symbol h))) /\
  holds (j_ty (fst (kernel_symbol h)) (snd (kernel_symbol h))).
Proof.
  intros range. assert (which : h = 2 \/ h = 3) by lia.
  destruct which as [-> | ->]; [exact binary_product_first_symbol_formation|exact binary_product_second_symbol_formation].
Qed.

Theorem binary_product_rule_formation Γ h s A ps :
  2 <= h < 4 -> rule_tm Σ Γ (op h s) = Some (ps, A) ->
  Forall holds ps -> holds (j_ty Γ A).
Proof.
  intros range row premises. cbn [rule_tm] in row.
  assert (builtin : h <? symbol_count = true) by (apply Nat.ltb_lt; unfold symbol_count; lia).
  rewrite symbol_check_equation, builtin in row.
  pose proof (Logic.proj2 (binary_product_symbols_formation h range)) as formed.
  destruct (kernel_symbol h) as [D B]. cbn [fst snd] in formed.
  injection row as <- <-.
  exact (substitute_complete_type Σ checked D Γ s B (Forall_inv premises) formed).
Qed.

Theorem product_symbols_formation h :
  h < 4 -> holds (j_ctx (fst (kernel_symbol h))) /\
  holds (j_ty (fst (kernel_symbol h)) (snd (kernel_symbol h))).
Proof.
  intros range. destruct (Nat.lt_ge_cases h 2) as [nullary|binary].
  - exact (nullary_product_symbols_formation Σ h nullary).
  - exact (binary_product_symbols_formation h (conj binary range)).
Qed.

Theorem product_rule_formation Γ h s A ps :
  h < 4 -> rule_tm Σ Γ (op h s) = Some (ps, A) ->
  Forall holds ps -> holds (j_ty Γ A).
Proof.
  intros range row premises. destruct (Nat.lt_ge_cases h 2) as [nullary|binary].
  - exact (nullary_product_rule_formation Σ Γ h s A ps nullary row premises).
  - exact (binary_product_rule_formation Γ h s A ps (conj binary range) row premises).
Qed.
End Formation.
