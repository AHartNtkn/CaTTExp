(* Scope of derivable context, type, term, argument-list, and substitution judgments. *)
From CaTTExp.Kernel Require Import Rules Scope.
From CaTTExp.Facts Require Import ArrowResultScope ContractionPointScope MorphismScope
  MorphismComponentScope PartSourceScope ResidualResultScope RuleResultScope RuleScope
  SelfPullSubstitution SymbolScope.
Import ListNotations.

Local Lemma checked_identity_components : identity_component_scope.
Proof. exact (identity_component_scope_from_sources ordinary_component_sources_scoped self_pull_scope). Qed.

Local Lemma checked_morphism_components : morphism_component_scope.
Proof.
  apply morphism_component_scope_from_sources; [exact ordinary_component_sources_scoped|].
  intros n E X p E_scope X_scope p_scope.
  exact (Logic.proj1 (self_pull_scope n E X p E_scope X_scope p_scope)).
Qed.

Theorem scoped_registry_term_results Σ : scoped_opaque_registry Σ -> term_result_scope Σ.
Proof.
  intros registry Γ t.
  destruct t as [x|Θ A s|h s|E C p e|E C p|b g A x y t s s' l r|P i|P s i|Xs Ys Z bs p q r i|lf X Z Ws t i].
  - apply variable_result_scope.
  - apply coherence_result_scope.
  - apply operation_result_scope; [exact kernel_symbols_scoped|exact registry].
  - apply contraction_result_scope.
  - apply contraction_beta_result_scope.
    destruct (motive_tel E) as [lf g A u|P s|P s|Xs Ys A bs p' q r|lf A B Ws t].
    + intros K row _ _. exact (equality_point_scope Γ lf g A u K row).
    + intros K row _ _. exact (lift_point_scope Γ P s K row).
    + exact (morphism_point_scope checked_identity_components Σ Γ P s).
    + intros K row _ _. exact (arrow_point_scope Γ Xs Ys A bs p' q r K row).
    + intros K row _ _. exact (residual_point_scope Γ lf A B Ws t K row).
  - apply inverse_result_scope.
  - apply generator_result_scope.
  - apply (lift_result_scope checked_identity_components checked_morphism_components).
  - apply arrow_result_scope.
  - apply residual_result_scope.
Qed.

Theorem checked_registry_term_results Σ : definitions_ok Σ -> term_result_scope Σ.
Proof.
  intros defined. apply scoped_registry_term_results.
  exact (definitions_ok_scoped_registry scoped_registry_term_results Σ defined).
Qed.

Theorem checked_symbol_scope Σ h Δ A :
  definitions_ok Σ -> symbol Σ h = Some (Δ, A) -> scoped_ty (length Δ) A.
Proof.
  intros checked found.
  apply (symbol_result_scope Σ h Δ A kernel_symbols_scoped); [|exact found].
  exact (definitions_ok_scoped_registry scoped_registry_term_results Σ checked).
Qed.

Section CheckedRegistry.
Context (Σ : list opaque) (defined : definitions_ok Σ).

Theorem checked_context_scope Γ :
  derivable Σ (j_ctx Γ) -> scoped_ctx 0 Γ.
Proof. exact (derivable_context_scope Σ (checked_registry_term_results Σ defined) Γ). Qed.

Theorem checked_type_scope Γ A :
  derivable Σ (j_ty Γ A) -> scoped_ctx 0 Γ /\ scoped_ty (length Γ) A.
Proof. exact (derivable_type_scope Σ (checked_registry_term_results Σ defined) Γ A). Qed.

Theorem checked_term_scope Γ t A :
  derivable Σ (j_tm Γ t A) -> scoped_ctx 0 Γ /\ scoped_tm (length Γ) t /\ scoped_ty (length Γ) A.
Proof. exact (derivable_term_scope Σ (checked_registry_term_results Σ defined) Γ t A). Qed.

Theorem checked_arguments_scope Γ s Δ :
  derivable Σ (j_args Γ s Δ) -> scoped_ctx 0 Γ /\
  scoped_args (length Γ) s /\ scoped_ctx (length Γ) Δ /\ length s = length Δ.
Proof. exact (derivable_arguments_scope Σ (checked_registry_term_results Σ defined) Γ s Δ). Qed.

Theorem checked_substitution_scope Γ s Δ :
  derivable Σ (j_sub Γ s Δ) -> scoped_ctx 0 Γ /\ scoped_ctx 0 Δ /\
  scoped_args (length Γ) s /\ length s = length Δ.
Proof. exact (derivable_substitution_scope Σ (checked_registry_term_results Σ defined) Γ s Δ). Qed.
End CheckedRegistry.
