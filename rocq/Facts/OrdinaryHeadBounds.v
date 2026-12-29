(* Assemble the ordinary derivation invariant from the computed morphism bounds. *)
From CaTTExp.Kernel Require Import Rules.
From CaTTExp.Facts Require Import RuleHeadBounds UnfoldingSymbolAction ValueHeadRecovery
  ContractionInputHeadBounds ResidualHeadBounds ArrowHeadBounds MorphismRuleHeadBounds.

Theorem ordinary_head_bounds_from_morphisms Σ :
  identity_morphism_head_bounds -> morphism_type_head_bounds -> symbol_interfaces_bounded Σ ->
  forall J, derivable Σ J -> premise_head_bounds (symbol_count + length Σ) J.
Proof.
  intros identity components interfaces.
  apply derivation_head_bounds_from_rows; [|apply displayed_natural_head_bounds].
  intros [i|D A s|i s|M C p e|M C p|b g A x y t s s' l r|P i|P s i|Xs Ys Z bs p q r i|lf X Z Ws t i].
  - apply variable_rule_head_bounds.
  - apply coherence_rule_head_bounds.
  - now apply operation_rule_head_bounds.
  - apply contraction_rule_head_bounds.
  - now apply contraction_beta_rule_head_bounds.
  - apply inverse_rule_head_bounds.
  - apply generator_rule_head_bounds.
  - now apply lift_rule_head_bounds.
  - apply arrow_rule_head_bounds.
  - apply residual_rule_head_bounds.
Qed.
