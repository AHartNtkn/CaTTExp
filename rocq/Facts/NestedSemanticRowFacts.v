(* Every template transport determines geometric rows. *)
From Stdlib Require Import Lists.List Sorting.Permutation.
From CaTTExp.Kernel Require Import Rules.
From CaTTExp.Facts Require Import NestedSemanticValueDefinitions SemanticTemplateDefinitions.

Theorem transported_template_result_rows_exists Δ Γ T U ambient target names rho F A z w
    (transported : semantic_template_transport Δ (tyat Γ) T U ambient target
      (seq 0 (length Γ)) names (seq_NoDup _ _) rho F A z w) :
  exists V rows, transported_template_result_rows Δ Γ T U ambient target names rho F A z w transported V rows.
Proof. destruct transported; eexists _, _; constructor. Qed.
