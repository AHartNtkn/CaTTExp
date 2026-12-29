(* Formation of instances of a well-formed kernel symbol. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CompleteSubstitution RuleResultScope.

Theorem kernel_symbol_rule_formation_from_type Σ Γ h s A ps :
  definitions_ok Σ -> h < symbol_count ->
  derivable Σ (j_ty (fst (kernel_symbol h)) (snd (kernel_symbol h))) ->
  rule_tm Σ Γ (op h s) = Some (ps, A) ->
  Forall (derivable Σ) ps -> derivable Σ (j_ty Γ A).
Proof.
  intros checked builtin formed row premises. cbn [rule_tm] in row.
  rewrite symbol_check_equation, (Logic.proj2 (Nat.ltb_lt _ _) builtin) in row.
  destruct (kernel_symbol h) as [D B]. cbn [fst snd] in formed.
  injection row as <- <-.
  exact (substitute_complete_type Σ checked D Γ s B (Forall_inv premises) formed).
Qed.
