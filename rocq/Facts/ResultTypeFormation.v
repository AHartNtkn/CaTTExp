(* Telescope formation and presupposition of every term result in the kernel. *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ArrowFormation EqualityTelescopeFormation InverseFormation JudgmentPresentations
  KernelSymbolFormation OrdinaryLastLiftFormation Presupposition ResidualFormation ResidualTelescopeFormation
  StructuredSignatureFormation TermFormation.

Theorem lift_rule_formation Σ Γ P s i A ps :
  definitions_ok Σ -> rule_tm Σ Γ (lft P s i) = Some (ps, A) ->
  Forall (derivable Σ) ps -> derivable Σ (j_ty Γ A).
Proof.
  destruct P as [d es].
  exact (OrdinaryLastLiftFormation.lift_rule_formation Σ Γ d es s i A ps).
Qed.

Theorem morphism_identity_formation Σ Γ d es σ :
  definitions_ok Σ -> signature_over Σ Γ d es -> derivable Σ (j_args Γ σ (sg_ctx es)) ->
  let P := Sg d es in let ones := one_mor d es σ in
  derivable Σ (j_args Γ ones (mor_ctx P σ σ ones)).
Proof.
  intros checked signature source P ones.
  pose proof (formed_signature_placement_in_any Σ Γ d es signature) as placement.
  pose proof (Forall_inv_tail (Logic.proj1 (signature_over_iff Σ Γ d es) signature)) as premises.
  exact (Logic.proj2 (formed_signature_morphism_formation
    Σ Γ d es checked signature Γ σ σ placement premises source source)).
Qed.

Theorem telescope_formation Σ Γ E T δ :
  definitions_ok Σ -> telescope_contracts Σ Γ E T δ ->
  derivable Σ (j_ctx (T ++ Γ)) /\ derivable Σ (j_args Γ δ T).
Proof.
  intros checked contracted. destruct E as [|[d es]|[d es]| |].
  - eapply EqualityTelescopeFormation.equality_telescope_formation; eassumption.
  - eapply OrdinaryLastLiftFormation.lift_contraction_formation; eassumption.
  - eapply StructuredSignatureFormation.placed_signature_mor_contraction_formation; eassumption.
  - eapply ArrowFormation.arrow_telescope_formation; eassumption.
  - eapply ResidualTelescopeFormation.residual_telescope_formation; eassumption.
Qed.

Theorem term_rule_formation Σ Γ t A ps :
  definitions_ok Σ -> rule_tm Σ Γ t = Some (ps, A) ->
  Forall (derivable Σ) ps -> derivable Σ (j_ty Γ A).
Proof.
  intros checked row premises.
  destruct t as [i|Θ B s|h s|M C p s|M C p|b g B x y t u v l r|P i|P s i|Xs Ys B bs p q r i|b X Z Ws s i].
  - eapply TermFormation.variable_rule_formation; eassumption.
  - eapply TermFormation.coherence_rule_formation; eassumption.
  - destruct (Nat.lt_ge_cases h symbol_count) as [built_in|opaque].
    + exact (Logic.proj2 (KernelSymbolFormation.kernel_symbols_formation Σ checked h built_in)
        Γ s A ps row premises).
    + exact (TermFormation.opaque_rule_formation Σ Γ h s A ps checked opaque row premises).
  - eapply TermFormation.contraction_rule_formation; eassumption.
  - apply (EqualityTelescopeFormation.contraction_beta_formation_from_point Σ Γ M C p A ps checked);
      [|exact row|exact premises].
    intros T δ contracted.
    exact (Logic.proj2 (telescope_formation Σ Γ (motive_tel M) T δ checked contracted)).
  - destruct b.
    + eapply InverseFormation.inverse_comparison_formation; eassumption.
    + eapply InverseFormation.inverse_rule_formation; eassumption.
  - exact (TermFormation.generator_rule_formation Σ Γ P i A ps checked row premises).
  - exact (lift_rule_formation Σ Γ P s i A ps checked row premises).
  - eapply ArrowFormation.arrow_rule_formation; eassumption.
  - eapply ResidualFormation.residual_rule_formation; eassumption.
Qed.

Theorem term_presupposition Σ Γ t A :
  definitions_ok Σ -> derivable Σ (j_tm Γ t A) ->
  derivable Σ (j_ctx Γ) /\ derivable Σ (j_ty Γ A).
Proof.
  intros checked typed. split.
  - exact (Presupposition.term_context Σ Γ t A typed).
  - apply term_derivation_iff in typed as (ps & row & premises).
    exact (term_rule_formation Σ Γ t A ps checked row premises).
Qed.
