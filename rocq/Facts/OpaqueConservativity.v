(* Thm 13 (§10). Every checked opaque declaration can be eliminated. *)
From CaTTExp.Kernel Require Import OperationHeads Rules Unfolding.
From CaTTExp.Facts Require Import UnfoldingDerivation UnfoldingLiftRows UnfoldingRegistry UnfoldingSignature.

Local Lemma signature_computations_unfold : registry_unfolding_computations.
Proof.
  intros h b _ nonvariable. split.
  - intros Σ Σ' Γ t A ps row computes. destruct t; try contradiction.
    + now eapply (unfold_gen_row h b nonvariable Σ Σ').
    + now eapply (unfold_lft_row h b nonvariable Σ Σ').
  - intros Γ E telescope. destruct E; try contradiction.
    + apply (unfold_lift_contraction h b nonvariable).
    + apply (unfold_mor_contraction h b nonvariable).
Qed.

Theorem opaque_definitions_add_no_power :
  forall Σ, definitions_ok Σ ->
    (forall J, derivable Σ J -> derivable [] (unfold_registry Σ J)) /\
    (forall J, judgment_operation_head_bound J <= symbol_count ->
      (derivable Σ J <-> derivable [] J)).
Proof.
  intros Σ checked. split.
  - exact (unfold_checked_registry_from_computations Σ signature_computations_unfold checked).
  - intros J primitive.
    exact (primitive_judgment_conservative_from_computations Σ J signature_computations_unfold checked primitive).
Qed.
