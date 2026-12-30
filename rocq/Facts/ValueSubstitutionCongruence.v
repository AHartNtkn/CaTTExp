(* Evaluation respects argument replacement when the two choices of argument
   have equivalent kernel chains. *)
From Stdlib Require Import List Lia.
From CaTTExp.Kernel Require Import Rules.
From CaTTExp.Facts Require Import CoherenceDomain ContractionChecks KernelPieces OperationFreeTyping
  SubstitutionJudgment TypedObjectEqualities TypedOperationFreeValues.
Import ListNotations.

Definition transfers_kernel_values D xs t u :=
  forall z, value_of D xs t z ->
  exists w, value_of D xs u w /\ Permutation z w.

Theorem typed_operation_free_value_substitution_congruence Σ Γ t A D xs f h :
  derivable Σ (j_tm Γ t A) -> operation_free t ->
  (forall x, x < length Γ -> transfers_kernel_values D xs (f x) (h x)) ->
  transfers_kernel_values D xs (sub f t) (sub h t).
Proof.
  intros typed free.
  refine (typed_operation_free_induction Σ
    (fun Δ u _ => forall f h,
      (forall x, x < length Δ -> transfers_kernel_values D xs (f x) (h x)) ->
      transfers_kernel_values D xs (sub f u) (sub h u)) _ _ Γ t A
      typed free f h).
  - intros Δ x bound f' h' agrees. now apply agrees.
  - intros Δ Θ B s _ _ substitution _ IH f' h' agrees z value.
    change (value_of D xs (coh Θ B (sub_args f' s)) z) in value.
    change (exists w, value_of D xs (coh Θ B (sub_args h' s)) w /\ Permutation z w).
    inversion value as [| |? ? ? ? ? st chain v contracted witness arguments]; subst.
    assert (each : forall x, In x (rest st) ->
      exists w, value_of D xs (nth x (sub_args h' s) (var 0)) w /\ Permutation (v x) w).
    { intros x present.
      pose proof (contracts_rest_in_range Θ st (Logic.proj1 contracted) x present) as bound.
      assert (in_args : x < length s) by now rewrite (substitution_length Σ Δ s Θ substitution).
      destruct (nth_error Θ x) as [C|] eqn:declared; [|now apply nth_error_Some in bound].
      specialize (arguments x present).
      assert (term_image : forall k, nth x (sub_args k s) (var 0) = sub k (at_ s x)).
      { intros k. unfold sub_args, at_.
        rewrite (nth_indep _ (var 0) (sub k (var (x - length s)))) by now rewrite length_map.
        apply map_nth. }
      rewrite term_image in arguments |- *. exact (IH x C declared f' h' agrees (v x) arguments). }
    destruct (choose_on_names [] _ _ each) as (w & compatible).
    exists (flat_map (image w) chain). split.
    + eapply value_coh; [exact contracted|exact witness|].
      intros x present. exact (Logic.proj1 (compatible x present)).
    + eapply image_chain_permutation; [exact (contracted_cells_supported Θ st B chain witness)|reflexivity|].
      intros x present. exact (Logic.proj2 (compatible x present)).
Qed.

Lemma equality_coherence_value_empty D xs Θ B s g t u z :
  value_of D xs (coh Θ (cell Eq g B t u) s) z -> z = [].
Proof.
  intros evaluated. inversion evaluated; subst.
  match goal with
  | witness : the_cell _ _ (sub_ty _ (cell Eq _ _ _ _)) _ |- _ =>
      inversion witness; reflexivity
  end.
Qed.

Theorem typed_operation_free_equality_value_empty Σ Γ t g B l r D xs z :
  pasting (tyat Γ) (seq 0 (length Γ)) ->
  derivable Σ (j_tm Γ t (cell Eq g B l r)) -> operation_free t ->
  value_of D xs t z -> z = [].
Proof.
  intros diagram typed free evaluated.
  inversion free as [x|Θ A s _ _ _]; subst t.
  - destruct (typed_variable_lookup Σ Γ x _ typed) as [bound lookup].
    assert (present : In x (seq 0 (length Γ))) by (apply in_seq; lia).
    destruct (pasting_lookup_classification (tyat Γ) _ diagram x present)
      as [object|(_ & _ & _ & directed)]; [congruence|].
    rewrite lookup in directed. destruct directed as [false_kind _]. discriminate.
  - apply term_derivation_iff in typed as (ps & row & _).
    cbn [rule_tm] in row. destruct A as [|ins out|[|] gap base left right]; try discriminate.
    exact (equality_coherence_value_empty D xs Θ base s gap left right z evaluated).
Qed.
