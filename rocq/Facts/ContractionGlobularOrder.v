(* Thm 7. Two contractions of a formed context have the same ordered
   surviving declarations when the results are globular. *)
From CaTTExp.Kernel Require Import Rules PastingDeclarations.
From CaTTExp.Facts Require Import ContractionChecks ContractionTypedAgreement GlobularPastingOrder.

Local Lemma globular_order_pasting D xs order :
  globular_pasting_order D xs order -> pasting D xs.
Proof. intros (T & _ & typed & names & _). now exists T. Qed.

Theorem well_formed_globular_contractions_agree Σ D s t order order' :
  definitions_ok Σ -> derivable Σ (j_ctx D) ->
  contracts D s -> contracts D t ->
  globular_pasting_order (now D s) (rest s) order ->
  globular_pasting_order (now D t) (rest t) order' ->
  order = order' /\
  (forall i, In i order -> now D s i = now D t i) /\
  (forall i, i < length D -> kappa s i = kappa t i).
Proof.
  intros checked formed contracts_s contracts_t first second.
  assert (ct_s : ct D s) by (split; [exact contracts_s|exact (globular_order_pasting _ _ _ first)]).
  assert (ct_t : ct D t) by (split; [exact contracts_t|exact (globular_order_pasting _ _ _ second)]).
  destruct (well_formed_contraction_entries_agree Σ D s t checked formed ct_s ct_t)
    as (names & types & images).
  split.
  - rewrite <- names in second. eapply globular_pasting_order_unique.
    + exact (contracts_rest_nodup D s contracts_s).
    + exact types.
    + exact first.
    + exact second.
  - split; [|exact images].
    intros i inside. apply types. exact (Permutation_in i (globular_pasting_order_permutation _ _ _ first) inside).
Qed.
