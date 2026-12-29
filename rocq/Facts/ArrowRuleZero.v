(* Formation of all four arrow-rule types when the input cell is a multimap. *)
From CaTTExp.Kernel Require Import Rules.
From CaTTExp.Facts Require Import ArrowEndpointRules ArrowFuel ArrowMoveZero ArrowTensorMapTyping.
Import ListNotations.

Theorem arrow_map_comparison_formation Σ Γ Xs Ys Z p q r c k0 k1 :
  let n := length Xs in
  let H := arr_hom Xs Ys Z [] in
  definitions_ok Σ ->
  derivable Σ (j_ty Γ (ty_of H)) ->
  derivable Σ (j_tm Γ c (ty_of H)) ->
  derivable Σ (j_tm Γ p (ty_of (arr_end n H false))) ->
  derivable Σ (j_tm Γ q (ty_of (arr_end n H true))) ->
  derivable Σ (j_tm Γ k0 (arr_part Xs Ys Z [] p q r 1 c k0 k1)) ->
  derivable Σ (j_tm Γ k1 (arr_part Xs Ys Z [] p q r 2 c k0 k1)) ->
  derivable Σ (j_tm Γ r (ty_of (tens (the_I n) H p q))) ->
  derivable Σ (j_ty Γ (arr_part Xs Ys Z [] p q r 3 c k0 k1)).
Proof.
  cbn zeta. intros checked formed typed start finish eq_start eq_finish target.
  destruct (arrow_at_end_typed Σ Γ Xs Ys Z [] c false checked formed typed) as [_ start_c].
  destruct (arrow_at_end_typed Σ Γ Xs Ys Z [] c true checked formed typed) as [_ finish_c].
  pose proof (arrow_map_at_arrow_typed Σ Γ Xs Ys Z c formed typed) as at_arrow_c.
  rewrite at_arrow_hom in at_arrow_c. cbn [hom_of] in at_arrow_c.
  apply arrow_part_zero_formed_from_at_arrow; try assumption.
  exact (arrow_map_tensor_formation Σ Γ Xs Ys Z _ _ formed start_c finish_c).
Qed.

Theorem arrow_map_rule_formation Σ Γ Xs Ys Z p q r i A ps :
  definitions_ok Σ ->
  rule_tm Σ Γ (arr Xs Ys Z [] p q r i) = Some (ps, A) ->
  Forall (derivable Σ) ps ->
  derivable Σ (j_ty Γ A).
Proof.
  intros checked row premises.
  destruct (Nat.lt_ge_cases i 3) as [before|after].
  - exact (arrow_rule_formation_first_three Σ Γ Xs Ys Z [] p q r i A ps checked before row premises).
  - assert (i = 3) as ->.
    { cbn [rule_tm] in row. destruct (i <? 4) eqn:range; [|discriminate].
      apply Nat.ltb_lt in range. lia. }
    cbn [rule_tm] in row. injection row as <- <-.
    set (H := arr_hom Xs Ys Z []).
    set (c := arr Xs Ys Z [] p q r 0).
    set (k0 := arr Xs Ys Z [] p q r 1).
    set (k1 := arr Xs Ys Z [] p q r 2).
    pose proof (Forall_inv premises) as formed.
    pose proof (Forall_inv (Forall_inv_tail premises)) as start.
    pose proof (Forall_inv (Forall_inv_tail (Forall_inv_tail premises))) as finish.
    pose proof (Forall_inv (Forall_inv_tail (Forall_inv_tail (Forall_inv_tail premises)))) as target.
    assert (typed : derivable Σ (j_tm Γ c (ty_of H))).
    { eapply derive; [apply r_tm; reflexivity|exact premises]. }
    assert (eq_start : derivable Σ (j_tm Γ k0 (arr_part Xs Ys Z [] p q r 1 c k0 k1))).
    { eapply derive; [apply r_tm; reflexivity|exact premises]. }
    assert (eq_finish : derivable Σ (j_tm Γ k1 (arr_part Xs Ys Z [] p q r 2 c k0 k1))).
    { eapply derive; [apply r_tm; reflexivity|exact premises]. }
    exact (arrow_map_comparison_formation Σ Γ Xs Ys Z p q r c k0 k1
      checked formed typed start finish eq_start eq_finish target).
Qed.
