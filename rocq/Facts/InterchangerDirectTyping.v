(* The reverse orientation as a variable or as a coherence with the generic
   context and the reverse boundary in its annotation. *)
From Stdlib Require Import Lists.List Lia.
From CaTTExp.Kernel Require Import Rules.
From CaTTExp.Facts Require Import InterchangerRefusal InterchangerValues
  OperationFreeTyping Presupposition RenamingInduction SimultaneousWhiskLookup Substitution.
Import ListNotations.

Section DirectTyping.
Context (Γ : list ty) (first : bool) (X Y Z f alpha f' q beta q' : nat).
Local Abbreviation gap := (if first then 0 else 1).
Local Abbreviation tree := (interchanger_tree first X Y Z f alpha f' q beta q').
Local Abbreviation names := (seq 0 (length Γ)).
Local Abbreviation D := (tyat Γ).
Local Abbreviation A := (reverse_interchanger_type first X Y Z f alpha f' q beta q').
Context (survivors : Permutation (tree_vars tree) names).
Context (type_X : D X = star) (type_Y : D Y = star) (type_Z : D Z = star).
Context (type_f : D f = maps [var X] (var Y))
    (type_f' : D f' = maps [var X] (var Y))
    (type_q : D q = maps [var Y] (var Z))
    (type_q' : D q' = maps [var Y] (var Z)).
Context (type_alpha : D alpha = cell To gap (maps [var X] (var Y)) (var f) (var f'))
    (type_beta : D beta = cell To gap (maps [var Y] (var Z)) (var q) (var q')).

Local Lemma generic_declarations c :
  In c names -> levels (D c) <= 1 /\ ~ is_eq (D c).
Proof.
  intro declared. apply (Permutation_in c (Permutation_sym survivors)) in declared.
  change (In c [Z; q; beta; q'; Y; f; alpha; f'; X]) in declared.
  destruct declared as [->|[->|[->|[->|[->|[->|[->|[->|[->|[]]]]]]]]]];
    rewrite ?type_X, ?type_Y, ?type_Z, ?type_f, ?type_f', ?type_q, ?type_q',
      ?type_alpha, ?type_beta;
    cbn [levels is_eq]; (split; [apply Nat.le_0_l || apply Nat.le_refl | tauto]).
Qed.

Local Abbreviation start := (State var names).

Local Lemma generic_lookup c : now Γ start c = D c.
Proof. unfold now. apply sub_ty_identity. intro. reflexivity. Qed.

Local Lemma generic_contraction_is_identity st : ct Γ st -> st = start.
Proof.
  intros [[run _] _].
  inversion run as [|? next ? first_step later]; subst; [reflexivity|].
  inversion first_step as [st0 c y u g B l r in_c _ equality]; subst.
  rewrite generic_lookup in equality.
  destruct (generic_declarations c in_c) as [_ no_eq].
  exfalso. apply no_eq. now rewrite equality.
Qed.

Theorem reverse_interchanger_annotation_refused : ~ coherent Γ A.
Proof.
  intros (_ & _ & _ & st & contracted & z & accepted).
  apply generic_contraction_is_identity in contracted as ->.
  cbn [kappa rest] in accepted.
  rewrite sub_ty_identity in accepted by (intro; reflexivity).
  apply (reverse_interchanger_no_SC first X Y Z f alpha f' q beta q' D names
    survivors type_X type_Y type_Z type_f type_f' type_q type_q' type_alpha type_beta
    (seq_NoDup _ _)).
  exists z. eapply the_cell_equal_lookup; [apply generic_lookup|exact accepted].
Qed.

Theorem reverse_interchanger_variable_underivable Σ c :
  ~ derivable Σ (j_tm Γ (var c) A).
Proof.
  intros typed.
  destruct (typed_variable_lookup Σ Γ c A typed) as [bound lookup].
  assert (declared : In c names) by (apply in_seq; lia).
  destruct (generic_declarations c declared) as [small _].
  rewrite lookup in small. change (2 <= 1) in small. lia.
Qed.

Theorem reverse_interchanger_direct_coherence_underivable Σ args B :
  ~ derivable Σ (j_tm Γ (coh Γ A args) B).
Proof.
  intro typed.
  apply (term_derivation_iff Σ Γ (coh Γ A args) B) in typed as (premises & rule & checked).
  cbn [rule_tm] in rule. injection rule as <- _.
  apply reverse_interchanger_annotation_refused.
  exact (derivable_side_holds Σ (s_coherent Γ A) (Forall_inv (Forall_inv_tail checked))).
Qed.

End DirectTyping.
