(* Scope of the displayed arrow result types and their computed terms. *)
From CaTTExp.Kernel Require Import Rules Scope.
From CaTTExp.Facts Require Import NamedScope RuleResultScope WhiskScope.
Import ListNotations.

Lemma arrow_cell_result_scope Σ Γ Xs Ys Z bs p q r :
  term_row_result_scope Σ Γ (arr Xs Ys Z bs p q r 0).
Proof.
  unfold term_row_result_scope. intros A ps row _ scoped _.
  cbn [rule_tm Nat.ltb Nat.leb arr_part] in row. injection row as <- <-.
  exact (Logic.proj2 (Logic.proj1 (Forall_inv scoped))).
Qed.

Lemma arrow_end_result_scope Σ Γ Xs Ys Z bs p q r b :
  let H := arr_hom Xs Ys Z bs in
  let c := arr Xs Ys Z bs p q r 0 in
  scoped_tm (length Γ) (term (at_end (the_I (length Xs)) b (Cel H c))) ->
  term_row_result_scope Σ Γ (arr Xs Ys Z bs p q r (if b then 2 else 1)).
Proof.
  cbn zeta. intros endpoint. unfold term_row_result_scope.
  destruct b; intros A ps row _ scoped _; cbn [rule_tm Nat.ltb Nat.leb arr_part] in row;
    injection row as <- <-.
  - apply eqT_scope; [|exact endpoint|].
    all: destruct (Forall_inv (Forall_inv_tail (Forall_inv_tail scoped))) as [q_scope type_scope]; assumption.
  - apply eqT_scope; [|exact endpoint|].
    all: destruct (Forall_inv (Forall_inv_tail scoped)) as [p_scope type_scope]; assumption.
Qed.

Theorem arrow_endpoint_result_scope Σ Γ Xs Ys Z bs p q r (b : bool) :
  term_row_result_scope Σ Γ (arr Xs Ys Z bs p q r (if b then 2 else 1)).
Proof.
  intros A ps row derived scoped display.
  assert (shape : scoped_hom (length Γ) (arr_hom Xs Ys Z bs)).
  { apply ty_of_scope. destruct b; cbn [rule_tm Nat.ltb Nat.leb] in row;
      injection row as <- _;
      exact (Logic.proj2 (Logic.proj1 (Forall_inv scoped))). }
  assert (endpoint : scoped_tm (length Γ)
    (term (at_end (the_I (length Xs)) b (Cel (arr_hom Xs Ys Z bs) (arr Xs Ys Z bs p q r 0))))).
  { apply (arrow_endpoint_scope (length Γ) Xs Ys Z); [reflexivity|exact shape|exact display]. }
  exact (arrow_end_result_scope Σ Γ Xs Ys Z bs p q r b endpoint A ps row derived scoped display).
Qed.

Lemma arrow_comparison_result_scope Σ Γ Xs Ys Z bs p q r :
  let H := arr_hom Xs Ys Z bs in
  let n := length Xs in let I := the_I n in
  let a := arr Xs Ys Z bs p q r in let c := Cel H (a 0) in
  scoped_tm (length Γ)
    (mv n H (term (at_end I false c)) (term (at_end I true c)) p q
      (term (at_arrow I c)) (a 1) (a 2)) ->
  term_row_result_scope Σ Γ (a 3).
Proof.
  cbn zeta. intros move. unfold term_row_result_scope. intros A ps row _ scoped _.
  cbn [rule_tm Nat.ltb Nat.leb arr_part] in row. injection row as <- <-.
  destruct (Forall_inv (Forall_inv_tail (Forall_inv_tail (Forall_inv_tail scoped)))) as [r_scope type_scope].
  cbn [eq_ scoped_ty]. exact (conj type_scope (conj move r_scope)).
Qed.
