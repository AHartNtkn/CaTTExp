(* Scope of the displayed arrow result types and their computed terms. *)
From CaTTExp.Kernel Require Import Rules Scope.
From CaTTExp.Facts Require Import ArrowMoveScope ArrowTensorScope CompositeScope NamedScope RuleResultScope ScopePremises WhiskScope.
Import ListNotations.

Local Lemma arrow_row_scope_inputs Σ Γ Xs Ys Z bs p q r i ps A :
  rule_tm Σ Γ (arr Xs Ys Z bs p q r i) = Some (ps,A) ->
  let H := arr_hom Xs Ys Z bs in let n := length Xs in
  let a := arr Xs Ys Z bs p q r in
  ps = [j_ty Γ (ty_of H); j_tm Γ p (ty_of (arr_end n H false));
        j_tm Γ q (ty_of (arr_end n H true)); j_tm Γ r (ty_of (tens (the_I n) H p q))] /\
  A = arr_part Xs Ys Z bs p q r i (a 0) (a 1) (a 2).
Proof.
  cbn [rule_tm]. destruct (i <? 4); [|discriminate].
  intros row. split.
  - exact (f_equal (fun slot => match slot with Some (premises,_) => premises | None => [] end) (eq_sym row)).
  - exact (f_equal (fun slot => match slot with Some (_,result) => result | None => star end) (eq_sym row)).
Qed.

Local Lemma arrow_display_scope Σ Γ Xs Ys Z bs p q r i ps A :
  rule_tm Σ Γ (arr Xs Ys Z bs p q r i) = Some (ps,A) ->
  Forall full_premise_scope ps ->
  scoped_hom (length Γ) (arr_hom Xs Ys Z bs).
Proof.
  intros row scopes. destruct (arrow_row_scope_inputs _ _ _ _ _ _ _ _ _ _ _ _ row) as [-> _].
  apply ty_of_scope. exact (Logic.proj2 (Logic.proj1 (Forall_inv scopes))).
Qed.

Lemma arrow_cell_result_scope Σ Γ Xs Ys Z bs p q r :
  term_row_result_scope Σ Γ (arr Xs Ys Z bs p q r 0).
Proof.
  unfold term_row_result_scope. intros A ps row _ scoped _.
  destruct (arrow_row_scope_inputs _ _ _ _ _ _ _ _ _ _ _ _ row) as [-> ->].
  exact (Logic.proj2 (Logic.proj1 (Forall_inv scoped))).
Qed.

Lemma arrow_end_result_scope Σ Γ Xs Ys Z bs p q r b :
  let H := arr_hom Xs Ys Z bs in
  let c := arr Xs Ys Z bs p q r 0 in
  scoped_tm (length Γ) (term (at_end (the_I (length Xs)) b (Cel H c))) ->
  term_row_result_scope Σ Γ (arr Xs Ys Z bs p q r (if b then 2 else 1)).
Proof.
  cbn zeta. intros endpoint. unfold term_row_result_scope.
  intros A ps row _ scoped _.
  destruct (arrow_row_scope_inputs _ _ _ _ _ _ _ _ _ _ _ _ row) as [-> ->].
  destruct b; cbn [arr_part].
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
  { exact (arrow_display_scope _ _ _ _ _ _ _ _ _ _ _ _ row scoped). }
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
  destruct (arrow_row_scope_inputs _ _ _ _ _ _ _ _ _ _ _ _ row) as [-> ->].
  destruct (Forall_inv (Forall_inv_tail (Forall_inv_tail (Forall_inv_tail scoped)))) as [r_scope type_scope].
  cbn [eq_ scoped_ty]. exact (conj type_scope (conj move r_scope)).
Qed.

Lemma arrow_last_result_scope Σ Γ Xs Ys Z bs p q r :
  term_row_result_scope Σ Γ (arr Xs Ys Z bs p q r 3).
Proof.
  intros A ps row derived scoped display.
  set (H := arr_hom Xs Ys Z bs).
  set (n := length Xs). set (I := the_I n).
  set (a := arr Xs Ys Z bs p q r).
  set (c := Cel H (a 0)).
  assert (H_scope : scoped_hom (length Γ) H).
  { exact (arrow_display_scope _ _ _ _ _ _ _ _ _ _ _ _ row scoped). }
  assert (located : valid_slot I H).
  { unfold valid_slot, I, H, arr_hom, the_I. cbn [base_of I_at].
    split; [discriminate|]. cbn [inputs base_of]. unfold n. rewrite length_app. cbn [length]. lia. }
  assert (left : scoped_tm (length Γ) (term (at_end I false c))).
  { apply (arrow_endpoint_scope (length Γ) Xs Ys Z); [reflexivity|exact H_scope|exact display]. }
  assert (right : scoped_tm (length Γ) (term (at_end I true c))).
  { apply (arrow_endpoint_scope (length Γ) Xs Ys Z); [reflexivity|exact H_scope|exact display]. }
  assert (moved : scoped_tm (length Γ) (term (at_arrow I c))).
  { exact (Logic.proj2 (at_arrow_scope (length Γ) I c located (the_I_scope (length Γ) n)
      (conj H_scope display))). }
  pose proof display as payload. destruct payload as (_ & _ & _ & _ & p_scope & q_scope & _).
  assert (comparison : scoped_tm (length Γ)
    (mv n H (term (at_end I false c)) (term (at_end I true c)) p q
      (term (at_arrow I c)) (a 1) (a 2))).
  { exact (mv_scope (length Γ) n H (term (at_end I false c)) (term (at_end I true c)) p q
      (term (at_arrow I c)) (a 1) (a 2) located H_scope left right p_scope q_scope moved display display). }
  exact (arrow_comparison_result_scope Σ Γ Xs Ys Z bs p q r comparison A ps row derived scoped display).
Qed.

Theorem arrow_result_scope Σ Γ Xs Ys Z bs p q r i :
  term_row_result_scope Σ Γ (arr Xs Ys Z bs p q r i).
Proof.
  destruct i as [|[|[|[|i]]]].
  - apply arrow_cell_result_scope.
  - exact (arrow_endpoint_result_scope Σ Γ Xs Ys Z bs p q r false).
  - exact (arrow_endpoint_result_scope Σ Γ Xs Ys Z bs p q r true).
  - apply arrow_last_result_scope.
  - intros A ps row. discriminate.
Qed.
