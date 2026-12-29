(* Formation of the tensor, arrow rule and contraction telescope in every dimension. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ArrowMoveHigher ArrowTensorTemplateCoherence ArrowTensorTyping.

Theorem arrow_tensor_formation Σ Γ Xs Ys Z bs p q :
  let n := length Xs in
  let H := arr_hom Xs Ys Z bs in
  definitions_ok Σ ->
  derivable Σ (j_ty Γ (ty_of H)) ->
  derivable Σ (j_tm Γ p (ty_of (arr_end n H false))) ->
  derivable Σ (j_tm Γ q (ty_of (arr_end n H true))) ->
  derivable Σ (j_ty Γ (ty_of (tens (the_I n) H p q))).
Proof.
  exact (Logic.proj1 (arrow_tensor_callbacks_from_coherence Σ arrow_tensor_template_coherent)
    Γ Xs Ys Z bs p q).
Qed.

Theorem arrow_at_arrow_typed Σ Γ Xs Ys Z bs c :
  let H := arr_hom Xs Ys Z bs in
  let value := at_arrow (the_I (length Xs)) (Cel H c) in
  definitions_ok Σ ->
  derivable Σ (j_ty Γ (ty_of H)) ->
  derivable Σ (j_tm Γ c (ty_of H)) ->
  derivable Σ (j_tm Γ (term value) (ty_of (hom_of value))).
Proof.
  exact (Logic.proj2 (arrow_tensor_callbacks_from_coherence Σ arrow_tensor_template_coherent)
    Γ Xs Ys Z bs c).
Qed.

Theorem arrow_higher_move_typed Σ Γ Xs Ys Z bs a b a' b' m k l :
  let n := length Xs in
  let H := arr_hom Xs Ys Z bs in
  let A := ty_of (arr_end n H false) in
  let B := ty_of (arr_end n H true) in
  definitions_ok Σ ->
  bs <> [] ->
  derivable Σ (j_ty Γ (ty_of H)) ->
  derivable Σ (j_ty Γ A) ->
  derivable Σ (j_ty Γ B) ->
  derivable Σ (j_tm Γ a A) ->
  derivable Σ (j_tm Γ b B) ->
  derivable Σ (j_tm Γ a' A) ->
  derivable Σ (j_tm Γ b' B) ->
  derivable Σ (j_tm Γ k (eqT A a a')) ->
  derivable Σ (j_tm Γ l (eqT B b b')) ->
  derivable Σ (j_tm Γ m (ty_of (tens (the_I n) H a b))) ->
  derivable Σ (j_tm Γ (mv n H a b a' b' m k l) (ty_of (tens (the_I n) H a' b'))).
Proof.
  intros n H A B checked.
  exact (arrow_move_higher_typed Σ Γ Xs Ys Z bs a b a' b' m k l
    checked (arrow_tensor_formation Σ)).
Qed.

Theorem arrow_rule_formation Σ Γ Xs Ys Z bs p q r i A ps :
  definitions_ok Σ ->
  rule_tm Σ Γ (arr Xs Ys Z bs p q r i) = Some (ps, A) ->
  Forall (derivable Σ) ps ->
  derivable Σ (j_ty Γ A).
Proof.
  intros checked.
  exact (arrow_rule_formation_from_tensor Σ Γ Xs Ys Z bs p q r i A ps
    checked (arrow_tensor_formation Σ) (arrow_at_arrow_typed Σ)).
Qed.

Theorem arrow_telescope_formation Σ Γ Xs Ys Z bs p q r T δ :
  definitions_ok Σ ->
  telescope_contracts Σ Γ (eArr Xs Ys Z bs p q r) T δ ->
  derivable Σ (j_ctx (T ++ Γ)) /\ derivable Σ (j_args Γ δ T).
Proof.
  intros checked.
  exact (arrow_telescope_formation_from_tensor Σ Γ Xs Ys Z bs p q r T δ
    checked (arrow_tensor_formation Σ) (arrow_at_arrow_typed Σ)).
Qed.
