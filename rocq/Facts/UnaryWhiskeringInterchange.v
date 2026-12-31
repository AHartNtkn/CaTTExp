(* Comparing the two orders of whiskering a directed unary cell. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CoherenceSound ContractionReflexivityTyping FibrationUnaryWhiskering
  Presupposition RunSound SubstitutionJudgment TermFormation UnaryArrowTransport.
Import ListNotations.
Local Abbreviation v := var.

Local Definition parameters side :=
  [star; star; star; star; mapT (v 0) (v 1); mapT (v 1) (v 2); mapT (v 1) (v 2);
   cellT side (v 1) (v 2) (v 5) (v 6); mapT (v 2) (v 3)].

Definition unary_whiskering_interchange_type side W U E X k a b z p :=
  let pre_e f := thenm W U E k f in let post f := thenm U E X f p in
  let f_a := thenm W U X k (post a) in let f_b := thenm W U X k (post b) in
  let A := thenm W E X (pre_e a) p in let B := thenm W E X (pre_e b) p in
  let za := post_lift_cell Cocart side U E X a b z p in
  let right := pre_lift_cell Cocart side W U X k (post a) (post b) za in
  let left := post_lift_cell Cocart side W E X (pre_e a) (pre_e b)
    (pre_lift_cell Cocart side W U E k a b z) p in
  eqT (cellT side W X A B) left
    (move_unary_arrow (gap_at side) W X f_a f_b A B
      (assoc3 W U E X k a p) (assoc3 W U E X k b p) right).

Definition unary_whiskering_interchange side W U E X k a b z p :=
  gencoh (parameters side)
    (unary_whiskering_interchange_type side (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8))
    [W; U; E; X; k; a; b; z; p].

Local Lemma empty_context : derivable [] (j_ctx []).
Proof. eapply derive; [apply r_empty|constructor]. Qed.

Theorem unary_whiskering_interchange_typed Σ Γ side W U E X k a b z p :
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ U star) ->
  derivable Σ (j_tm Γ E star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ k (mapT W U)) -> derivable Σ (j_tm Γ a (mapT U E)) ->
  derivable Σ (j_tm Γ b (mapT U E)) -> derivable Σ (j_tm Γ z (cellT side U E a b)) ->
  derivable Σ (j_tm Γ p (mapT E X)) ->
  derivable Σ (j_tm Γ (unary_whiskering_interchange side W U E X k a b z p)
    (unary_whiskering_interchange_type side W U E X k a b z p)).
Proof.
  intros W_type U_type E_type X_type k_type a_type b_type z_type p_type.
  set (D := tel_ctx (parameters side)).
  set (C := unary_whiskering_interchange_type side (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0)).
  set (args := [p; z; b; a; k; X; E; U; W]).
  assert (formed : derivable Σ (j_ty D C)).
  { change Σ with ([] ++ Σ). apply derivable_registry_extension.
    apply (run_sound [] 36 [] _ empty_context). destruct side; vm_compute; reflexivity. }
  replace (unary_whiskering_interchange_type side W U E X k a b z p) with (C[^ args]) by (destruct side; lazy; reflexivity).
  replace (unary_whiskering_interchange side W U E X k a b z p)
    with (coh D C args) by (destruct side; lazy; reflexivity).
  apply reflexivity_apply_coherence; [exact formed| |].
  - apply (coherent_b_sound 24). destruct side; vm_compute; reflexivity.
  - apply substitution_iff. split; [exact (type_context _ _ _ formed)|].
    destruct side; repeat (apply arguments_ext_iff; split; [|assumption]);
      apply arguments_empty_iff; exact (term_context _ _ _ _ W_type).
Qed.
