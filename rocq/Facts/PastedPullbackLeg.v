(* The pasted comparison of a cone leg via its projection equality. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CoherenceSound ContractionReflexivityTyping Presupposition
  RunSound SubstitutionJudgment TermFormation.
Import ListNotations.
Local Abbreviation v := var.

Local Definition parameters :=
  [star; star; star; star; mapT (v 0) (v 1); mapT (v 1) (v 2); mapT (v 2) (v 3);
   mapT (v 0) (v 2); mapT (v 0) (v 2); eqm (v 0) (v 2) (v 7) (thenm (v 0) (v 1) (v 2) (v 4) (v 5));
   eqm (v 0) (v 2) (v 7) (v 8)].

Definition pasted_pullback_leg W U E X k e p c a h d :=
  let left := thenm W U X k (thenm U E X e p) in
  let middle := thenm W U E k e in
  let right := thenm W E X a p in
  let beta := span (mH W E) c middle a h d in
  glue (mH W X) [left; thenm W E X middle p; right]
    [(1, 0, assoc3 W U E X k e p);
     (1, 2, term (postc (Cel (Hm W E middle a) beta) X p))] 0 2.

Definition pasted_pullback_leg_comparison_type W U E X k e p c a h d :=
  eqq W X (thenm W U X k (thenm U E X e p)) (thenm W E X a p)
    (Lc W U E X k e p c a h d) (pasted_pullback_leg W U E X k e p c a h d).

Definition pasted_pullback_leg_comparison W U E X k e p c a h d :=
  gencoh parameters
    (pasted_pullback_leg_comparison_type (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) (v 9) (v 10))
    [W; U; E; X; k; e; p; c; a; h; d].

Local Lemma empty_context : derivable [] (j_ctx []).
Proof. eapply derive; [apply r_empty|constructor]. Qed.

Theorem pasted_pullback_leg_comparison_typed Σ Γ W U E X k e p c a h d :
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ U star) ->
  derivable Σ (j_tm Γ E star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ k (mapT W U)) -> derivable Σ (j_tm Γ e (mapT U E)) ->
  derivable Σ (j_tm Γ p (mapT E X)) -> derivable Σ (j_tm Γ c (mapT W E)) ->
  derivable Σ (j_tm Γ a (mapT W E)) -> derivable Σ (j_tm Γ h (eqm W E c (thenm W U E k e))) ->
  derivable Σ (j_tm Γ d (eqm W E c a)) ->
  derivable Σ (j_tm Γ (pasted_pullback_leg_comparison W U E X k e p c a h d)
    (pasted_pullback_leg_comparison_type W U E X k e p c a h d)).
Proof.
  intros W_type U_type E_type X_type k_type e_type p_type c_type a_type h_type d_type.
  set (D := tel_ctx parameters).
  set (C := pasted_pullback_leg_comparison_type (v 10) (v 9) (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0)).
  set (args := [d; h; a; c; p; e; k; X; E; U; W]).
  assert (formed : derivable Σ (j_ty D C)).
  { change Σ with ([] ++ Σ). apply derivable_registry_extension.
    apply (run_sound [] 36 [] _ empty_context). vm_compute. reflexivity. }
  change (derivable Σ (j_tm Γ (coh D C args) (C[^ args]))).
  apply reflexivity_apply_coherence; [exact formed| |].
  - apply (coherent_b_sound 25). vm_compute. reflexivity.
  - apply substitution_iff. split; [exact (type_context _ _ _ formed)|].
    repeat (apply arguments_ext_iff; split; [|assumption]).
    apply arguments_empty_iff. exact (term_context _ _ _ _ W_type).
Qed.
