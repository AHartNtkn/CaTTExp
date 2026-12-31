(* The pasted comparisons of pullback legs and cancellation in the projected square. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CoherenceSound ContractionReflexivityTyping Presupposition
  RunSound SubstitutionJudgment TermFormation.
Import ListNotations.
Local Abbreviation v := var.

Local Lemma empty_context : derivable [] (j_ctx []).
Proof. eapply derive; [apply r_empty|constructor]. Qed.

Local Lemma checked_pasting_coherence Σ Γ D A args type_fuel coherence_fuel :
  Check.run [] type_fuel [] (j_ty D A) = Check.fine ->
  Decide.coherent_b coherence_fuel D A = true -> derivable Σ (j_args Γ args D) ->
  derivable Σ (j_tm Γ (coh D A args) (A[^ args])).
Proof.
  intros checked coherent arguments.
  assert (formed : derivable Σ (j_ty D A)).
  { change Σ with ([] ++ Σ). apply derivable_registry_extension.
    exact (run_sound [] type_fuel [] _ empty_context checked). }
  apply reflexivity_apply_coherence; [exact formed|now apply (coherent_b_sound coherence_fuel)|].
  apply substitution_iff. split; [exact (type_context _ _ _ formed)|exact arguments].
Qed.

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
  change (derivable Σ (j_tm Γ (coh D C args) (C[^ args]))).
  apply (checked_pasting_coherence Σ Γ D C args 36 25).
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - repeat (apply arguments_ext_iff; split; [|assumption]).
    apply arguments_empty_iff. exact (term_context _ _ _ _ W_type).
Qed.

Local Definition comparison_span W X a A c k l :=
  glue (mH W X) [A; a; c] [(1, 0, k); (1, 2, l)] 0 2.
Local Definition chain W X a b c h k :=
  glue (mH W X) [a; b; c] [(0, 1, h); (1, 2, k)] 0 2.

Local Definition pasted_square_parameters :=
  [star; star; mapT (v 0) (v 1); mapT (v 0) (v 1); mapT (v 0) (v 1); mapT (v 0) (v 1);
   mapT (v 0) (v 1); mapT (v 0) (v 1); eqm (v 0) (v 1) (v 2) (v 4); eqm (v 0) (v 1) (v 3) (v 5);
   eqm (v 0) (v 1) (v 2) (v 6); eqm (v 0) (v 1) (v 3) (v 7); eqm (v 0) (v 1) (v 6) (v 7);
   eqm (v 0) (v 1) (v 4) (v 6); eqm (v 0) (v 1) (v 5) (v 7);
   eqq (v 0) (v 1) (v 4) (v 6) (v 13) (comparison_span (v 0) (v 1) (v 2) (v 4) (v 6) (v 8) (v 10));
   eqq (v 0) (v 1) (v 5) (v 7) (v 14) (comparison_span (v 0) (v 1) (v 3) (v 5) (v 7) (v 9) (v 11));
   eqm (v 0) (v 1) (v 4) (v 5);
   eqq (v 0) (v 1) (v 4) (v 5) (v 17)
     (three (mH (v 0) (v 1)) (v 4) (v 6) (v 7) (v 5) (v 13) (v 12) (v 14))].

Definition pasted_square_cancellation_type W X a b A B c d k_a k_b l r z w :=
  let square := glue (mH W X) [a; A; B; b] [(0, 1, k_a); (1, 2, w); (3, 2, k_b)] 0 3 in
  eqq W X a d (chain W X a c d l z) (chain W X a b d square r).

Definition pasted_square_cancellation W X a b A B c d k_a k_b l r z L R L_eq R_eq w w_eq :=
  gencoh pasted_square_parameters
    (pasted_square_cancellation_type (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7)
      (v 8) (v 9) (v 10) (v 11) (v 12) (v 17))
    [W; X; a; b; A; B; c; d; k_a; k_b; l; r; z; L; R; L_eq; R_eq; w; w_eq].

Theorem pasted_square_cancellation_typed Σ Γ W X a b A B c d k_a k_b l r z L R L_eq R_eq w w_eq :
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ a (mapT W X)) -> derivable Σ (j_tm Γ b (mapT W X)) ->
  derivable Σ (j_tm Γ A (mapT W X)) -> derivable Σ (j_tm Γ B (mapT W X)) ->
  derivable Σ (j_tm Γ c (mapT W X)) -> derivable Σ (j_tm Γ d (mapT W X)) ->
  derivable Σ (j_tm Γ k_a (eqm W X a A)) -> derivable Σ (j_tm Γ k_b (eqm W X b B)) ->
  derivable Σ (j_tm Γ l (eqm W X a c)) -> derivable Σ (j_tm Γ r (eqm W X b d)) ->
  derivable Σ (j_tm Γ z (eqm W X c d)) -> derivable Σ (j_tm Γ L (eqm W X A c)) ->
  derivable Σ (j_tm Γ R (eqm W X B d)) ->
  derivable Σ (j_tm Γ L_eq (eqq W X A c L (comparison_span W X a A c k_a l))) ->
  derivable Σ (j_tm Γ R_eq (eqq W X B d R (comparison_span W X b B d k_b r))) ->
  derivable Σ (j_tm Γ w (eqm W X A B)) ->
  derivable Σ (j_tm Γ w_eq (eqq W X A B w (three (mH W X) A c d B L z R))) ->
  derivable Σ (j_tm Γ (pasted_square_cancellation W X a b A B c d k_a k_b l r z L R L_eq R_eq w w_eq)
    (pasted_square_cancellation_type W X a b A B c d k_a k_b l r z w)).
Proof.
  intros W_type X_type a_type b_type A_type B_type c_type d_type ka_type kb_type l_type r_type
    z_type L_type R_type Leq_type Req_type w_type weq_type.
  set (D := tel_ctx pasted_square_parameters).
  set (C := pasted_square_cancellation_type (v 18) (v 17) (v 16) (v 15) (v 14) (v 13) (v 12) (v 11)
    (v 10) (v 9) (v 8) (v 7) (v 6) (v 1)).
  set (args := [w_eq; w; R_eq; L_eq; R; L; z; r; l; k_b; k_a; d; c; B; A; b; a; X; W]).
  change (derivable Σ (j_tm Γ (coh D C args) (C[^ args]))).
  apply (checked_pasting_coherence Σ Γ D C args 40 38).
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - repeat (apply arguments_ext_iff; split; [|assumption]).
    apply arguments_empty_iff. exact (term_context _ _ _ _ W_type).
Qed.
