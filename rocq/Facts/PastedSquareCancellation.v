(* Removing the two associators and the right projection from a pasted square. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CoherenceSound ContractionReflexivityTyping Presupposition
  RunSound SubstitutionJudgment TermFormation.
Import ListNotations.
Local Abbreviation v := var.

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

Local Lemma empty_context : derivable [] (j_ctx []).
Proof. eapply derive; [apply r_empty|constructor]. Qed.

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
  assert (formed : derivable Σ (j_ty D C)).
  { change Σ with ([] ++ Σ). apply derivable_registry_extension.
    apply (run_sound [] 40 [] _ empty_context). vm_compute. reflexivity. }
  change (derivable Σ (j_tm Γ (coh D C args) (C[^ args]))).
  apply reflexivity_apply_coherence; [exact formed| |].
  - apply (coherent_b_sound 38). vm_compute. reflexivity.
  - apply substitution_iff. split; [exact (type_context _ _ _ formed)|].
    repeat (apply arguments_ext_iff; split; [|assumption]).
    apply arguments_empty_iff. exact (term_context _ _ _ _ W_type).
Qed.
