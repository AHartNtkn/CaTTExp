(* The left comparison of the pullback comma cancels the projected source beta. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CoherenceSound ContractionReflexivityTyping PullbackSquarePastingLaws Presupposition
  RunSound SubstitutionJudgment TermFormation UnaryArrowTransport.
Import ListNotations.
Local Abbreviation v := var.

Definition pullback_source_path W U E X k e p c a h d :=
  let A := thenm W U E k e in
  let a_X := thenm W E X a p in let A_X := thenm W E X A p in
  let prefixed := thenm W U X k (thenm U E X e p) in
  let beta := span (mH W E) c A a h d in
  let inverse := reverse_map_equality W E A a beta in
  let step := term (postc (Cel (Hm W E a A) inverse) X p) in
  glue (mH W X) [a_X; A_X; prefixed; a_X]
    [(0, 1, step); (1, 2, assoc3 W U E X k e p); (2, 3, Lc W U E X k e p c a h d)] 0 3.

Definition pullback_source_path_cancellation_type W U E X k e p c a h d :=
  let start := thenm W E X a p in
  eqq W X start start (pullback_source_path W U E X k e p c a h d) (reflT (mapT W X) start).

Definition pullback_source_path_cancellation W U E X k e p c a h d :=
  gencoh PullbackSquarePastingLaws.parameters
    (pullback_source_path_cancellation_type (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) (v 9) (v 10))
    [W; U; E; X; k; e; p; c; a; h; d].

Local Lemma empty_context : derivable [] (j_ctx []).
Proof. eapply derive; [apply r_empty|constructor]. Qed.

Theorem pullback_source_path_cancellation_typed Σ Γ W U E X k e p c a h d :
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ U star) ->
  derivable Σ (j_tm Γ E star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ k (mapT W U)) -> derivable Σ (j_tm Γ e (mapT U E)) ->
  derivable Σ (j_tm Γ p (mapT E X)) -> derivable Σ (j_tm Γ c (mapT W E)) ->
  derivable Σ (j_tm Γ a (mapT W E)) -> derivable Σ (j_tm Γ h (eqm W E c (thenm W U E k e))) ->
  derivable Σ (j_tm Γ d (eqm W E c a)) ->
  derivable Σ (j_tm Γ (pullback_source_path_cancellation W U E X k e p c a h d)
    (pullback_source_path_cancellation_type W U E X k e p c a h d)).
Proof.
  intros W_type U_type E_type X_type k_type e_type p_type c_type a_type h_type d_type.
  set (D := tel_ctx PullbackSquarePastingLaws.parameters).
  set (C := pullback_source_path_cancellation_type (v 10) (v 9) (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0)).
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
