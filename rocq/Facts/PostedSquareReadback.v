(* Read a posted square after cancelling the final map readback. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CoherenceSound ContractionReflexivityTyping CylinderEvaluationPostcomposition
  Presupposition RunSound SubstitutionJudgment TermFormation UnaryArrowTransport.
Import ListNotations.
Local Abbreviation v := var.
Local Definition chain := cylinder_endpoint_chain.
Local Definition post W X Y a b p h := term (postc (Cel (Hm W X a b) h) Y p).

Section Readback.
Context (W H B p a b c d e first middle last beta : tm).
Local Definition backwards := reverse_map_equality W H d c last.
Local Definition alpha := chain W H a c d (chain W H a b c first middle) backwards.
Local Definition pow := thenm W H B a p.
Local Definition bp := thenm W H B b p.
Local Definition cp := thenm W H B c p.
Local Definition dp := thenm W H B d p.
Local Definition from := chain W B pow dp e (post W H B a d p alpha)
  (chain W B dp cp e (post W H B d c p last) beta).
Local Definition into := chain W B pow bp e (post W H B a b p first)
  (chain W B bp cp e (post W H B b c p middle) beta).
Definition posted_square_readback_type := eqq W B pow e from into.
End Readback.

Local Definition parameters :=
  [star;star;star;mapT (v 1) (v 2);
   mapT (v 0) (v 1);mapT (v 0) (v 1);mapT (v 0) (v 1);mapT (v 0) (v 1);mapT (v 0) (v 2);
   eqm (v 0) (v 1) (v 4) (v 5);eqm (v 0) (v 1) (v 5) (v 6);eqm (v 0) (v 1) (v 7) (v 6);
   eqm (v 0) (v 2) (thenm (v 0) (v 1) (v 2) (v 6) (v 3)) (v 8)].
Definition posted_square_readback W H B p a b c d e first middle last beta :=
  gencoh parameters (posted_square_readback_type (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7)
    (v 8) (v 9) (v 10) (v 11) (v 12)) [W;H;B;p;a;b;c;d;e;first;middle;last;beta].
Theorem posted_square_readback_typed Σ Γ W H B p a b c d e first middle last beta :
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ H star) -> derivable Σ (j_tm Γ B star) ->
  derivable Σ (j_tm Γ p (mapT H B)) ->
  derivable Σ (j_tm Γ a (mapT W H)) -> derivable Σ (j_tm Γ b (mapT W H)) ->
  derivable Σ (j_tm Γ c (mapT W H)) -> derivable Σ (j_tm Γ d (mapT W H)) ->
  derivable Σ (j_tm Γ e (mapT W B)) ->
  derivable Σ (j_tm Γ first (eqm W H a b)) -> derivable Σ (j_tm Γ middle (eqm W H b c)) ->
  derivable Σ (j_tm Γ last (eqm W H d c)) ->
  derivable Σ (j_tm Γ beta (eqm W B (thenm W H B c p) e)) ->
  derivable Σ (j_tm Γ (posted_square_readback W H B p a b c d e first middle last beta)
    (posted_square_readback_type W H B p a b c d e first middle last beta)).
Proof.
  intros Wt Ht Bt pt atype btype ctype dt et first_t middle_t last_t beta_t.
  set (D := tel_ctx parameters).
  set (C := posted_square_readback_type (v 12) (v 11) (v 10) (v 9) (v 8) (v 7) (v 6) (v 5)
    (v 4) (v 3) (v 2) (v 1) (v 0)).
  set (args := [beta;last;middle;first;e;d;c;b;a;p;B;H;W]).
  assert (formed : derivable Σ (j_ty D C)).
  { change Σ with ([] ++ Σ). apply derivable_registry_extension.
    apply (run_sound [] 45 []); [eapply derive; [apply r_empty|apply Forall_nil]|].
    vm_compute. reflexivity. }
  let goal_type := lazymatch goal with |- ?goal_type => goal_type end in
  replace goal_type with (derivable Σ (j_tm Γ (coh D C args) (C[^ args]))) by (lazy; reflexivity).
  apply reflexivity_apply_coherence; [exact formed|apply (coherent_b_sound 38); vm_compute; reflexivity|].
  apply substitution_iff; split; [exact (type_context _ _ _ formed)|].
  repeat (apply arguments_ext_iff; split; [|assumption]).
  apply arguments_empty_iff. exact (term_context _ _ _ _ Wt).
Qed.
