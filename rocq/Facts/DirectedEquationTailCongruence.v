(* Replace the last comparison of a directed-arrow equation chain. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CoherenceSound ContractionReflexivityTyping DirectedArrowEquality
  Presupposition RunSound SubstitutionJudgment TermFormation.
Import ListNotations.
Local Abbreviation v := var.
Local Definition parameters s :=
  let T := cellT s (v 0) (v 1) (v 2) (v 3) in
  [star;star;mapT (v 0) (v 1);mapT (v 0) (v 1);T;T;T;
    eqT T (v 4) (v 5);eqT T (v 5) (v 6);eqT T (v 5) (v 6);eqT (eqT T (v 5) (v 6)) (v 8) (v 9)].
Definition directed_equation_tail_congruence_type s W X a b x y z p q r :=
  let chain := directed_arrow_equality_chain Cocart s W X a b x y z p in
  eqT (eqT (cellT s W X a b) x z) (chain q) (chain r).
Definition directed_equation_tail_congruence s W X a b x y z p q r h :=
  gencoh (parameters s) (directed_equation_tail_congruence_type s (v 0) (v 1) (v 2) (v 3)
    (v 4) (v 5) (v 6) (v 7) (v 8) (v 9)) [W;X;a;b;x;y;z;p;q;r;h].

Theorem directed_equation_tail_congruence_typed Σ Γ s W X a b x y z p q r h :
  let T := cellT s W X a b in
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ a (mapT W X)) -> derivable Σ (j_tm Γ b (mapT W X)) ->
  derivable Σ (j_tm Γ x T) -> derivable Σ (j_tm Γ y T) -> derivable Σ (j_tm Γ z T) ->
  derivable Σ (j_tm Γ p (eqT T x y)) -> derivable Σ (j_tm Γ q (eqT T y z)) ->
  derivable Σ (j_tm Γ r (eqT T y z)) -> derivable Σ (j_tm Γ h (eqT (eqT T y z) q r)) ->
  derivable Σ (j_tm Γ (directed_equation_tail_congruence s W X a b x y z p q r h)
    (directed_equation_tail_congruence_type s W X a b x y z p q r)).
Proof.
  intros T Wt Xt atype btype xt yt zt pt qt rt ht.
  set (D := tel_ctx (parameters s)).
  set (C := directed_equation_tail_congruence_type s (v 10) (v 9) (v 8) (v 7) (v 6) (v 5)
    (v 4) (v 3) (v 2) (v 1)).
  set (args := [h;r;q;p;z;y;x;b;a;X;W]).
  assert (formed : derivable Σ (j_ty D C)).
  { change Σ with ([] ++ Σ). apply derivable_registry_extension.
    apply (run_sound [] 35 []); [eapply derive; [apply r_empty|constructor]|].
    destruct s; vm_compute; reflexivity. }
  replace (directed_equation_tail_congruence_type s W X a b x y z p q r) with (C[^ args])
    by (destruct s; vm_compute; reflexivity).
  replace (directed_equation_tail_congruence s W X a b x y z p q r h)
    with (coh D C args) by (destruct s; vm_compute; reflexivity).
  apply reflexivity_apply_coherence; [exact formed| |].
  - apply (coherent_b_sound 24). destruct s; vm_compute; reflexivity.
  - apply substitution_iff. split; [exact (type_context _ _ _ formed)|].
    destruct s; repeat (apply arguments_ext_iff; split; [|assumption]);
      apply arguments_empty_iff; exact (term_context _ _ _ _ Wt).
Qed.
