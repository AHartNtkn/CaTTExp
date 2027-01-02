(* Equalities for composing paths between unary maps. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CoherenceSound ContractionReflexivityTyping CylinderEvaluationPostcomposition
  Presupposition RunSound SubstitutionJudgment TermFormation UnaryArrowTransport.
Import ListNotations.
Local Abbreviation v := var.
Local Definition chain := cylinder_endpoint_chain.
Local Ltac template Σ Γ D C args Wt :=
  let formed := fresh in
  assert (formed : derivable Σ (j_ty D C)) by
    (change Σ with ([] ++ Σ); apply derivable_registry_extension;
      apply (run_sound [] 35 []); [eapply derive; [apply r_empty|apply Forall_nil]|vm_compute; reflexivity]);
  let goal_type := lazymatch goal with |- ?goal_type => goal_type end in
  replace goal_type with (derivable Σ (j_tm Γ (coh D C args) (C[^ args]))) by (lazy; reflexivity);
  apply reflexivity_apply_coherence; [exact formed|apply (coherent_b_sound 27); vm_compute; reflexivity|];
  apply substitution_iff; split; [exact (@type_context _ _ _ formed)|];
  repeat (apply arguments_ext_iff; split; [|assumption]);
  apply arguments_empty_iff; exact (@term_context _ _ _ _ Wt).

Local Definition unary_path_comparison_reverse_parameters :=
  [star; star; mapT (v 0) (v 1); mapT (v 0) (v 1); eqm (v 0) (v 1) (v 2) (v 3); eqm (v 0) (v 1) (v 2) (v 3); eqq (v 0) (v 1) (v 2) (v 3) (v 4) (v 5)].
Definition unary_path_comparison_reverse W X a b p q e :=
  gencoh unary_path_comparison_reverse_parameters
    (eqq (v 0) (v 1) (v 2) (v 3) (v 5) (v 4))
    [W;X;a;b;p;q;e].
Theorem unary_path_comparison_reverse_typed Σ Γ W X a b p q e :
  derivable Σ (j_tm Γ W star) ->
  derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ a (mapT W X)) ->
  derivable Σ (j_tm Γ b (mapT W X)) ->
  derivable Σ (j_tm Γ p (eqm W X a b)) ->
  derivable Σ (j_tm Γ q (eqm W X a b)) ->
  derivable Σ (j_tm Γ e (eqq W X a b p q)) ->
  derivable Σ (j_tm Γ (unary_path_comparison_reverse W X a b p q e)
    (eqq W X a b q p)).
Proof.
  intros typed_W typed_X typed_a typed_b typed_p typed_q typed_e.
  set (D := tel_ctx unary_path_comparison_reverse_parameters).
  set (C := eqq (v 6) (v 5) (v 4) (v 3) (v 1) (v 2)).
  set (args := [e;q;p;b;a;X;W]).
  template Σ Γ D C args typed_W.
Qed.

Local Definition unary_path_associativity_parameters :=
  [star; star; mapT (v 0) (v 1); mapT (v 0) (v 1); mapT (v 0) (v 1); mapT (v 0) (v 1); eqm (v 0) (v 1) (v 2) (v 3); eqm (v 0) (v 1) (v 3) (v 4); eqm (v 0) (v 1) (v 4) (v 5)].
Definition unary_path_associativity W X a b c d p q r :=
  gencoh unary_path_associativity_parameters
    (eqq (v 0) (v 1) (v 2) (v 5) (chain (v 0) (v 1) (v 2) (v 4) (v 5) (chain (v 0) (v 1) (v 2) (v 3) (v 4) (v 6) (v 7)) (v 8)) (chain (v 0) (v 1) (v 2) (v 3) (v 5) (v 6) (chain (v 0) (v 1) (v 3) (v 4) (v 5) (v 7) (v 8))))
    [W;X;a;b;c;d;p;q;r].
Theorem unary_path_associativity_typed Σ Γ W X a b c d p q r :
  derivable Σ (j_tm Γ W star) ->
  derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ a (mapT W X)) ->
  derivable Σ (j_tm Γ b (mapT W X)) ->
  derivable Σ (j_tm Γ c (mapT W X)) ->
  derivable Σ (j_tm Γ d (mapT W X)) ->
  derivable Σ (j_tm Γ p (eqm W X a b)) ->
  derivable Σ (j_tm Γ q (eqm W X b c)) ->
  derivable Σ (j_tm Γ r (eqm W X c d)) ->
  derivable Σ (j_tm Γ (unary_path_associativity W X a b c d p q r)
    (eqq W X a d (chain W X a c d (chain W X a b c p q) r) (chain W X a b d p (chain W X b c d q r)))).
Proof.
  intros typed_W typed_X typed_a typed_b typed_c typed_d typed_p typed_q typed_r.
  set (D := tel_ctx unary_path_associativity_parameters).
  set (C := eqq (v 8) (v 7) (v 6) (v 3) (chain (v 8) (v 7) (v 6) (v 4) (v 3) (chain (v 8) (v 7) (v 6) (v 5) (v 4) (v 2) (v 1)) (v 0)) (chain (v 8) (v 7) (v 6) (v 5) (v 3) (v 2) (chain (v 8) (v 7) (v 5) (v 4) (v 3) (v 1) (v 0)))).
  set (args := [r;q;p;d;c;b;a;X;W]).
  template Σ Γ D C args typed_W.
Qed.

Local Definition unary_path_associativity_reverse_parameters :=
  [star; star; mapT (v 0) (v 1); mapT (v 0) (v 1); mapT (v 0) (v 1); mapT (v 0) (v 1); eqm (v 0) (v 1) (v 2) (v 3); eqm (v 0) (v 1) (v 3) (v 4); eqm (v 0) (v 1) (v 4) (v 5)].
Definition unary_path_associativity_reverse W X a b c d p q r :=
  gencoh unary_path_associativity_reverse_parameters
    (eqq (v 0) (v 1) (v 2) (v 5) (chain (v 0) (v 1) (v 2) (v 3) (v 5) (v 6) (chain (v 0) (v 1) (v 3) (v 4) (v 5) (v 7) (v 8))) (chain (v 0) (v 1) (v 2) (v 4) (v 5) (chain (v 0) (v 1) (v 2) (v 3) (v 4) (v 6) (v 7)) (v 8)))
    [W;X;a;b;c;d;p;q;r].
Theorem unary_path_associativity_reverse_typed Σ Γ W X a b c d p q r :
  derivable Σ (j_tm Γ W star) ->
  derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ a (mapT W X)) ->
  derivable Σ (j_tm Γ b (mapT W X)) ->
  derivable Σ (j_tm Γ c (mapT W X)) ->
  derivable Σ (j_tm Γ d (mapT W X)) ->
  derivable Σ (j_tm Γ p (eqm W X a b)) ->
  derivable Σ (j_tm Γ q (eqm W X b c)) ->
  derivable Σ (j_tm Γ r (eqm W X c d)) ->
  derivable Σ (j_tm Γ (unary_path_associativity_reverse W X a b c d p q r)
    (eqq W X a d (chain W X a b d p (chain W X b c d q r)) (chain W X a c d (chain W X a b c p q) r))).
Proof.
  intros typed_W typed_X typed_a typed_b typed_c typed_d typed_p typed_q typed_r.
  set (D := tel_ctx unary_path_associativity_reverse_parameters).
  set (C := eqq (v 8) (v 7) (v 6) (v 3) (chain (v 8) (v 7) (v 6) (v 5) (v 3) (v 2) (chain (v 8) (v 7) (v 5) (v 4) (v 3) (v 1) (v 0))) (chain (v 8) (v 7) (v 6) (v 4) (v 3) (chain (v 8) (v 7) (v 6) (v 5) (v 4) (v 2) (v 1)) (v 0))).
  set (args := [r;q;p;d;c;b;a;X;W]).
  template Σ Γ D C args typed_W.
Qed.

Local Definition unary_path_tail_congruence_parameters :=
  [star; star; mapT (v 0) (v 1); mapT (v 0) (v 1); mapT (v 0) (v 1); eqm (v 0) (v 1) (v 2) (v 3); eqm (v 0) (v 1) (v 3) (v 4); eqm (v 0) (v 1) (v 3) (v 4); eqq (v 0) (v 1) (v 3) (v 4) (v 6) (v 7)].
Definition unary_path_tail_congruence W X a b c p q r e :=
  gencoh unary_path_tail_congruence_parameters
    (eqq (v 0) (v 1) (v 2) (v 4) (chain (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6)) (chain (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 7)))
    [W;X;a;b;c;p;q;r;e].
Theorem unary_path_tail_congruence_typed Σ Γ W X a b c p q r e :
  derivable Σ (j_tm Γ W star) ->
  derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ a (mapT W X)) ->
  derivable Σ (j_tm Γ b (mapT W X)) ->
  derivable Σ (j_tm Γ c (mapT W X)) ->
  derivable Σ (j_tm Γ p (eqm W X a b)) ->
  derivable Σ (j_tm Γ q (eqm W X b c)) ->
  derivable Σ (j_tm Γ r (eqm W X b c)) ->
  derivable Σ (j_tm Γ e (eqq W X b c q r)) ->
  derivable Σ (j_tm Γ (unary_path_tail_congruence W X a b c p q r e)
    (eqq W X a c (chain W X a b c p q) (chain W X a b c p r))).
Proof.
  intros typed_W typed_X typed_a typed_b typed_c typed_p typed_q typed_r typed_e.
  set (D := tel_ctx unary_path_tail_congruence_parameters).
  set (C := eqq (v 8) (v 7) (v 6) (v 4) (chain (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 2)) (chain (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 1))).
  set (args := [e;r;q;p;c;b;a;X;W]).
  template Σ Γ D C args typed_W.
Qed.

Local Definition unary_path_head_congruence_parameters :=
  [star; star; mapT (v 0) (v 1); mapT (v 0) (v 1); mapT (v 0) (v 1); eqm (v 0) (v 1) (v 2) (v 3); eqm (v 0) (v 1) (v 2) (v 3); eqm (v 0) (v 1) (v 3) (v 4); eqq (v 0) (v 1) (v 2) (v 3) (v 5) (v 6)].
Definition unary_path_head_congruence W X a b c p q r e :=
  gencoh unary_path_head_congruence_parameters
    (eqq (v 0) (v 1) (v 2) (v 4) (chain (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 7)) (chain (v 0) (v 1) (v 2) (v 3) (v 4) (v 6) (v 7)))
    [W;X;a;b;c;p;q;r;e].
Theorem unary_path_head_congruence_typed Σ Γ W X a b c p q r e :
  derivable Σ (j_tm Γ W star) ->
  derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ a (mapT W X)) ->
  derivable Σ (j_tm Γ b (mapT W X)) ->
  derivable Σ (j_tm Γ c (mapT W X)) ->
  derivable Σ (j_tm Γ p (eqm W X a b)) ->
  derivable Σ (j_tm Γ q (eqm W X a b)) ->
  derivable Σ (j_tm Γ r (eqm W X b c)) ->
  derivable Σ (j_tm Γ e (eqq W X a b p q)) ->
  derivable Σ (j_tm Γ (unary_path_head_congruence W X a b c p q r e)
    (eqq W X a c (chain W X a b c p r) (chain W X a b c q r))).
Proof.
  intros typed_W typed_X typed_a typed_b typed_c typed_p typed_q typed_r typed_e.
  set (D := tel_ctx unary_path_head_congruence_parameters).
  set (C := eqq (v 8) (v 7) (v 6) (v 4) (chain (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 1)) (chain (v 8) (v 7) (v 6) (v 5) (v 4) (v 2) (v 1))).
  set (args := [e;r;q;p;c;b;a;X;W]).
  template Σ Γ D C args typed_W.
Qed.
