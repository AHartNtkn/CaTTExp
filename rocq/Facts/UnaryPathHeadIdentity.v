(* A reflexive comparison in the head of a composite path acts by reflexivity. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CoherenceSound ContractionReflexivityTyping CylinderEvaluationPostcomposition
  Presupposition RunSound SubstitutionJudgment TermFormation UnaryPathAlgebra.
Import ListNotations.
Local Abbreviation v := var.
Local Definition parameters :=
  [star;star;mapT (v 0) (v 1);mapT (v 0) (v 1);mapT (v 0) (v 1);
    eqm (v 0) (v 1) (v 2) (v 3);eqm (v 0) (v 1) (v 3) (v 4);
    eqq (v 0) (v 1) (v 2) (v 3) (v 5) (v 5);
    eqT (eqq (v 0) (v 1) (v 2) (v 3) (v 5) (v 5)) (v 7) (reflT (eqm (v 0) (v 1) (v 2) (v 3)) (v 5))].

Definition unary_path_head_identity_type W X a b c p r e :=
  let composed := cylinder_endpoint_chain W X a b c p r in
  eqT (eqq W X a c composed composed)
    (unary_path_head_congruence W X a b c p p r e) (reflT (eqm W X a c) composed).

Definition unary_path_head_identity W X a b c p r e identity :=
  gencoh parameters (unary_path_head_identity_type (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7))
    [W;X;a;b;c;p;r;e;identity].

Theorem unary_path_head_identity_typed Σ Γ W X a b c p r e identity :
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ a (mapT W X)) -> derivable Σ (j_tm Γ b (mapT W X)) ->
  derivable Σ (j_tm Γ c (mapT W X)) -> derivable Σ (j_tm Γ p (eqm W X a b)) ->
  derivable Σ (j_tm Γ r (eqm W X b c)) -> derivable Σ (j_tm Γ e (eqq W X a b p p)) ->
  derivable Σ (j_tm Γ identity (eqT (eqq W X a b p p) e (reflT (eqm W X a b) p))) ->
  derivable Σ (j_tm Γ (unary_path_head_identity W X a b c p r e identity) (unary_path_head_identity_type W X a b c p r e)).
Proof.
  intros Wt Xt atype bt ct pt rt et it.
  set (D := tel_ctx parameters).
  set (C := unary_path_head_identity_type (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 2) (v 1)).
  set (args := [identity;e;r;p;c;b;a;X;W]).
  assert (formed : derivable Σ (j_ty D C)).
  { change Σ with ([] ++ Σ). apply derivable_registry_extension.
    apply (run_sound [] 32 []); [eapply derive; [apply r_empty|apply Forall_nil]|].
    vm_compute. reflexivity. }
  let goal_type := lazymatch goal with |- ?goal_type => goal_type end in
  replace goal_type with (derivable Σ (j_tm Γ (coh D C args) (C[^ args]))) by (lazy; reflexivity).
  apply reflexivity_apply_coherence; [exact formed|apply (coherent_b_sound 28); vm_compute; reflexivity|].
  apply substitution_iff. split; [exact (type_context _ _ _ formed)|].
  repeat (apply arguments_ext_iff; split; [|assumption]).
  apply arguments_empty_iff. exact (term_context _ _ _ _ Wt).
Qed.
