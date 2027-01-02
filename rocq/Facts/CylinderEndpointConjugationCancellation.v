(* Compose an evaluated endpoint with its target normalization. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CoherenceSound ContractionReflexivityTyping CylinderEvaluationPostcomposition
  Presupposition RunSound SubstitutionJudgment TermFormation UnaryArrowTransport.
Import ListNotations.
Local Abbreviation v := var.
Local Definition chain := cylinder_endpoint_chain.
Definition cylinder_endpoint_conjugation_cancellation_type W X a b c p l r :=
  eqq W X a c (chain W X a b c p r) l.
Local Definition parameters :=
  [star;star;mapT (v 0) (v 1);mapT (v 0) (v 1);mapT (v 0) (v 1);
    eqm (v 0) (v 1) (v 2) (v 3);eqm (v 0) (v 1) (v 2) (v 4);eqm (v 0) (v 1) (v 3) (v 4);
    eqq (v 0) (v 1) (v 2) (v 3) (v 5)
      (chain (v 0) (v 1) (v 2) (v 4) (v 3) (v 6)
        (reverse_map_equality (v 0) (v 1) (v 3) (v 4) (v 7)))].
Definition cylinder_endpoint_conjugation_cancellation W X a b c p l r same :=
  gencoh parameters
    (cylinder_endpoint_conjugation_cancellation_type (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7))
    [W;X;a;b;c;p;l;r;same].

Theorem cylinder_endpoint_conjugation_cancellation_typed Σ Γ W X a b c p l r same :
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ a (mapT W X)) -> derivable Σ (j_tm Γ b (mapT W X)) ->
  derivable Σ (j_tm Γ c (mapT W X)) -> derivable Σ (j_tm Γ p (eqm W X a b)) ->
  derivable Σ (j_tm Γ l (eqm W X a c)) -> derivable Σ (j_tm Γ r (eqm W X b c)) ->
  derivable Σ (j_tm Γ same (eqq W X a b p (chain W X a c b l (reverse_map_equality W X b c r)))) ->
  derivable Σ (j_tm Γ (cylinder_endpoint_conjugation_cancellation W X a b c p l r same)
    (cylinder_endpoint_conjugation_cancellation_type W X a b c p l r)).
Proof.
  intros Wt Xt atype btype ct pt lt rt same_t.
  set (D := tel_ctx parameters).
  set (C := cylinder_endpoint_conjugation_cancellation_type (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 2) (v 1)).
  set (args := [same;r;l;p;c;b;a;X;W]).
  assert (formed : derivable Σ (j_ty D C)).
  { change Σ with ([] ++ Σ). apply derivable_registry_extension.
    apply (run_sound [] 36 []); [eapply derive; [apply r_empty|constructor]|].
    vm_compute. reflexivity. }
  replace (cylinder_endpoint_conjugation_cancellation_type W X a b c p l r) with (C[^ args])
    by (vm_compute; reflexivity).
  replace (cylinder_endpoint_conjugation_cancellation W X a b c p l r same)
    with (coh D C args) by (vm_compute; reflexivity).
  apply reflexivity_apply_coherence; [exact formed|apply (coherent_b_sound 27); vm_compute; reflexivity|].
  apply substitution_iff. split; [exact (type_context _ _ _ formed)|].
  repeat (apply arguments_ext_iff; split; [|assumption]).
  apply arguments_empty_iff. exact (term_context _ _ _ _ Wt).
Qed.
