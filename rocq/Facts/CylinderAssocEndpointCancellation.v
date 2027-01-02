(* Move a normalized associator boundary into the right-hand posting frame. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CoherenceSound ContractionReflexivityTyping CylinderEvaluationPostcomposition
  Presupposition RunSound SubstitutionJudgment TermFormation UnaryArrowTransport.
Import ListNotations.
Local Abbreviation v := var.
Local Definition chain := cylinder_endpoint_chain.
Local Lemma empty_context : derivable [] (j_ctx []).
Proof. eapply derive; [apply r_empty|constructor]. Qed.
Local Definition reassociated W X a b c d e i j k r :=
  chain W X a d e (chain W X a b d i (chain W X b c d j k)) (reverse_map_equality W X e d r).
Definition cylinder_assoc_endpoint_cancellation_type W X a b c d e i j k r p :=
  eqq W X a d (chain W X a e d p r) (chain W X a c d (chain W X a b c i j) k).
Local Definition assoc_parameters :=
  [star; star; mapT (v 0) (v 1); mapT (v 0) (v 1); mapT (v 0) (v 1); mapT (v 0) (v 1); mapT (v 0) (v 1);
   eqm (v 0) (v 1) (v 2) (v 3); eqm (v 0) (v 1) (v 3) (v 4); eqm (v 0) (v 1) (v 4) (v 5);
   eqm (v 0) (v 1) (v 6) (v 5); eqm (v 0) (v 1) (v 2) (v 6);
   eqq (v 0) (v 1) (v 2) (v 6) (v 11)
     (reassociated (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) (v 9) (v 10))].
Local Definition assoc_template :=
  cylinder_assoc_endpoint_cancellation_type (v 12) (v 11) (v 10) (v 9) (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 2) (v 1).
Definition cylinder_assoc_endpoint_cancellation W X a b c d e i j k r p h :=
  coh (tel_ctx assoc_parameters) assoc_template [h; p; r; k; j; i; e; d; c; b; a; X; W].
Theorem cylinder_assoc_endpoint_cancellation_typed Σ Γ W X a b c d e i j k r p h :
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ a (mapT W X)) -> derivable Σ (j_tm Γ b (mapT W X)) ->
  derivable Σ (j_tm Γ c (mapT W X)) -> derivable Σ (j_tm Γ d (mapT W X)) ->
  derivable Σ (j_tm Γ e (mapT W X)) ->
  derivable Σ (j_tm Γ i (eqm W X a b)) -> derivable Σ (j_tm Γ j (eqm W X b c)) ->
  derivable Σ (j_tm Γ k (eqm W X c d)) -> derivable Σ (j_tm Γ r (eqm W X e d)) ->
  derivable Σ (j_tm Γ p (eqm W X a e)) ->
  derivable Σ (j_tm Γ h (eqq W X a e p (reassociated W X a b c d e i j k r))) ->
  derivable Σ (j_tm Γ (cylinder_assoc_endpoint_cancellation W X a b c d e i j k r p h)
    (cylinder_assoc_endpoint_cancellation_type W X a b c d e i j k r p)).
Proof.
  intros Wt Xt atype bt ct dt et it jt kt rt pt ht.
  assert (formed : derivable Σ (j_ty (tel_ctx assoc_parameters) assoc_template)).
  { change Σ with ([] ++ Σ). apply derivable_registry_extension.
    apply (run_sound [] 42 [] _ empty_context). vm_compute; reflexivity. }
  change (derivable Σ (j_tm Γ (coh (tel_ctx assoc_parameters) assoc_template [h; p; r; k; j; i; e; d; c; b; a; X; W])
    (assoc_template[^ [h; p; r; k; j; i; e; d; c; b; a; X; W]]))).
  apply reflexivity_apply_coherence; [exact formed| |].
  - apply (coherent_b_sound 38); vm_compute; reflexivity.
  - apply substitution_iff. split; [exact (type_context _ _ _ formed)|].
    repeat (apply arguments_ext_iff; split; [|assumption]); apply arguments_empty_iff; exact (term_context _ _ _ _ Wt).
Qed.
