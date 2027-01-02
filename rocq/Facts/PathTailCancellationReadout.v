(* Cancel an attached endpoint path inside a forward comparison. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CoherenceSound ContractionReflexivityTyping CylinderEvaluationPostcomposition
  Presupposition RunSound SubstitutionJudgment TermFormation UnaryArrowTransport.
Import ListNotations.
Local Abbreviation v := var.
Local Definition chain := cylinder_endpoint_chain.

Definition path_tail_cancellation_readout_type W X n a b d prefix original forward attached :=
  eqq W X n b (chain W X n a b prefix original)
    (chain W X n d b (chain W X n a d prefix forward) (reverse_map_equality W X b d attached)).

Local Definition parameters :=
  [star; star; mapT (v 0) (v 1); mapT (v 0) (v 1); mapT (v 0) (v 1); mapT (v 0) (v 1);
    eqm (v 0) (v 1) (v 2) (v 3); eqm (v 0) (v 1) (v 3) (v 4);
    eqm (v 0) (v 1) (v 3) (v 5); eqm (v 0) (v 1) (v 4) (v 5);
    eqq (v 0) (v 1) (v 3) (v 5) (chain (v 0) (v 1) (v 3) (v 4) (v 5) (v 7) (v 9)) (v 8)].

Definition path_tail_cancellation_readout W X n a b d prefix original forward attached comparison :=
  gencoh parameters (path_tail_cancellation_readout_type (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) (v 9))
    [W;X;n;a;b;d;prefix;original;forward;attached;comparison].

Theorem path_tail_cancellation_readout_typed Σ Γ W X n a b d prefix original forward attached comparison :
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ n (mapT W X)) -> derivable Σ (j_tm Γ a (mapT W X)) ->
  derivable Σ (j_tm Γ b (mapT W X)) -> derivable Σ (j_tm Γ d (mapT W X)) ->
  derivable Σ (j_tm Γ prefix (eqm W X n a)) -> derivable Σ (j_tm Γ original (eqm W X a b)) ->
  derivable Σ (j_tm Γ forward (eqm W X a d)) -> derivable Σ (j_tm Γ attached (eqm W X b d)) ->
  derivable Σ (j_tm Γ comparison (eqq W X a d (chain W X a b d original attached) forward)) ->
  derivable Σ (j_tm Γ (path_tail_cancellation_readout W X n a b d prefix original forward attached comparison)
    (path_tail_cancellation_readout_type W X n a b d prefix original forward attached)).
Proof.
  intros Wt Xt nt atype bt dt pt ot ft tt ht.
  set (D := tel_ctx parameters).
  set (C := path_tail_cancellation_readout_type (v 10) (v 9) (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 2) (v 1)).
  set (args := [comparison;attached;forward;original;prefix;d;b;a;n;X;W]).
  assert (formed : derivable Σ (j_ty D C)).
  { change Σ with ([] ++ Σ). apply derivable_registry_extension.
    apply (run_sound [] 35 []); [eapply derive; [apply r_empty|apply Forall_nil]|].
    vm_compute. reflexivity. }
  let goal_type := lazymatch goal with |- ?goal_type => goal_type end in
  replace goal_type with (derivable Σ (j_tm Γ (coh D C args) (C[^ args]))) by (lazy; reflexivity).
  apply reflexivity_apply_coherence; [exact formed|apply (coherent_b_sound 32); vm_compute; reflexivity|].
  apply substitution_iff. split; [exact (type_context _ _ _ formed)|].
  repeat (apply arguments_ext_iff; split; [|assumption]).
  apply arguments_empty_iff. exact (term_context _ _ _ _ Wt).
Qed.
