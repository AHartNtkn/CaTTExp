(* Appending the identity gives a comparison of unary map paths. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CoherenceSound ContractionReflexivityTyping CylinderEvaluationPostcomposition
  Presupposition RunSound SubstitutionJudgment TermFormation.
Import ListNotations.
Local Abbreviation v := var.
Local Definition parameters :=
  [star;star;mapT (v 0) (v 1);mapT (v 0) (v 1);eqm (v 0) (v 1) (v 2) (v 3)].
Local Definition result W X a b h :=
  eqq W X a b h (cylinder_endpoint_chain W X a b b h (reflT (mapT W X) b)).
Definition unary_path_append_identity W X a b h :=
  gencoh parameters (result (v 0) (v 1) (v 2) (v 3) (v 4)) [W;X;a;b;h].
Theorem unary_path_append_identity_typed Σ Γ W X a b h :
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ a (mapT W X)) -> derivable Σ (j_tm Γ b (mapT W X)) ->
  derivable Σ (j_tm Γ h (eqm W X a b)) ->
  derivable Σ (j_tm Γ (unary_path_append_identity W X a b h) (result W X a b h)).
Proof.
  intros Wt Xt atype btype ht.
  set (D := tel_ctx parameters).
  set (C := result (v 4) (v 3) (v 2) (v 1) (v 0)).
  set (args := [h;b;a;X;W]).
  assert (formed : derivable Σ (j_ty D C)).
  { change Σ with ([] ++ Σ). apply derivable_registry_extension.
    apply (run_sound [] 29 []); [eapply derive; [apply r_empty|apply Forall_nil]|].
    vm_compute. reflexivity. }
  change (derivable Σ (j_tm Γ (coh D C args) (C[^ args]))).
  apply reflexivity_apply_coherence; [exact formed|apply (coherent_b_sound 20); vm_compute; reflexivity|].
  apply substitution_iff; split; [exact (type_context _ _ _ formed)|].
  repeat (apply arguments_ext_iff; split; [|assumption]).
  apply arguments_empty_iff. exact (term_context _ _ _ _ Wt).
Qed.
