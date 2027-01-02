(* Cancel the coordinate approach and its reverse in a posted inverse return. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CoherenceSound ContractionReflexivityTyping CylinderEvaluationPostcomposition
  EndpointPathNormalForms GenericTemplateInstantiation PasteSubstitution Presupposition RunSound
  SubstitutionJudgment TermFormation UnaryArrowTransport.
Import ListNotations.
Local Abbreviation v := var.
Local Abbreviation chain := cylinder_endpoint_chain.
Local Abbreviation reverse := reverse_map_equality.
Section Pasting.
Context (W C a b c d e z alpha gamma eta theta beta raw computed : tm).
Local Definition prefix := chain W C a b c alpha gamma.
Local Definition inverse_approach := chain W C c d e (reverse W C d c eta) (reverse W C e d theta).
Definition inverse_coordinate_posting_input :=
  eqq W C a z raw (chain W C a c z prefix (chain W C c e z inverse_approach computed)).
Definition inverse_coordinate_posting_reduction :=
  eqq W C e z computed (three_endpoint_paths W C z c d e beta eta theta).
Definition inverse_coordinate_posting_type :=
  eqq W C a z raw (three_endpoint_paths W C z c b a beta gamma alpha).
End Pasting.
Local Definition parameters :=
  [star;star;mapT (v 0) (v 1);mapT (v 0) (v 1);mapT (v 0) (v 1);mapT (v 0) (v 1);mapT (v 0) (v 1);mapT (v 0) (v 1);
   eqm (v 0) (v 1) (v 2) (v 3);eqm (v 0) (v 1) (v 3) (v 4);
   eqm (v 0) (v 1) (v 5) (v 4);eqm (v 0) (v 1) (v 6) (v 5);eqm (v 0) (v 1) (v 4) (v 7);
   eqm (v 0) (v 1) (v 2) (v 7);eqm (v 0) (v 1) (v 6) (v 7);
   inverse_coordinate_posting_input (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) (v 9) (v 10) (v 11) (v 13) (v 14);
   inverse_coordinate_posting_reduction (v 0) (v 1) (v 4) (v 5) (v 6) (v 7) (v 10) (v 11) (v 12) (v 14)].
Local Definition goal :=
  inverse_coordinate_posting_type (v 0) (v 1) (v 2) (v 3) (v 4) (v 7) (v 8) (v 9) (v 12) (v 13).
Definition inverse_coordinate_posting W C a b c d e z alpha gamma eta theta beta raw computed comparison reduction :=
  gencoh parameters goal [W;C;a;b;c;d;e;z;alpha;gamma;eta;theta;beta;raw;computed;comparison;reduction].
Local Lemma empty : derivable [] (j_ctx []).
Proof. eapply derive; [apply r_empty|constructor]. Qed.
Local Lemma frame_formed : derivable [] (j_ctx (tel_ctx parameters)).
Proof. apply (run_sound [] 60 [] _ empty). vm_compute. reflexivity. Qed.
Local Lemma goal_formed : derivable [] (j_ty (tel_ctx parameters) (lower_ty (length parameters) goal)).
Proof. apply (run_at_sound [] 50 65 _ _ frame_formed). vm_compute. reflexivity. Qed.
Local Lemma goal_coherent : coherent (tel_ctx parameters) (lower_ty (length parameters) goal).
Proof. apply (coherent_b_sound 55). vm_compute. reflexivity. Qed.

Theorem inverse_coordinate_posting_typed Σ Γ W C a b c d e z alpha gamma eta theta beta raw computed comparison reduction :
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ C star) ->
  derivable Σ (j_tm Γ a (mapT W C)) -> derivable Σ (j_tm Γ b (mapT W C)) ->
  derivable Σ (j_tm Γ c (mapT W C)) -> derivable Σ (j_tm Γ d (mapT W C)) ->
  derivable Σ (j_tm Γ e (mapT W C)) -> derivable Σ (j_tm Γ z (mapT W C)) ->
  derivable Σ (j_tm Γ alpha (eqm W C a b)) -> derivable Σ (j_tm Γ gamma (eqm W C b c)) ->
  derivable Σ (j_tm Γ eta (eqm W C d c)) -> derivable Σ (j_tm Γ theta (eqm W C e d)) ->
  derivable Σ (j_tm Γ beta (eqm W C c z)) ->
  derivable Σ (j_tm Γ raw (eqm W C a z)) -> derivable Σ (j_tm Γ computed (eqm W C e z)) ->
  derivable Σ (j_tm Γ comparison (inverse_coordinate_posting_input W C a b c d e z alpha gamma eta theta raw computed)) ->
  derivable Σ (j_tm Γ reduction (inverse_coordinate_posting_reduction W C c d e z eta theta beta computed)) ->
  derivable Σ (j_tm Γ (inverse_coordinate_posting W C a b c d e z alpha gamma eta theta beta raw computed comparison reduction)
    (inverse_coordinate_posting_type W C a b c z alpha gamma beta raw)).
Proof.
  intros Wt Ct atype bt ct dt et zt alpha_t gamma_t eta_t theta_t beta_t raw_t computed_t comparison_t reduction_t.
  set (F := tel_ctx parameters).
  set (A := lower_ty (length parameters) goal).
  set (args := [reduction;comparison;computed;raw;beta;theta;eta;gamma;alpha;z;e;d;c;b;a;C;W]).
  assert (instance : A[^args] = inverse_coordinate_posting_type W C a b c z alpha gamma beta raw).
  { reflexivity. }
  rewrite <- instance. change (derivable Σ (j_tm Γ (coh F A args) (A[^args]))).
  pose proof (derivable_registry_extension [] Σ _ goal_formed) as formed.
  apply reflexivity_apply_coherence; [exact formed|exact goal_coherent|].
  apply substitution_iff. split; [exact (type_context _ _ _ formed)|].
  repeat (apply arguments_ext_iff; split; [|assumption]).
  apply arguments_empty_iff. exact (term_context _ _ _ _ Wt).
Qed.
