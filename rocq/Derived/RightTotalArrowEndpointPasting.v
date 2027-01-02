(* Normalize the target of the total arrow through its canonical and natural coordinates. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CoherenceSound ContractionReflexivityTyping CylinderEvaluationPostcomposition
  EndpointPathNormalForms Presupposition RunSound SubstitutionJudgment TermFormation.
Import ListNotations.
Local Abbreviation v := var.

Section Target.
Context (W H B S f leg p source target beta ret natural_beta : tm).
Local Definition flat := thenm W B S (thenm W H B f leg) p.
Local Definition carried := thenm H B S leg p.
Local Definition nested := thenm W H S f carried.
Local Definition old := thenm W H S f source.
Local Definition along := assoc3 W H B S f leg p.
Local Definition whisk := wh W H S f carried source beta.
Local Definition keep D x := reflT (mapT D S) x.
Local Definition before :=
  three_endpoint_paths W S old old nested flat (wh W H S f source source (keep H source)) whisk along.
Local Definition returned :=
  three_endpoint_paths W S target old nested flat ret (wh W H S f carried source natural_beta) along.
Local Definition left := cylinder_endpoint_chain W S flat old target before ret.
Local Definition right := cylinder_endpoint_chain W S flat target target returned (keep W target).

Definition total_arrow_target_pasting_type := eqq W S flat target left right.
End Target.

Local Definition parameters :=
  [star;star;star;star;mapT (v 0) (v 1);mapT (v 1) (v 2);mapT (v 2) (v 3);
   mapT (v 1) (v 3);mapT (v 0) (v 3);
   eqm (v 1) (v 3) (thenm (v 1) (v 2) (v 3) (v 5) (v 6)) (v 7);
   eqm (v 0) (v 3) (thenm (v 0) (v 1) (v 3) (v 4) (v 7)) (v 8);
   eqm (v 1) (v 3) (thenm (v 1) (v 2) (v 3) (v 5) (v 6)) (v 7);
   eqq (v 1) (v 3) (thenm (v 1) (v 2) (v 3) (v 5) (v 6)) (v 7) (v 11) (v 9)].
Local Definition goal :=
  total_arrow_target_pasting_type (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) (v 9) (v 10) (v 11).
Definition total_arrow_target_pasting W H B S f leg p source target beta ret natural_beta same :=
  gencoh parameters goal [W;H;B;S;f;leg;p;source;target;beta;ret;natural_beta;same].

Local Lemma empty : derivable [] (j_ctx []).
Proof. eapply derive; [apply r_empty|constructor]. Qed.

Theorem total_arrow_target_pasting_typed Σ Γ W H B S f leg p source target beta ret natural_beta same :
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ H star) -> derivable Σ (j_tm Γ B star) ->
  derivable Σ (j_tm Γ S star) -> derivable Σ (j_tm Γ f (mapT W H)) ->
  derivable Σ (j_tm Γ leg (mapT H B)) -> derivable Σ (j_tm Γ p (mapT B S)) ->
  derivable Σ (j_tm Γ source (mapT H S)) -> derivable Σ (j_tm Γ target (mapT W S)) ->
  derivable Σ (j_tm Γ beta (eqm H S (thenm H B S leg p) source)) ->
  derivable Σ (j_tm Γ ret (eqm W S (thenm W H S f source) target)) ->
  derivable Σ (j_tm Γ natural_beta (eqm H S (thenm H B S leg p) source)) ->
  derivable Σ (j_tm Γ same (eqq H S (thenm H B S leg p) source natural_beta beta)) ->
  derivable Σ (j_tm Γ (total_arrow_target_pasting W H B S f leg p source target beta ret natural_beta same)
    (total_arrow_target_pasting_type W H B S f leg p source target beta ret natural_beta)).
Proof.
  intros Wt Ht Bt St ft legt pt source_t target_t bt rt nbt same_t.
  set (D := tel_ctx parameters).
  set (C := lower_ty 13 goal).
  set (args := [same;natural_beta;ret;beta;target;source;p;leg;f;S;B;H;W]).
  assert (formed : derivable Σ (j_ty D C)).
  { change Σ with ([] ++ Σ). apply derivable_registry_extension.
    apply (run_sound [] 54 [] _ empty). vm_compute. reflexivity. }
  change (derivable Σ (j_tm Γ (coh D C args) (C[^ args]))).
  apply reflexivity_apply_coherence; [exact formed|apply (coherent_b_sound 36); vm_compute; reflexivity|].
  apply substitution_iff. split; [exact (type_context _ _ _ formed)|].
  repeat (apply arguments_ext_iff; split; [|assumption]).
  apply arguments_empty_iff. exact (term_context _ _ _ _ Wt).
Qed.
