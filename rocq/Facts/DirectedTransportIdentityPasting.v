(* A reflexive transport comparison can be cancelled after a directed readout. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CoherenceSound ContractionReflexivityTyping DirectedArrowEquality
  DirectedEndpointTransportLaws Presupposition PullbackLiftTotalArrow RunSound SubstitutionJudgment TermFormation.
Import ListNotations.
Local Abbreviation v := var.

Section Identity.
Context (variance : sign) (side : side) (W X o z a b l r arrow actual original capl capr : tm).
Local Definition moved := PullbackLiftTotalArrow.move_lift_leg variance side W X o z a b l r arrow.
Local Definition shape := arrv variance side W X a b.
Local Definition chord := directed_endpoint_transport_congruence variance side W X o z a b l r l r arrow arrow
  capl capr (reflT (arrv variance side W X o z) arrow).
Definition directed_transport_identity_pasting_type :=
  eqT (eqT shape actual moved)
    (directed_arrow_equality_chain variance side W X a b actual moved moved original chord) original.
End Identity.

Local Definition parameters variance side :=
  [star;star;mapT (v 0) (v 1);mapT (v 0) (v 1);mapT (v 0) (v 1);mapT (v 0) (v 1);
    eqm (v 0) (v 1) (v 4) (v 2);eqm (v 0) (v 1) (v 5) (v 3);
    arrv variance side (v 0) (v 1) (v 2) (v 3);arrv variance side (v 0) (v 1) (v 4) (v 5);
    eqT (arrv variance side (v 0) (v 1) (v 4) (v 5)) (v 9)
      (PullbackLiftTotalArrow.move_lift_leg variance side (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8));
    eqq (v 0) (v 1) (v 4) (v 2) (v 6) (v 6);eqq (v 0) (v 1) (v 5) (v 3) (v 7) (v 7);
    eqT (eqq (v 0) (v 1) (v 4) (v 2) (v 6) (v 6)) (v 11) (reflT (eqm (v 0) (v 1) (v 4) (v 2)) (v 6));
    eqT (eqq (v 0) (v 1) (v 5) (v 3) (v 7) (v 7)) (v 12) (reflT (eqm (v 0) (v 1) (v 5) (v 3)) (v 7))].

Definition directed_transport_identity_pasting variance side W X o z a b l r arrow actual original capl capr il ir :=
  gencoh (parameters variance side)
    (directed_transport_identity_pasting_type variance side (v 0) (v 1) (v 2) (v 3) (v 4) (v 5)
      (v 6) (v 7) (v 8) (v 9) (v 10) (v 11) (v 12))
    [W;X;o;z;a;b;l;r;arrow;actual;original;capl;capr;il;ir].

Theorem directed_transport_identity_pasting_typed Σ Γ variance side W X o z a b l r arrow actual original capl capr il ir :
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ o (mapT W X)) -> derivable Σ (j_tm Γ z (mapT W X)) ->
  derivable Σ (j_tm Γ a (mapT W X)) -> derivable Σ (j_tm Γ b (mapT W X)) ->
  derivable Σ (j_tm Γ l (eqm W X a o)) -> derivable Σ (j_tm Γ r (eqm W X b z)) ->
  derivable Σ (j_tm Γ arrow (arrv variance side W X o z)) ->
  derivable Σ (j_tm Γ actual (arrv variance side W X a b)) ->
  derivable Σ (j_tm Γ original (eqT (arrv variance side W X a b) actual
    (PullbackLiftTotalArrow.move_lift_leg variance side W X o z a b l r arrow))) ->
  derivable Σ (j_tm Γ capl (eqq W X a o l l)) -> derivable Σ (j_tm Γ capr (eqq W X b z r r)) ->
  derivable Σ (j_tm Γ il (eqT (eqq W X a o l l) capl (reflT (eqm W X a o) l))) ->
  derivable Σ (j_tm Γ ir (eqT (eqq W X b z r r) capr (reflT (eqm W X b z) r))) ->
  derivable Σ (j_tm Γ (directed_transport_identity_pasting variance side W X o z a b l r arrow actual original capl capr il ir)
    (directed_transport_identity_pasting_type variance side W X o z a b l r arrow actual original capl capr)).
Proof.
  intros Wt Xt ot zt atype bt lt rt mt actual_t original_t capl_t capr_t il_t ir_t.
  set (D := tel_ctx (parameters variance side)).
  set (C := directed_transport_identity_pasting_type variance side
    (v 14) (v 13) (v 12) (v 11) (v 10) (v 9) (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 2)).
  set (args := [ir;il;capr;capl;original;actual;arrow;r;l;b;a;z;o;X;W]).
  assert (formed : derivable Σ (j_ty D C)).
  { change Σ with ([] ++ Σ). apply derivable_registry_extension.
    apply (run_sound [] 39 []); [eapply derive; [apply r_empty|apply Forall_nil]|].
    destruct variance, side; vm_compute; reflexivity. }
  let goal_type := lazymatch goal with |- ?goal_type => goal_type end in
  replace goal_type with (derivable Σ (j_tm Γ (coh D C args) (C[^ args]))) by
    (destruct variance, side; lazy; reflexivity).
  apply reflexivity_apply_coherence; [exact formed| |].
  - apply (coherent_b_sound 36). destruct variance, side; vm_compute; reflexivity.
  - apply substitution_iff. split; [exact (type_context _ _ _ formed)|].
    destruct variance, side.
    all: repeat (apply arguments_ext_iff; split; [|assumption]).
    all: apply arguments_empty_iff; exact (term_context _ _ _ _ Wt).
Qed.
