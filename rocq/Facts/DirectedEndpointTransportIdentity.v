(* Congruence of endpoint transport at an identity arrow path. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CoherenceSound ContractionReflexivityTyping DirectedEndpointTransportLaws
  Presupposition PullbackLiftTotalArrow RunSound SubstitutionJudgment TermFormation.
Import ListNotations.
Local Abbreviation v := var.

Section Center.
Context (variance : sign) (side : side) (W X a b A B l r z : tm).
Local Definition moved := PullbackLiftTotalArrow.move_lift_leg variance side W X a b A B l r z.
Local Definition again :=
  directed_endpoint_transport_congruence variance side W X a b A B l r l r z z
    (reflT (eqm W X A a) l) (reflT (eqm W X B b) r) (reflT (arrv variance side W X a b) z).
Definition directed_endpoint_transport_identity_type :=
  eqT (eqT (arrv variance side W X A B) moved moved) again (reflT (arrv variance side W X A B) moved).
End Center.

Local Definition parameters variance side :=
  [star; star; mapT (v 0) (v 1); mapT (v 0) (v 1); mapT (v 0) (v 1); mapT (v 0) (v 1);
    eqm (v 0) (v 1) (v 4) (v 2); eqm (v 0) (v 1) (v 5) (v 3); arrv variance side (v 0) (v 1) (v 2) (v 3)].
Definition directed_endpoint_transport_identity variance side W X a b A B l r z :=
  gencoh (parameters variance side) (directed_endpoint_transport_identity_type variance side
    (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8)) [W;X;a;b;A;B;l;r;z].
Theorem directed_endpoint_transport_identity_typed Σ Γ variance side W X a b A B l r z :
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ a (mapT W X)) -> derivable Σ (j_tm Γ b (mapT W X)) ->
  derivable Σ (j_tm Γ A (mapT W X)) -> derivable Σ (j_tm Γ B (mapT W X)) ->
  derivable Σ (j_tm Γ l (eqm W X A a)) -> derivable Σ (j_tm Γ r (eqm W X B b)) ->
  derivable Σ (j_tm Γ z (arrv variance side W X a b)) ->
  derivable Σ (j_tm Γ (directed_endpoint_transport_identity variance side W X a b A B l r z)
    (directed_endpoint_transport_identity_type variance side W X a b A B l r z)).
Proof.
  intros Wt Xt atype btype At Bt lt rt zt.
  set (D := tel_ctx (parameters variance side)).
  set (C := directed_endpoint_transport_identity_type variance side (v 8) (v 7) (v 6) (v 5) (v 4) (v 3)
    (v 2) (v 1) (v 0)).
  set (args := [z;r;l;B;A;b;a;X;W]).
  assert (formed : derivable Σ (j_ty D C)).
  { change Σ with ([] ++ Σ). apply derivable_registry_extension.
    apply (run_sound [] 36 []); [eapply derive; [apply r_empty|apply Forall_nil]|].
    destruct variance, side; vm_compute; reflexivity. }
  let goal_type := lazymatch goal with |- ?goal_type => goal_type end in
  replace goal_type with (derivable Σ (j_tm Γ (coh D C args) (C[^ args]))) by (destruct variance, side; lazy; reflexivity).
  apply reflexivity_apply_coherence; [exact formed| |].
  - apply (coherent_b_sound 28). destruct variance, side; vm_compute; reflexivity.
  - apply substitution_iff; split; [exact (type_context _ _ _ formed)|].
    destruct variance, side; repeat (apply arguments_ext_iff; split; [|assumption]);
      apply arguments_empty_iff; exact (term_context _ _ _ _ Wt).
Qed.
