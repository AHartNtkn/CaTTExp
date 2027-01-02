(* Read the postcomposition of a projected return through its exact whiskered path. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CoherenceSound ContractionReflexivityTyping CylinderEvaluationPostcomposition
  Presupposition RunSound SubstitutionJudgment TermFormation UnaryArrowTransport.
Import ListNotations.
Local Abbreviation v := var.
Local Definition chain := cylinder_endpoint_chain.
Local Definition post W X Y a b f h := term (postc (Cel (Hm W X a b) h) Y f).

Section Return.
Context (W A B C p f K L start finish h m k : tm).
Local Definition wp := thenm W A B p K.
Local Definition wq := thenm W A B p L.
Local Definition post_start := thenm W B C start f.
Local Definition post_finish := thenm W B C finish f.
Local Definition first := thenm W B C wp f.
Local Definition second := thenm W A C p (thenm A B C K f).
Local Definition third := thenm W A C p (thenm A B C L f).
Local Definition fourth := thenm W B C wq f.
Local Definition acted := post A B C K L f m.
Definition whiskered_return :=
  chain W B start wp finish h (chain W B wp wq finish (wh W A B p K L m) k).
Definition whiskered_return_postcomposition_route :=
  chain W C post_start second post_finish
    (chain W C post_start first second (post W B C start wp f h) (assoc3 W A B C p K f))
    (chain W C second third post_finish (wh W A C p (thenm A B C K f) (thenm A B C L f) acted)
      (chain W C third fourth post_finish
        (reverse_map_equality W C fourth third (assoc3 W A B C p L f)) (post W B C wq finish f k))).
Definition whiskered_return_postcomposition_type :=
  eqq W C post_start post_finish (post W B C start finish f whiskered_return)
    whiskered_return_postcomposition_route.
End Return.

Local Definition parameters :=
  [star; star; star; star; mapT (v 0) (v 1); mapT (v 2) (v 3); mapT (v 1) (v 2); mapT (v 1) (v 2);
    mapT (v 0) (v 2); mapT (v 0) (v 2); eqm (v 0) (v 2) (v 8) (thenm (v 0) (v 1) (v 2) (v 4) (v 6));
    eqm (v 1) (v 2) (v 6) (v 7); eqm (v 0) (v 2) (thenm (v 0) (v 1) (v 2) (v 4) (v 7)) (v 9)].
Definition whiskered_return_postcomposition W A B C p f K L start finish h m k :=
  gencoh parameters (whiskered_return_postcomposition_type (v 0) (v 1) (v 2) (v 3) (v 4) (v 5)
    (v 6) (v 7) (v 8) (v 9) (v 10) (v 11) (v 12))
    [W;A;B;C;p;f;K;L;start;finish;h;m;k].

Theorem whiskered_return_postcomposition_typed Σ Γ W A B C p f K L start finish h m k :
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ A star) ->
  derivable Σ (j_tm Γ B star) -> derivable Σ (j_tm Γ C star) ->
  derivable Σ (j_tm Γ p (mapT W A)) -> derivable Σ (j_tm Γ f (mapT B C)) ->
  derivable Σ (j_tm Γ K (mapT A B)) -> derivable Σ (j_tm Γ L (mapT A B)) ->
  derivable Σ (j_tm Γ start (mapT W B)) -> derivable Σ (j_tm Γ finish (mapT W B)) ->
  derivable Σ (j_tm Γ h (eqm W B start (thenm W A B p K))) ->
  derivable Σ (j_tm Γ m (eqm A B K L)) ->
  derivable Σ (j_tm Γ k (eqm W B (thenm W A B p L) finish)) ->
  derivable Σ (j_tm Γ (whiskered_return_postcomposition W A B C p f K L start finish h m k)
    (whiskered_return_postcomposition_type W A B C p f K L start finish h m k)).
Proof.
  intros Wt At Bt Ct pt ft Kt Lt start_t finish_t ht mt kt.
  set (D := tel_ctx parameters).
  set (C0 := whiskered_return_postcomposition_type (v 12) (v 11) (v 10) (v 9) (v 8) (v 7)
    (v 6) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0)).
  set (args := [k;m;h;finish;start;L;K;f;p;C;B;A;W]).
  assert (formed : derivable Σ (j_ty D C0)).
  { change Σ with ([] ++ Σ). apply derivable_registry_extension.
    apply (run_sound [] 40 []); [eapply derive; [apply r_empty|apply Forall_nil]|].
    vm_compute. reflexivity. }
  let goal_type := lazymatch goal with |- ?goal_type => goal_type end in
  replace goal_type with (derivable Σ (j_tm Γ (coh D C0 args) (C0[^ args]))) by (lazy; reflexivity).
  apply reflexivity_apply_coherence; [exact formed|apply (coherent_b_sound 32); vm_compute; reflexivity|].
  apply substitution_iff. split; [exact (type_context _ _ _ formed)|].
  repeat (apply arguments_ext_iff; split; [|assumption]).
  apply arguments_empty_iff. exact (term_context _ _ _ _ Wt).
Qed.
