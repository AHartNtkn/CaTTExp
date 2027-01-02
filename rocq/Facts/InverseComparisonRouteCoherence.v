(* Attach the inverse-left comparison to the normalized inverse total return. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CoherenceSound ContractionReflexivityTyping CylinderEvaluationPostcomposition
  Presupposition RunSound SubstitutionJudgment TermFormation.
Import ListNotations.
Local Abbreviation v := var.
Local Definition chain := cylinder_endpoint_chain.
Local Definition post W X Y a b f h := term (postc (Cel (Hm W X a b) h) Y f).

Section Boundary.
Context (B C D X q G F k a b target alpha beta r e : tm).
Local Definition qG := thenm B D C q G.
Local Definition GF := thenm D C X G F.
Local Definition aF := thenm B C X a F.
Local Definition bF := thenm B C X b F.
Local Definition qG_F := thenm B C X qG F.
Local Definition q_GF := thenm B D X q GF.
Local Definition q_k := thenm B D X q k.
Definition inverse_comparison_normalized_return :=
  chain B X bF q_GF target
    (chain B X bF qG_F q_GF (post B C X b qG F beta) (assoc3 B D C X q G F))
    (chain B X q_GF q_k target (wh B D X q GF k r) e).
Local Definition with_inverse_square :=
  chain B X aF bF target (post B C X a b F alpha) inverse_comparison_normalized_return.
Local Definition pasted := chain B C a b qG alpha beta.
Definition inverse_comparison_normalized_boundary :=
  chain B X aF q_k target
    (chain B X aF q_GF q_k
      (chain B X aF qG_F q_GF (post B C X a qG F pasted) (assoc3 B D C X q G F))
      (wh B D X q GF k r)) e.
Definition inverse_comparison_route_coherence_type :=
  eqq B X aF target with_inverse_square inverse_comparison_normalized_boundary.
End Boundary.

Local Definition parameters :=
  [star;star;star;star; mapT (v 0) (v 2); mapT (v 2) (v 1); mapT (v 1) (v 3);
    mapT (v 2) (v 3); mapT (v 0) (v 1); mapT (v 0) (v 1); mapT (v 0) (v 3);
    eqm (v 0) (v 1) (v 8) (v 9);
    eqm (v 0) (v 1) (v 9) (thenm (v 0) (v 2) (v 1) (v 4) (v 5));
    eqm (v 2) (v 3) (thenm (v 2) (v 1) (v 3) (v 5) (v 6)) (v 7);
    eqm (v 0) (v 3) (thenm (v 0) (v 2) (v 3) (v 4) (v 7)) (v 10)].
Definition inverse_comparison_route_coherence B C D X q G F k a b target alpha beta r e :=
  gencoh parameters
    (inverse_comparison_route_coherence_type (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8)
      (v 9) (v 10) (v 11) (v 12) (v 13) (v 14))
    [B;C;D;X;q;G;F;k;a;b;target;alpha;beta;r;e].
Theorem inverse_comparison_route_coherence_typed Σ Γ B C D X q G F k a b target alpha beta r e :
  derivable Σ (j_tm Γ B star) -> derivable Σ (j_tm Γ C star) ->
  derivable Σ (j_tm Γ D star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ q (mapT B D)) -> derivable Σ (j_tm Γ G (mapT D C)) ->
  derivable Σ (j_tm Γ F (mapT C X)) -> derivable Σ (j_tm Γ k (mapT D X)) ->
  derivable Σ (j_tm Γ a (mapT B C)) -> derivable Σ (j_tm Γ b (mapT B C)) ->
  derivable Σ (j_tm Γ target (mapT B X)) ->
  derivable Σ (j_tm Γ alpha (eqm B C a b)) ->
  derivable Σ (j_tm Γ beta (eqm B C b (thenm B D C q G))) ->
  derivable Σ (j_tm Γ r (eqm D X (thenm D C X G F) k)) ->
  derivable Σ (j_tm Γ e (eqm B X (thenm B D X q k) target)) ->
  derivable Σ (j_tm Γ (inverse_comparison_route_coherence B C D X q G F k a b target alpha beta r e)
    (inverse_comparison_route_coherence_type B C D X q G F k a b target alpha beta r e)).
Proof.
  intros Bt Ct Dt Xt qt Gt Ft kt atype btype target_t alphat betat rt et.
  set (D0 := tel_ctx parameters).
  set (C0 := inverse_comparison_route_coherence_type (v 14) (v 13) (v 12) (v 11) (v 10) (v 9) (v 8) (v 7)
    (v 6) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0)).
  set (args := [e;r;beta;alpha;target;b;a;k;F;G;q;X;D;C;B]).
  assert (formed : derivable Σ (j_ty D0 C0)).
  { change Σ with ([] ++ Σ). apply derivable_registry_extension.
    apply (run_sound [] 45 []); [eapply derive; [apply r_empty|apply Forall_nil]|].
    vm_compute. reflexivity. }
  let goal_type := lazymatch goal with |- ?goal_type => goal_type end in
  replace goal_type with (derivable Σ (j_tm Γ (coh D0 C0 args) (C0[^ args]))) by (lazy; reflexivity).
  apply reflexivity_apply_coherence; [exact formed|apply (coherent_b_sound 38); vm_compute; reflexivity|].
  apply substitution_iff; split; [exact (type_context _ _ _ formed)|].
  repeat (apply arguments_ext_iff; split; [|assumption]).
  apply arguments_empty_iff. exact (term_context _ _ _ _ Bt).
Qed.
