(* Native unary postcomposition preserves concatenation. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CoherenceSound ContractionReflexivityTyping CylinderEvaluationPostcomposition
  Presupposition RunSound SubstitutionJudgment TermFormation UnaryArrowTransport.
Import ListNotations.
Local Abbreviation v := var.
Local Definition chain := cylinder_endpoint_chain.
Local Definition post W X Y a b f h := term (postc (Cel (Hm W X a b) h) Y f).
Local Ltac template Σ Γ D C args Wt :=
  let formed := fresh in
  assert (formed : derivable Σ (j_ty D C)) by
    (change Σ with ([] ++ Σ); apply derivable_registry_extension;
      apply (run_sound [] 35 []); [eapply derive; [apply r_empty|apply Forall_nil]|vm_compute; reflexivity]);
  let goal_type := lazymatch goal with |- ?goal_type => goal_type end in
  replace goal_type with (derivable Σ (j_tm Γ (coh D C args) (C[^ args]))) by (lazy; reflexivity);
  apply reflexivity_apply_coherence; [exact formed|apply (coherent_b_sound 27); vm_compute; reflexivity|];
  apply substitution_iff; split; [exact (@type_context _ _ _ formed)|];
  repeat (apply arguments_ext_iff; split; [|assumption]);
  apply arguments_empty_iff; exact (@term_context _ _ _ _ Wt).

Local Definition unary_post_path_chain_parameters :=
  [star; star; star; mapT (v 0) (v 1); mapT (v 0) (v 1); mapT (v 0) (v 1); mapT (v 1) (v 2); eqm (v 0) (v 1) (v 3) (v 4); eqm (v 0) (v 1) (v 4) (v 5)].
Definition unary_post_path_chain W X Y a b c f h k :=
  gencoh unary_post_path_chain_parameters
    (eqq (v 0) (v 2) (thenm (v 0) (v 1) (v 2) (v 3) (v 6)) (thenm (v 0) (v 1) (v 2) (v 5) (v 6))
    (post (v 0) (v 1) (v 2) (v 3) (v 5) (v 6) (chain (v 0) (v 1) (v 3) (v 4) (v 5) (v 7) (v 8)))
    (chain (v 0) (v 2) (thenm (v 0) (v 1) (v 2) (v 3) (v 6)) (thenm (v 0) (v 1) (v 2) (v 4) (v 6)) (thenm (v 0) (v 1) (v 2) (v 5) (v 6)) (post (v 0) (v 1) (v 2) (v 3) (v 4) (v 6) (v 7)) (post (v 0) (v 1) (v 2) (v 4) (v 5) (v 6) (v 8))))
    [W;X;Y;a;b;c;f;h;k].
Theorem unary_post_path_chain_typed Σ Γ W X Y a b c f h k :
  derivable Σ (j_tm Γ W star) ->
  derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ Y star) ->
  derivable Σ (j_tm Γ a (mapT W X)) ->
  derivable Σ (j_tm Γ b (mapT W X)) ->
  derivable Σ (j_tm Γ c (mapT W X)) ->
  derivable Σ (j_tm Γ f (mapT X Y)) ->
  derivable Σ (j_tm Γ h (eqm W X a b)) ->
  derivable Σ (j_tm Γ k (eqm W X b c)) ->
  derivable Σ (j_tm Γ (unary_post_path_chain W X Y a b c f h k)
    (eqq W Y (thenm W X Y a f) (thenm W X Y c f)
    (post W X Y a c f (chain W X a b c h k))
    (chain W Y (thenm W X Y a f) (thenm W X Y b f) (thenm W X Y c f) (post W X Y a b f h) (post W X Y b c f k)))).
Proof.
  intros typed_W typed_X typed_Y typed_a typed_b typed_c typed_f typed_h typed_k.
  set (D := tel_ctx unary_post_path_chain_parameters).
  set (C := eqq (v 8) (v 6) (thenm (v 8) (v 7) (v 6) (v 5) (v 2)) (thenm (v 8) (v 7) (v 6) (v 3) (v 2))
    (post (v 8) (v 7) (v 6) (v 5) (v 3) (v 2) (chain (v 8) (v 7) (v 5) (v 4) (v 3) (v 1) (v 0)))
    (chain (v 8) (v 6) (thenm (v 8) (v 7) (v 6) (v 5) (v 2)) (thenm (v 8) (v 7) (v 6) (v 4) (v 2)) (thenm (v 8) (v 7) (v 6) (v 3) (v 2)) (post (v 8) (v 7) (v 6) (v 5) (v 4) (v 2) (v 1)) (post (v 8) (v 7) (v 6) (v 4) (v 3) (v 2) (v 0)))).
  set (args := [k;h;f;c;b;a;Y;X;W]).
  template Σ Γ D C args typed_W.
Qed.
