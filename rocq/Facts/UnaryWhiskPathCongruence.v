(* Whiskering preserves equalities between unary map paths. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CoherenceSound ContractionReflexivityTyping CylinderEvaluationPostcomposition
  Presupposition RunSound SubstitutionJudgment TermFormation UnaryArrowTransport.
Import ListNotations.
Local Abbreviation v := var.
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

Local Definition unary_post_path_congruence_parameters :=
  [star; star; star; mapT (v 0) (v 1); mapT (v 0) (v 1); mapT (v 1) (v 2); eqm (v 0) (v 1) (v 3) (v 4); eqm (v 0) (v 1) (v 3) (v 4); eqq (v 0) (v 1) (v 3) (v 4) (v 6) (v 7)].
Definition unary_post_path_congruence W X Y a b f h k e :=
  gencoh unary_post_path_congruence_parameters
    (eqq (v 0) (v 2) (thenm (v 0) (v 1) (v 2) (v 3) (v 5)) (thenm (v 0) (v 1) (v 2) (v 4) (v 5)) (post (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6)) (post (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 7)))
    [W;X;Y;a;b;f;h;k;e].
Theorem unary_post_path_congruence_typed Σ Γ W X Y a b f h k e :
  derivable Σ (j_tm Γ W star) ->
  derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ Y star) ->
  derivable Σ (j_tm Γ a (mapT W X)) ->
  derivable Σ (j_tm Γ b (mapT W X)) ->
  derivable Σ (j_tm Γ f (mapT X Y)) ->
  derivable Σ (j_tm Γ h (eqm W X a b)) ->
  derivable Σ (j_tm Γ k (eqm W X a b)) ->
  derivable Σ (j_tm Γ e (eqq W X a b h k)) ->
  derivable Σ (j_tm Γ (unary_post_path_congruence W X Y a b f h k e)
    (eqq W Y (thenm W X Y a f) (thenm W X Y b f) (post W X Y a b f h) (post W X Y a b f k))).
Proof.
  intros typed_W typed_X typed_Y typed_a typed_b typed_f typed_h typed_k typed_e.
  set (D := tel_ctx unary_post_path_congruence_parameters).
  set (C := eqq (v 8) (v 6) (thenm (v 8) (v 7) (v 6) (v 5) (v 3)) (thenm (v 8) (v 7) (v 6) (v 4) (v 3)) (post (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 2)) (post (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 1))).
  set (args := [e;k;h;f;b;a;Y;X;W]).
  template Σ Γ D C args typed_W.
Qed.

Local Definition unary_pre_path_congruence_parameters :=
  [star; star; star; mapT (v 1) (v 2); mapT (v 1) (v 2); mapT (v 0) (v 1); eqm (v 1) (v 2) (v 3) (v 4); eqm (v 1) (v 2) (v 3) (v 4); eqq (v 1) (v 2) (v 3) (v 4) (v 6) (v 7)].
Definition unary_pre_path_congruence Y W X a b f h k e :=
  gencoh unary_pre_path_congruence_parameters
    (eqq (v 0) (v 2) (thenm (v 0) (v 1) (v 2) (v 5) (v 3)) (thenm (v 0) (v 1) (v 2) (v 5) (v 4)) (wh (v 0) (v 1) (v 2) (v 5) (v 3) (v 4) (v 6)) (wh (v 0) (v 1) (v 2) (v 5) (v 3) (v 4) (v 7)))
    [Y;W;X;a;b;f;h;k;e].
Theorem unary_pre_path_congruence_typed Σ Γ Y W X a b f h k e :
  derivable Σ (j_tm Γ Y star) ->
  derivable Σ (j_tm Γ W star) ->
  derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ a (mapT W X)) ->
  derivable Σ (j_tm Γ b (mapT W X)) ->
  derivable Σ (j_tm Γ f (mapT Y W)) ->
  derivable Σ (j_tm Γ h (eqm W X a b)) ->
  derivable Σ (j_tm Γ k (eqm W X a b)) ->
  derivable Σ (j_tm Γ e (eqq W X a b h k)) ->
  derivable Σ (j_tm Γ (unary_pre_path_congruence Y W X a b f h k e)
    (eqq Y X (thenm Y W X f a) (thenm Y W X f b) (wh Y W X f a b h) (wh Y W X f a b k))).
Proof.
  intros typed_Y typed_W typed_X typed_a typed_b typed_f typed_h typed_k typed_e.
  set (D := tel_ctx unary_pre_path_congruence_parameters).
  set (C := eqq (v 8) (v 6) (thenm (v 8) (v 7) (v 6) (v 3) (v 5)) (thenm (v 8) (v 7) (v 6) (v 3) (v 4)) (wh (v 8) (v 7) (v 6) (v 3) (v 5) (v 4) (v 2)) (wh (v 8) (v 7) (v 6) (v 3) (v 5) (v 4) (v 1))).
  set (args := [e;k;h;f;b;a;X;W;Y]).
  template Σ Γ D C args typed_Y.
Qed.
