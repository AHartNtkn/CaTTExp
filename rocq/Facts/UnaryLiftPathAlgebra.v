(* Path algebra for lifting a prescribed equality along unary postcomposition. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CoherenceSound ContractionReflexivityTyping CylinderEvaluationPostcomposition
  Presupposition RunSound SubstitutionJudgment TermFormation UnaryArrowTransport.
Import ListNotations.
Local Abbreviation v := var.
Local Definition chain := cylinder_endpoint_chain.
Local Definition reverse := reverse_map_equality.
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

Local Definition unary_path_cancel_head_parameters :=
  [star; star; mapT (v 0) (v 1); mapT (v 0) (v 1); mapT (v 0) (v 1); eqm (v 0) (v 1) (v 2) (v 3); eqm (v 0) (v 1) (v 2) (v 4)].
Definition unary_path_cancel_head W X a b c p q :=
  gencoh unary_path_cancel_head_parameters
    (eqq (v 0) (v 1) (v 2) (v 4) (chain (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (chain (v 0) (v 1) (v 3) (v 2) (v 4) (reverse (v 0) (v 1) (v 2) (v 3) (v 5)) (v 6))) (v 6))
    [W;X;a;b;c;p;q].
Theorem unary_path_cancel_head_typed Σ Γ W X a b c p q :
  derivable Σ (j_tm Γ W star) ->
  derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ a (mapT W X)) ->
  derivable Σ (j_tm Γ b (mapT W X)) ->
  derivable Σ (j_tm Γ c (mapT W X)) ->
  derivable Σ (j_tm Γ p (eqm W X a b)) ->
  derivable Σ (j_tm Γ q (eqm W X a c)) ->
  derivable Σ (j_tm Γ (unary_path_cancel_head W X a b c p q)
    (eqq W X a c (chain W X a b c p (chain W X b a c (reverse W X a b p) q)) q)).
Proof.
  intros typed_W typed_X typed_a typed_b typed_c typed_p typed_q.
  set (D := tel_ctx unary_path_cancel_head_parameters).
  set (C := eqq (v 6) (v 5) (v 4) (v 2) (chain (v 6) (v 5) (v 4) (v 3) (v 2) (v 1) (chain (v 6) (v 5) (v 3) (v 4) (v 2) (reverse (v 6) (v 5) (v 4) (v 3) (v 1)) (v 0))) (v 0)).
  set (args := [q;p;c;b;a;X;W]).
  template Σ Γ D C args typed_W.
Qed.

Local Definition unary_path_cancel_tail_parameters :=
  [star; star; mapT (v 0) (v 1); mapT (v 0) (v 1); mapT (v 0) (v 1); eqm (v 0) (v 1) (v 2) (v 3); eqm (v 0) (v 1) (v 3) (v 4)].
Definition unary_path_cancel_tail W X a b c p q :=
  gencoh unary_path_cancel_tail_parameters
    (eqq (v 0) (v 1) (v 2) (v 3) (chain (v 0) (v 1) (v 2) (v 4) (v 3) (chain (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6)) (reverse (v 0) (v 1) (v 3) (v 4) (v 6))) (v 5))
    [W;X;a;b;c;p;q].
Theorem unary_path_cancel_tail_typed Σ Γ W X a b c p q :
  derivable Σ (j_tm Γ W star) ->
  derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ a (mapT W X)) ->
  derivable Σ (j_tm Γ b (mapT W X)) ->
  derivable Σ (j_tm Γ c (mapT W X)) ->
  derivable Σ (j_tm Γ p (eqm W X a b)) ->
  derivable Σ (j_tm Γ q (eqm W X b c)) ->
  derivable Σ (j_tm Γ (unary_path_cancel_tail W X a b c p q)
    (eqq W X a b (chain W X a c b (chain W X a b c p q) (reverse W X b c q)) p)).
Proof.
  intros typed_W typed_X typed_a typed_b typed_c typed_p typed_q.
  set (D := tel_ctx unary_path_cancel_tail_parameters).
  set (C := eqq (v 6) (v 5) (v 4) (v 3) (chain (v 6) (v 5) (v 4) (v 2) (v 3) (chain (v 6) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0)) (reverse (v 6) (v 5) (v 3) (v 2) (v 0))) (v 1)).
  set (args := [q;p;c;b;a;X;W]).
  template Σ Γ D C args typed_W.
Qed.

Local Definition unary_path_conjugation_return_parameters :=
  [star; star; mapT (v 0) (v 1); mapT (v 0) (v 1); mapT (v 0) (v 1); mapT (v 0) (v 1); eqm (v 0) (v 1) (v 2) (v 3); eqm (v 0) (v 1) (v 5) (v 4); eqm (v 0) (v 1) (v 2) (v 5)].
Definition unary_path_conjugation_return W X a b c d alpha beta h :=
  gencoh unary_path_conjugation_return_parameters
    (eqq (v 0) (v 1) (v 2) (v 5) (chain (v 0) (v 1) (v 2) (v 3) (v 5) (v 6) (chain (v 0) (v 1) (v 3) (v 4) (v 5) (chain (v 0) (v 1) (v 3) (v 2) (v 4) (reverse (v 0) (v 1) (v 2) (v 3) (v 6)) (chain (v 0) (v 1) (v 2) (v 5) (v 4) (v 8) (v 7))) (reverse (v 0) (v 1) (v 5) (v 4) (v 7)))) (v 8))
    [W;X;a;b;c;d;alpha;beta;h].
Theorem unary_path_conjugation_return_typed Σ Γ W X a b c d alpha beta h :
  derivable Σ (j_tm Γ W star) ->
  derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ a (mapT W X)) ->
  derivable Σ (j_tm Γ b (mapT W X)) ->
  derivable Σ (j_tm Γ c (mapT W X)) ->
  derivable Σ (j_tm Γ d (mapT W X)) ->
  derivable Σ (j_tm Γ alpha (eqm W X a b)) ->
  derivable Σ (j_tm Γ beta (eqm W X d c)) ->
  derivable Σ (j_tm Γ h (eqm W X a d)) ->
  derivable Σ (j_tm Γ (unary_path_conjugation_return W X a b c d alpha beta h)
    (eqq W X a d (chain W X a b d alpha (chain W X b c d (chain W X b a c (reverse W X a b alpha) (chain W X a d c h beta)) (reverse W X d c beta))) h)).
Proof.
  intros typed_W typed_X typed_a typed_b typed_c typed_d typed_alpha typed_beta typed_h.
  set (D := tel_ctx unary_path_conjugation_return_parameters).
  set (C := eqq (v 8) (v 7) (v 6) (v 3) (chain (v 8) (v 7) (v 6) (v 5) (v 3) (v 2) (chain (v 8) (v 7) (v 5) (v 4) (v 3) (chain (v 8) (v 7) (v 5) (v 6) (v 4) (reverse (v 8) (v 7) (v 6) (v 5) (v 2)) (chain (v 8) (v 7) (v 6) (v 3) (v 4) (v 0) (v 1))) (reverse (v 8) (v 7) (v 3) (v 4) (v 1)))) (v 0)).
  set (args := [h;beta;alpha;d;c;b;a;X;W]).
  template Σ Γ D C args typed_W.
Qed.

Local Definition unary_post_conjugation_parameters :=
  [star; star; star; mapT (v 0) (v 1); mapT (v 0) (v 1); mapT (v 0) (v 1); mapT (v 0) (v 1); mapT (v 1) (v 2); eqm (v 0) (v 1) (v 3) (v 4); eqm (v 0) (v 1) (v 4) (v 5); eqm (v 0) (v 1) (v 6) (v 5)].
Definition unary_post_conjugation W X Y a b c d f alpha middle beta :=
  gencoh unary_post_conjugation_parameters
    (eqq (v 0) (v 2) (thenm (v 0) (v 1) (v 2) (v 3) (v 7)) (thenm (v 0) (v 1) (v 2) (v 6) (v 7)) (post (v 0) (v 1) (v 2) (v 3) (v 6) (v 7) (chain (v 0) (v 1) (v 3) (v 4) (v 6) (v 8) (chain (v 0) (v 1) (v 4) (v 5) (v 6) (v 9) (reverse (v 0) (v 1) (v 6) (v 5) (v 10))))) (chain (v 0) (v 2) (thenm (v 0) (v 1) (v 2) (v 3) (v 7)) (thenm (v 0) (v 1) (v 2) (v 4) (v 7)) (thenm (v 0) (v 1) (v 2) (v 6) (v 7)) (post (v 0) (v 1) (v 2) (v 3) (v 4) (v 7) (v 8)) (chain (v 0) (v 2) (thenm (v 0) (v 1) (v 2) (v 4) (v 7)) (thenm (v 0) (v 1) (v 2) (v 5) (v 7)) (thenm (v 0) (v 1) (v 2) (v 6) (v 7)) (post (v 0) (v 1) (v 2) (v 4) (v 5) (v 7) (v 9)) (reverse (v 0) (v 2) (thenm (v 0) (v 1) (v 2) (v 6) (v 7)) (thenm (v 0) (v 1) (v 2) (v 5) (v 7)) (post (v 0) (v 1) (v 2) (v 6) (v 5) (v 7) (v 10))))))
    [W;X;Y;a;b;c;d;f;alpha;middle;beta].
Theorem unary_post_conjugation_typed Σ Γ W X Y a b c d f alpha middle beta :
  derivable Σ (j_tm Γ W star) ->
  derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ Y star) ->
  derivable Σ (j_tm Γ a (mapT W X)) ->
  derivable Σ (j_tm Γ b (mapT W X)) ->
  derivable Σ (j_tm Γ c (mapT W X)) ->
  derivable Σ (j_tm Γ d (mapT W X)) ->
  derivable Σ (j_tm Γ f (mapT X Y)) ->
  derivable Σ (j_tm Γ alpha (eqm W X a b)) ->
  derivable Σ (j_tm Γ middle (eqm W X b c)) ->
  derivable Σ (j_tm Γ beta (eqm W X d c)) ->
  derivable Σ (j_tm Γ (unary_post_conjugation W X Y a b c d f alpha middle beta)
    (eqq W Y (thenm W X Y a f) (thenm W X Y d f) (post W X Y a d f (chain W X a b d alpha (chain W X b c d middle (reverse W X d c beta)))) (chain W Y (thenm W X Y a f) (thenm W X Y b f) (thenm W X Y d f) (post W X Y a b f alpha) (chain W Y (thenm W X Y b f) (thenm W X Y c f) (thenm W X Y d f) (post W X Y b c f middle) (reverse W Y (thenm W X Y d f) (thenm W X Y c f) (post W X Y d c f beta)))))).
Proof.
  intros typed_W typed_X typed_Y typed_a typed_b typed_c typed_d typed_f typed_alpha typed_middle typed_beta.
  set (D := tel_ctx unary_post_conjugation_parameters).
  set (C := eqq (v 10) (v 8) (thenm (v 10) (v 9) (v 8) (v 7) (v 3)) (thenm (v 10) (v 9) (v 8) (v 4) (v 3)) (post (v 10) (v 9) (v 8) (v 7) (v 4) (v 3) (chain (v 10) (v 9) (v 7) (v 6) (v 4) (v 2) (chain (v 10) (v 9) (v 6) (v 5) (v 4) (v 1) (reverse (v 10) (v 9) (v 4) (v 5) (v 0))))) (chain (v 10) (v 8) (thenm (v 10) (v 9) (v 8) (v 7) (v 3)) (thenm (v 10) (v 9) (v 8) (v 6) (v 3)) (thenm (v 10) (v 9) (v 8) (v 4) (v 3)) (post (v 10) (v 9) (v 8) (v 7) (v 6) (v 3) (v 2)) (chain (v 10) (v 8) (thenm (v 10) (v 9) (v 8) (v 6) (v 3)) (thenm (v 10) (v 9) (v 8) (v 5) (v 3)) (thenm (v 10) (v 9) (v 8) (v 4) (v 3)) (post (v 10) (v 9) (v 8) (v 6) (v 5) (v 3) (v 1)) (reverse (v 10) (v 8) (thenm (v 10) (v 9) (v 8) (v 4) (v 3)) (thenm (v 10) (v 9) (v 8) (v 5) (v 3)) (post (v 10) (v 9) (v 8) (v 4) (v 5) (v 3) (v 0)))))).
  set (args := [beta;middle;alpha;f;d;c;b;a;Y;X;W]).
  template Σ Γ D C args typed_W.
Qed.
