(* Compare the two coordinate prefixes produced by successive postcompositions. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CoherenceSound ContractionReflexivityTyping CylinderEvaluationPostcomposition EndpointPathNormalForms
  Presupposition RunSound SubstitutionJudgment TermFormation UnaryPostNormalization.
Import ListNotations.
Local Abbreviation v := var.
Local Definition chain := cylinder_endpoint_chain.
Local Definition post W X Y a b f h := term (postc (Cel (Hm W X a b) h) Y f).
Section Prefix.
Context (W A C D Y k p F r l c beta bp target h : tm).
Local Definition kp := thenm W A C k p.
Local Definition kp_F := thenm W C D kp F.
Local Definition start := thenm W D Y kp_F r.
Local Definition intermediate := thenm W C Y kp l.
Local Definition p_l := thenm A C Y p l.
Local Definition k_pl := thenm W A Y k p_l.
Local Definition finish := thenm W A Y k c.
Local Definition p_F := thenm A C D p F.
Local Definition k_pF := thenm W A D k p_F.
Local Definition k_pF_r := thenm W D Y k_pF r.
Local Definition pF_r := thenm A D Y p_F r.
Local Definition k_pFr := thenm W A Y k pF_r.
Local Definition norm := unary_post_normalization W C D Y kp F r l beta.
Definition projected_coordinate_earlier :=
  three_endpoint_paths A Y c p_l (thenm A C Y p (thenm C D Y F r)) pF_r bp
    (wh A C Y p (thenm C D Y F r) l beta) (assoc3 A C D Y p F r).
Definition projected_coordinate_prefix :=
  three_endpoint_paths W Y target finish k_pl intermediate h (wh W A Y k p_l c bp) (assoc3 W A C Y k p l).
Definition projected_coordinate_prefix_associated :=
  three_endpoint_paths W Y target finish k_pFr k_pF_r h
    (wh W A Y k pF_r c projected_coordinate_earlier) (assoc3 W A D Y k p_F r).
Definition projected_coordinate_prefix_reassociation_type :=
  eqq W Y start target
    (chain W Y start intermediate target norm projected_coordinate_prefix)
    (chain W Y start k_pF_r target (post W D Y kp_F k_pF r (assoc3 W A C D k p F))
      projected_coordinate_prefix_associated).
End Prefix.
Local Definition parameters :=
  [star;star;star;star;star;mapT (v 0) (v 1);mapT (v 1) (v 2);mapT (v 2) (v 3);mapT (v 3) (v 4);
    mapT (v 2) (v 4);mapT (v 1) (v 4);
    eqm (v 2) (v 4) (thenm (v 2) (v 3) (v 4) (v 7) (v 8)) (v 9);
    eqm (v 1) (v 4) (thenm (v 1) (v 2) (v 4) (v 6) (v 9)) (v 10); mapT (v 0) (v 4);
    eqm (v 0) (v 4) (thenm (v 0) (v 1) (v 4) (v 5) (v 10)) (v 13)].
Definition projected_coordinate_prefix_reassociation W A C D Y k p F r l c beta bp target h :=
  gencoh parameters
    (projected_coordinate_prefix_reassociation_type (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7)
      (v 8) (v 9) (v 10) (v 11) (v 12) (v 13) (v 14)) [W;A;C;D;Y;k;p;F;r;l;c;beta;bp;target;h].

Theorem projected_coordinate_prefix_reassociation_typed Σ Γ W A C D Y k p F r l c beta bp target h :
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ A star) -> derivable Σ (j_tm Γ C star) ->
  derivable Σ (j_tm Γ D star) -> derivable Σ (j_tm Γ Y star) ->
  derivable Σ (j_tm Γ k (mapT W A)) -> derivable Σ (j_tm Γ p (mapT A C)) ->
  derivable Σ (j_tm Γ F (mapT C D)) -> derivable Σ (j_tm Γ r (mapT D Y)) ->
  derivable Σ (j_tm Γ l (mapT C Y)) -> derivable Σ (j_tm Γ c (mapT A Y)) ->
  derivable Σ (j_tm Γ beta (eqm C Y (thenm C D Y F r) l)) ->
  derivable Σ (j_tm Γ bp (eqm A Y (thenm A C Y p l) c)) ->
  derivable Σ (j_tm Γ target (mapT W Y)) ->
  derivable Σ (j_tm Γ h (eqm W Y (thenm W A Y k c) target)) ->
  derivable Σ (j_tm Γ (projected_coordinate_prefix_reassociation W A C D Y k p F r l c beta bp target h)
    (projected_coordinate_prefix_reassociation_type W A C D Y k p F r l c beta bp target h)).
Proof.
  intros Wt At Ct Dt Yt kt pt Ft rt lt ct betat bpt target_t ht.
  set (D0 := tel_ctx parameters).
  set (C0 := projected_coordinate_prefix_reassociation_type (v 14) (v 13) (v 12) (v 11) (v 10) (v 9)
    (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0)).
  set (args := [h;target;bp;beta;c;l;r;F;p;k;Y;D;C;A;W]).
  assert (formed : derivable Σ (j_ty D0 C0)).
  { change Σ with ([] ++ Σ). apply derivable_registry_extension.
    apply (run_sound [] 60 []); [eapply derive; [apply r_empty|apply Forall_nil]|].
    vm_compute. reflexivity. }
  let goal_type := lazymatch goal with |- ?goal_type => goal_type end in
  replace goal_type with (derivable Σ (j_tm Γ (coh D0 C0 args) (C0[^ args]))) by (lazy; reflexivity).
  apply reflexivity_apply_coherence; [exact formed|apply (coherent_b_sound 42); vm_compute; reflexivity|].
  apply substitution_iff. split; [exact (type_context _ _ _ formed)|].
  repeat (apply arguments_ext_iff; split; [|assumption]).
  apply arguments_empty_iff. exact (term_context _ _ _ _ Wt).
Qed.
