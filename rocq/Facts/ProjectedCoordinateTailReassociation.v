(* Reorder postcomposition, path attachment, and endpoint normalization. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CoherenceSound ContractionReflexivityTyping CylinderEvaluationPostcomposition
  EndpointPathNormalForms Presupposition RunSound SubstitutionJudgment TermFormation UnaryPostNormalization.
Import ListNotations.
Local Abbreviation v := var.
Local Definition chain := cylinder_endpoint_chain.
Local Definition post W X Y a b f h := term (postc (Cel (Hm W X a b) h) Y f).
Section Tail.
Context (W C D Y a b p F r l z beta bp first last : tm).
Local Definition pF := thenm W C D p F.
Local Definition pl := thenm W C Y p l.
Local Definition pFr := thenm W D Y pF r.
Local Definition p_Fr := thenm W C Y p (thenm C D Y F r).
Local Definition at_a := thenm W D Y a r.
Local Definition at_b := thenm W D Y b r.
Local Definition whole := chain W D a b pF first last.
Local Definition normalization := unary_post_normalization W C D Y p F r l beta.
Definition projected_coordinate_tail_original :=
  chain W Y at_a pl z (chain W Y at_a pFr pl (post W D Y a pF r whole) normalization) bp.
Definition projected_coordinate_tail_associated :=
  chain W Y at_a at_b z (post W D Y a b r first)
    (chain W Y at_b pFr z (post W D Y b pF r last)
      (three_endpoint_paths W Y z pl p_Fr pFr bp (wh W C Y p (thenm C D Y F r) l beta) (assoc3 W C D Y p F r))).
Definition projected_coordinate_tail_reassociation_type :=
  eqq W Y at_a z projected_coordinate_tail_original projected_coordinate_tail_associated.
End Tail.
Local Definition parameters :=
  [star;star;star;star;mapT (v 0) (v 2);mapT (v 0) (v 2);mapT (v 0) (v 1);mapT (v 1) (v 2);
    mapT (v 2) (v 3);mapT (v 1) (v 3);mapT (v 0) (v 3);
    eqm (v 1) (v 3) (thenm (v 1) (v 2) (v 3) (v 7) (v 8)) (v 9);
    eqm (v 0) (v 3) (thenm (v 0) (v 1) (v 3) (v 6) (v 9)) (v 10);
    eqm (v 0) (v 2) (v 4) (v 5);
    eqm (v 0) (v 2) (v 5) (thenm (v 0) (v 1) (v 2) (v 6) (v 7))].
Definition projected_coordinate_tail_reassociation W C D Y a b p F r l z beta bp first last :=
  gencoh parameters
    (projected_coordinate_tail_reassociation_type (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7)
      (v 8) (v 9) (v 10) (v 11) (v 12) (v 13) (v 14)) [W;C;D;Y;a;b;p;F;r;l;z;beta;bp;first;last].

Theorem projected_coordinate_tail_reassociation_typed Σ Γ W C D Y a b p F r l z beta bp first last :
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ C star) -> derivable Σ (j_tm Γ D star) ->
  derivable Σ (j_tm Γ Y star) ->
  derivable Σ (j_tm Γ a (mapT W D)) -> derivable Σ (j_tm Γ b (mapT W D)) ->
  derivable Σ (j_tm Γ p (mapT W C)) -> derivable Σ (j_tm Γ F (mapT C D)) ->
  derivable Σ (j_tm Γ r (mapT D Y)) -> derivable Σ (j_tm Γ l (mapT C Y)) ->
  derivable Σ (j_tm Γ z (mapT W Y)) ->
  derivable Σ (j_tm Γ beta (eqm C Y (thenm C D Y F r) l)) ->
  derivable Σ (j_tm Γ bp (eqm W Y (thenm W C Y p l) z)) ->
  derivable Σ (j_tm Γ first (eqm W D a b)) ->
  derivable Σ (j_tm Γ last (eqm W D b (thenm W C D p F))) ->
  derivable Σ (j_tm Γ (projected_coordinate_tail_reassociation W C D Y a b p F r l z beta bp first last)
    (projected_coordinate_tail_reassociation_type W C D Y a b p F r l z beta bp first last)).
Proof.
  intros Wt Ct Dt Yt atype btype pt Ft rt lt zt betat bpt first_t last_t.
  set (D0 := tel_ctx parameters).
  set (C0 := projected_coordinate_tail_reassociation_type (v 14) (v 13) (v 12) (v 11) (v 10) (v 9)
    (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0)).
  set (args := [last;first;bp;beta;z;l;r;F;p;b;a;Y;D;C;W]).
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
