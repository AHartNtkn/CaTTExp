(* Whiskering preserves equalities of directed unary cells. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CoherenceSound ConeSubstitution ContractionReflexivityTyping FibrationSubstitution
  FibrationUnaryWhiskering PasteSubstitution Presupposition RunSound
  Substitution SubstitutionJudgment TermFormation.
Import ListNotations.
Local Abbreviation v := var.

Local Definition prefix_parameters variance side :=
  [star; star; star; mapT (v 0) (v 1); mapT (v 1) (v 2); mapT (v 1) (v 2);
   arrv variance side (v 1) (v 2) (v 4) (v 5); arrv variance side (v 1) (v 2) (v 4) (v 5);
   eqT (arrv variance side (v 1) (v 2) (v 4) (v 5)) (v 6) (v 7)].
Local Definition suffix_parameters variance side :=
  [star; star; star; mapT (v 1) (v 2); mapT (v 0) (v 1); mapT (v 0) (v 1);
   arrv variance side (v 0) (v 1) (v 4) (v 5); arrv variance side (v 0) (v 1) (v 4) (v 5);
   eqT (arrv variance side (v 0) (v 1) (v 4) (v 5)) (v 6) (v 7)].

Definition pre_lift_arrow_equation_type variance side W T X h a b z z' :=
  eqT (arrv variance side W X (thenm W T X h a) (thenm W T X h b))
    (pre_lift_cell variance side W T X h a b z) (pre_lift_cell variance side W T X h a b z').
Definition post_lift_arrow_equation_type variance side W E X p a b z z' :=
  eqT (arrv variance side W X (thenm W E X a p) (thenm W E X b p))
    (post_lift_cell variance side W E X a b z p) (post_lift_cell variance side W E X a b z' p).

Local Lemma pre_lift_cell_substitution sigma variance side W T X h a b z :
  sub sigma (pre_lift_cell variance side W T X h a b z) =
  pre_lift_cell variance side (sub sigma W) (sub sigma T) (sub sigma X)
    (sub sigma h) (sub sigma a) (sub sigma b) (sub sigma z).
Proof.
  exact (f_equal term (pre_celv_substitution sigma variance side W h T X a b z)).
Qed.

Local Lemma post_lift_cell_substitution sigma variance side W E X a b z p :
  sub sigma (post_lift_cell variance side W E X a b z p) =
  post_lift_cell variance side (sub sigma W) (sub sigma E) (sub sigma X)
    (sub sigma a) (sub sigma b) (sub sigma z) (sub sigma p).
Proof.
  exact (f_equal term (postc_celv_substitution sigma variance side W E a b z X p)).
Qed.

Definition pre_lift_arrow_equation variance side W T X h a b z z' comparison :=
  gencoh (prefix_parameters variance side)
    (pre_lift_arrow_equation_type variance side (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7))
    [W; T; X; h; a; b; z; z'; comparison].
Definition post_lift_arrow_equation variance side W E X p a b z z' comparison :=
  gencoh (suffix_parameters variance side)
    (post_lift_arrow_equation_type variance side (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7))
    [W; E; X; p; a; b; z; z'; comparison].

Local Lemma empty_context : derivable [] (j_ctx []).
Proof. eapply derive; [apply r_empty|constructor]. Qed.

Theorem pre_lift_arrow_equation_typed Σ Γ variance side W T X h a b z z' comparison :
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ T star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ h (mapT W T)) -> derivable Σ (j_tm Γ a (mapT T X)) -> derivable Σ (j_tm Γ b (mapT T X)) ->
  derivable Σ (j_tm Γ z (arrv variance side T X a b)) -> derivable Σ (j_tm Γ z' (arrv variance side T X a b)) ->
  derivable Σ (j_tm Γ comparison (eqT (arrv variance side T X a b) z z')) ->
  derivable Σ (j_tm Γ (pre_lift_arrow_equation variance side W T X h a b z z' comparison)
    (pre_lift_arrow_equation_type variance side W T X h a b z z')).
Proof.
  intros W_type T_type X_type h_type a_type b_type z_type z'_type comparison_type.
  set (D := tel_ctx (prefix_parameters variance side)).
  set (C := lower_ty 9 (pre_lift_arrow_equation_type variance side (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7))).
  set (args := [comparison; z'; z; b; a; h; X; T; W]).
  assert (formed : derivable Σ (j_ty D C)).
  { change Σ with ([] ++ Σ). apply derivable_registry_extension.
    apply (run_sound [] 33 [] _ empty_context). destruct variance, side; vm_compute; reflexivity. }
  replace (pre_lift_arrow_equation_type variance side W T X h a b z z') with (C[^ args])
    by (unfold C, lower_ty; rewrite ren_ty_as_sub,
      (sub_ty_comp _ _ _ (fun i => at_ args (8 - i))) by reflexivity;
      unfold pre_lift_arrow_equation_type; rewrite subst_eqT, !pre_lift_cell_substitution;
      destruct variance; cbn [arrv cellT sub_ty tr_ty]; fold sub; now rewrite !subst_thenm).
  change (derivable Σ (j_tm Γ (coh D C args) (C[^ args]))).
  apply reflexivity_apply_coherence; [exact formed| |].
  - apply (coherent_b_sound 24). destruct variance, side; vm_compute; reflexivity.
  - apply substitution_iff. split; [exact (type_context _ _ _ formed)|].
    destruct variance, side; repeat (apply arguments_ext_iff; split; [|assumption]);
      apply arguments_empty_iff; exact (term_context _ _ _ _ W_type).
Qed.

Theorem post_lift_arrow_equation_typed Σ Γ variance side W E X p a b z z' comparison :
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ E star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ p (mapT E X)) -> derivable Σ (j_tm Γ a (mapT W E)) -> derivable Σ (j_tm Γ b (mapT W E)) ->
  derivable Σ (j_tm Γ z (arrv variance side W E a b)) -> derivable Σ (j_tm Γ z' (arrv variance side W E a b)) ->
  derivable Σ (j_tm Γ comparison (eqT (arrv variance side W E a b) z z')) ->
  derivable Σ (j_tm Γ (post_lift_arrow_equation variance side W E X p a b z z' comparison)
    (post_lift_arrow_equation_type variance side W E X p a b z z')).
Proof.
  intros W_type E_type X_type p_type a_type b_type z_type z'_type comparison_type.
  set (D := tel_ctx (suffix_parameters variance side)).
  set (C := lower_ty 9 (post_lift_arrow_equation_type variance side (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7))).
  set (args := [comparison; z'; z; b; a; p; X; E; W]).
  assert (formed : derivable Σ (j_ty D C)).
  { change Σ with ([] ++ Σ). apply derivable_registry_extension.
    apply (run_sound [] 33 [] _ empty_context). destruct variance, side; vm_compute; reflexivity. }
  replace (post_lift_arrow_equation_type variance side W E X p a b z z') with (C[^ args])
    by (unfold C, lower_ty; rewrite ren_ty_as_sub,
      (sub_ty_comp _ _ _ (fun i => at_ args (8 - i))) by reflexivity;
      unfold post_lift_arrow_equation_type; rewrite subst_eqT, !post_lift_cell_substitution;
      destruct variance; cbn [arrv cellT sub_ty tr_ty]; fold sub; now rewrite !subst_thenm).
  change (derivable Σ (j_tm Γ (coh D C args) (C[^ args]))).
  apply reflexivity_apply_coherence; [exact formed| |].
  - apply (coherent_b_sound 24). destruct variance, side; vm_compute; reflexivity.
  - apply substitution_iff. split; [exact (type_context _ _ _ formed)|].
    destruct variance, side; repeat (apply arguments_ext_iff; split; [|assumption]);
      apply arguments_empty_iff; exact (term_context _ _ _ _ W_type).
Qed.
