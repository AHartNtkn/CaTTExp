(* Naturality of the prescribed base arrow under precomposition. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CoherenceSound ConeSubstitution ContractionReflexivityTyping FibrationSubstitution
  LiftBaseEquation NamedTermSubstitution PasteSubstitution Presupposition RunSound
  Substitution SubstitutionJudgment TermFormation.
Import ListNotations.
Local Abbreviation v := var.

Local Definition parameters variance side :=
  [star; star; star; mapT (v 0) (v 1); mapT (v 1) (v 2); mapT (v 1) (v 2); mapT (v 1) (v 2);
   eqm (v 1) (v 2) (v 5) (v 6); arrv variance side (v 1) (v 2) (v 4) (v 6)].

Definition lift_base_precomposition_type variance side W T S h before after target k phi :=
  let on a := thenm W T S h a in
  let original := lift_base_arrow variance side T S before after target k phi in
  let restricted := term (pre W h (celv variance side T S before after original)) in
  let new := lift_base_arrow variance side W S (on before) (on after) (on target)
    (wh W T S h after target k) (term (pre W h (celv variance side T S before target phi))) in
  eqT (arrv variance side W S (on before) (on after)) restricted new.

Local Lemma precomposition_type_substitution sigma variance side W T S h before after target k phi :
  sub_ty sigma (lift_base_precomposition_type variance side W T S h before after target k phi) =
  lift_base_precomposition_type variance side (sub sigma W) (sub sigma T) (sub sigma S) (sub sigma h)
    (sub sigma before) (sub sigma after) (sub sigma target) (sub sigma k) (sub sigma phi).
Proof.
  unfold lift_base_precomposition_type. cbv zeta.
  rewrite subst_eqT. unfold lift_base_arrow.
  rewrite !subst_gencoh. cbn [sub_args map].
  repeat match goal with
  | |- context [sub sigma (term (pre ?host ?map ?cell))] =>
      progress change (sub sigma (term (pre host map cell)))
        with (term (sub_cel sigma (pre host map cell)))
  end.
  rewrite !pre_celv_substitution, subst_gencoh. cbn [sub_args map].
  rewrite !subst_thenm, subst_wh.
  destruct variance; cbn [arrv cellT sub_ty tr_ty]; fold sub; now rewrite !subst_thenm.
Qed.

Definition lift_base_precomposition variance side W T S h before after target k phi :=
  gencoh (parameters variance side)
    (lift_base_precomposition_type variance side (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8))
    [W; T; S; h; before; after; target; k; phi].

Local Lemma empty_context : derivable [] (j_ctx []).
Proof. eapply derive; [apply r_empty|constructor]. Qed.

Theorem lift_base_precomposition_typed Σ Γ variance side W T S h before after target k phi :
  derivable Σ (j_tm Γ W star) ->
  derivable Σ (j_tm Γ T star) ->
  derivable Σ (j_tm Γ S star) ->
  derivable Σ (j_tm Γ h (mapT W T)) ->
  derivable Σ (j_tm Γ before (mapT T S)) ->
  derivable Σ (j_tm Γ after (mapT T S)) ->
  derivable Σ (j_tm Γ target (mapT T S)) ->
  derivable Σ (j_tm Γ k (eqm T S after target)) ->
  derivable Σ (j_tm Γ phi (arrv variance side T S before target)) ->
  derivable Σ (j_tm Γ (lift_base_precomposition variance side W T S h before after target k phi)
    (lift_base_precomposition_type variance side W T S h before after target k phi)).
Proof.
  intros W_type T_type S_type h_type before_type after_type target_type k_type phi_type.
  set (D := tel_ctx (parameters variance side)).
  set (C := lower_ty 9 (lift_base_precomposition_type variance side (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8))).
  set (args := [phi; k; target; after; before; h; S; T; W]).
  assert (formed : derivable Σ (j_ty D C)).
  { change Σ with ([] ++ Σ). apply derivable_registry_extension.
    apply (run_sound [] 35 [] _ empty_context). destruct variance, side; vm_compute; reflexivity. }
  replace (lift_base_precomposition_type variance side W T S h before after target k phi) with (C[^ args])
    by (unfold C, lower_ty; rewrite ren_ty_as_sub,
      (sub_ty_comp _ _ _ (fun i => at_ args (8 - i))) by reflexivity;
      rewrite precomposition_type_substitution; reflexivity).
  change (derivable Σ (j_tm Γ (coh D C args) (C[^ args]))).
  apply reflexivity_apply_coherence; [exact formed| |].
  - apply (coherent_b_sound 22). destruct variance, side; vm_compute; reflexivity.
  - apply substitution_iff. split; [exact (type_context _ _ _ formed)|].
    destruct variance, side; repeat (apply arguments_ext_iff; split; [|assumption]);
      apply arguments_empty_iff; exact (term_context _ _ _ _ W_type).
Qed.
