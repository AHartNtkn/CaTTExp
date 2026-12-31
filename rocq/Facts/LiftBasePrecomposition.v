(* Naturality of the prescribed base arrow under precomposition. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CoherenceSound ConeSubstitution ContractionReflexivityTyping FibrationSubstitution
  GenericTemplateInstantiation LiftBaseEquation NamedTermSubstitution PasteSubstitution Presupposition RunSound
  SubstitutionJudgment TermFormation.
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
  set (args := [W; T; S; h; before; after; target; k; phi]).
  set (C := lower_ty (length args) (lift_base_precomposition_type variance side (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8))).
  assert (formed : derivable Σ (j_ty D C)).
  { change Σ with ([] ++ Σ). apply derivable_registry_extension.
    assert (context : derivable [] (j_ctx D)) by
      (apply (run_sound [] 35 [] _ empty_context); destruct variance, side; vm_compute; reflexivity).
    apply (run_sound [] 35 _ _ context). destruct variance, side; vm_compute; reflexivity. }
  let current := lazymatch goal with |- ?current => current end in
  replace current with (derivable Σ (j_tm Γ (coh D C (rev args)) (C[^ rev args])))
    by (destruct variance, side; lazy; reflexivity).
  apply reflexivity_apply_coherence; [exact formed| |].
  - apply (coherent_b_sound 22). destruct variance, side; vm_compute; reflexivity.
  - apply substitution_iff. split; [exact (type_context _ _ _ formed)|].
    destruct variance, side; repeat (apply arguments_ext_iff; split; [|assumption]);
      apply arguments_empty_iff; exact (term_context _ _ _ _ W_type).
Qed.
