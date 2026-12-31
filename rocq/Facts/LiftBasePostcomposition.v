(* Naturality of the prescribed base arrow under postcomposition. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CoherenceSound ContractionReflexivityTyping LiftBaseEquation
  Presupposition RunSound SubstitutionJudgment TermFormation.
Import ListNotations.
Local Abbreviation v := var.

Local Definition parameters variance side :=
  [star; star; star; mapT (v 0) (v 1); mapT (v 0) (v 1); mapT (v 0) (v 1);
   eqm (v 0) (v 1) (v 4) (v 5); arrv variance side (v 0) (v 1) (v 3) (v 5); mapT (v 1) (v 2)].

Definition lift_base_postcomposition_type variance side W S X before after target k phi p :=
  let on a := thenm W S X a p in
  let original := lift_base_arrow variance side W S before after target k phi in
  let projected := term (postc (celv variance side W S before after original) X p) in
  let new := lift_base_arrow variance side W X (on before) (on after) (on target)
    (term (postc (Cel (Hm W S after target) k) X p))
    (term (postc (celv variance side W S before target phi) X p)) in
  eqT (arrv variance side W X (on before) (on after)) projected new.

Definition lift_base_postcomposition variance side W S X before after target k phi p :=
  gencoh (parameters variance side)
    (lift_base_postcomposition_type variance side (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8))
    [W; S; X; before; after; target; k; phi; p].

Local Lemma empty_context : derivable [] (j_ctx []).
Proof. eapply derive; [apply r_empty|constructor]. Qed.

Theorem lift_base_postcomposition_typed Σ Γ variance side W S X before after target k phi p :
  derivable Σ (j_tm Γ W star) ->
  derivable Σ (j_tm Γ S star) ->
  derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ before (mapT W S)) ->
  derivable Σ (j_tm Γ after (mapT W S)) ->
  derivable Σ (j_tm Γ target (mapT W S)) ->
  derivable Σ (j_tm Γ k (eqm W S after target)) ->
  derivable Σ (j_tm Γ phi (arrv variance side W S before target)) ->
  derivable Σ (j_tm Γ p (mapT S X)) ->
  derivable Σ (j_tm Γ (lift_base_postcomposition variance side W S X before after target k phi p)
    (lift_base_postcomposition_type variance side W S X before after target k phi p)).
Proof.
  intros W_type S_type X_type before_type after_type target_type k_type phi_type p_type.
  set (D := tel_ctx (parameters variance side)).
  set (C := lift_base_postcomposition_type variance side (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0)).
  set (args := [p; phi; k; target; after; before; X; S; W]).
  assert (formed : derivable Σ (j_ty D C)).
  { change Σ with ([] ++ Σ). apply derivable_registry_extension.
    apply (run_sound [] 35 [] _ empty_context). destruct variance, side; vm_compute; reflexivity. }
  replace (lift_base_postcomposition_type variance side W S X before after target k phi p) with (C[^ args])
    by (now destruct variance, side).
  replace (lift_base_postcomposition variance side W S X before after target k phi p)
    with (coh D C args) by (now destruct variance, side).
  apply reflexivity_apply_coherence; [exact formed| |].
  - apply (coherent_b_sound 22). destruct variance, side; vm_compute; reflexivity.
  - apply substitution_iff. split; [exact (type_context _ _ _ formed)|].
    destruct variance, side; repeat (apply arguments_ext_iff; split; [|assumption]);
      apply arguments_empty_iff; exact (term_context _ _ _ _ W_type).
Qed.
