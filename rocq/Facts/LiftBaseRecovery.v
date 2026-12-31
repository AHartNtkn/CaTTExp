(* Recover the prescribed base arrow from a lift equation. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CoherenceSound ContractionReflexivityTyping FibrationUnaryWhiskering LiftBaseEquation ProductProjectionTyping PullbackLiftBaseEquation
  Presupposition RunSound SubstitutionJudgment TermFormation.
Import ListNotations.
Local Abbreviation v := var.

Local Definition parameters variance side :=
  LiftBaseEquation.base_arrow_parameters variance side ++
  [arrv variance side (v 0) (v 1) (v 2) (v 3);
   lift_base_equation_type variance side (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7)].

Local Definition result variance side W S before after target k phi projected :=
  eqT (arrv variance side W S before after) projected
    (lift_base_arrow variance side W S before after target k phi).

Definition lift_base_recovery variance side W S before after target k phi projected equation :=
  gencoh (parameters variance side) (result variance side (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7))
    [W; S; before; after; target; k; phi; projected; equation].

Local Lemma empty_context : derivable [] (j_ctx []).
Proof. eapply derive; [apply r_empty|constructor]. Qed.

Theorem lift_base_recovery_typed Σ Γ variance side W S before after target k phi projected equation :
  derivable Σ (j_tm Γ W star) ->
  derivable Σ (j_tm Γ S star) ->
  derivable Σ (j_tm Γ before (mapT W S)) ->
  derivable Σ (j_tm Γ after (mapT W S)) ->
  derivable Σ (j_tm Γ target (mapT W S)) ->
  derivable Σ (j_tm Γ k (eqm W S after target)) ->
  derivable Σ (j_tm Γ phi (arrv variance side W S before target)) ->
  derivable Σ (j_tm Γ projected (arrv variance side W S before after)) ->
  derivable Σ (j_tm Γ equation (lift_base_equation_type variance side W S before after target k phi projected)) ->
  derivable Σ (j_tm Γ (lift_base_recovery variance side W S before after target k phi projected equation)
    (result variance side W S before after target k phi projected)).
Proof.
  intros W_type S_type before_type after_type target_type k_type phi_type projected_type equation_type.
  set (D := tel_ctx (parameters variance side)).
  set (C := result variance side (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 2) (v 1)).
  set (args := [equation; projected; phi; k; target; after; before; S; W]).
  assert (formed : derivable Σ (j_ty D C)).
  { change Σ with ([] ++ Σ). apply derivable_registry_extension.
    apply (run_sound [] 30 [] _ empty_context). destruct variance, side; vm_compute; reflexivity. }
  replace (result variance side W S before after target k phi projected) with (C[^ args])
    by (now destruct variance, side).
  replace (lift_base_recovery variance side W S before after target k phi projected equation)
    with (coh D C args) by (now destruct variance, side).
  apply reflexivity_apply_coherence; [exact formed| |].
  - apply (coherent_b_sound 18). destruct variance, side; vm_compute; reflexivity.
  - apply substitution_iff. split; [exact (type_context _ _ _ formed)|].
    destruct variance, side; repeat (apply arguments_ext_iff; split; [|assumption]);
      apply arguments_empty_iff; exact (term_context _ _ _ _ W_type).
Qed.

Theorem lift_base_recover_original_typed Σ Γ variance side W E S q g a f k phi ell c :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ W star) ->
  derivable Σ (j_tm Γ E star) ->
  derivable Σ (j_tm Γ S star) ->
  derivable Σ (j_tm Γ q (mapT E S)) ->
  derivable Σ (j_tm Γ g (mapT W E)) ->
  derivable Σ (j_tm Γ a (mapT W E)) ->
  derivable Σ (j_tm Γ f (mapT W S)) ->
  let before := thenm W E S g q in let after := thenm W E S a q in
  derivable Σ (j_tm Γ k (eqm W S after f)) ->
  derivable Σ (j_tm Γ phi (arrv variance side W S before f)) ->
  derivable Σ (j_tm Γ ell (arrv variance side W E g a)) ->
  derivable Σ (j_tm Γ c (lift_ty variance side E S q W g f phi 3 a k ell (var 0) (var 0))) ->
  let projected := post_lift_cell variance side W E S g a ell q in
  derivable Σ (j_tm Γ (lift_base_recovery variance side W S before after f k phi projected c)
    (result variance side W S before after f k phi projected)).
Proof.
  intros registry W_type E_type S_type q_type g_type a_type f_type before after
    k_type phi_type ell_type equation projected.
  pose proof (thenm_typed Σ Γ W E S g q W_type E_type S_type g_type q_type) as before_type.
  pose proof (thenm_typed Σ Γ W E S a q W_type E_type S_type a_type q_type) as after_type.
  pose proof (post_lift_cell_typed Σ Γ variance side W E S g a ell q registry
    W_type E_type S_type g_type a_type ell_type q_type) as projected_type.
  rewrite <- PullbackLiftBaseEquation.base_equation_is_lift_ty in equation.
  now apply lift_base_recovery_typed.
Qed.
