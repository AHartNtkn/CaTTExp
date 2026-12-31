(* The leg comparison in the assembled cone has the prescribed projection. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CoherenceSound ContractionReflexivityTyping PullbackSquarePastingLaws
  Presupposition PullbackConeComparison RunSound SubstitutionJudgment TermFormation.
Import ListNotations.
Local Abbreviation v := var.

Local Definition parameters :=
  [star; star; star; star; mapT (v 0) (v 1); mapT (v 1) (v 2); mapT (v 2) (v 3);
   mapT (v 0) (v 2); mapT (v 0) (v 2); eqm (v 0) (v 2) (v 7) (v 8);
   eqm (v 0) (v 2) (thenm (v 0) (v 1) (v 2) (v 4) (v 5)) (v 8)].

Definition rebased_pullback_leg_type W U E X k e p c a d beta :=
  let u := thenm W U E k e in
  let u_X := thenm W E X u p in
  let U_X := thenm W U X k (thenm U E X e p) in
  let a_X := thenm W E X a p in
  let beta_X := term (postc (Cel (Hm W E u a) beta) X p) in
  let h := PullbackConeComparison.projection_to_morphism W E a c u d beta in
  eqq W X U_X a_X (Lc W U E X k e p c a h d)
    (PullbackSquarePastingLaws.comparison_span W X u_X U_X a_X (assoc3 W U E X k e p) beta_X).

Definition rebased_pullback_leg W U E X k e p c a d beta :=
  gencoh parameters
    (rebased_pullback_leg_type (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) (v 9) (v 10))
    [W; U; E; X; k; e; p; c; a; d; beta].

Local Lemma empty_context : derivable [] (j_ctx []).
Proof. eapply derive; [apply r_empty|constructor]. Qed.

Theorem rebased_pullback_leg_typed Sigma Gamma W U E X k e p c a d beta :
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma U star) ->
  derivable Sigma (j_tm Gamma E star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma k (mapT W U)) -> derivable Sigma (j_tm Gamma e (mapT U E)) ->
  derivable Sigma (j_tm Gamma p (mapT E X)) -> derivable Sigma (j_tm Gamma c (mapT W E)) ->
  derivable Sigma (j_tm Gamma a (mapT W E)) ->
  derivable Sigma (j_tm Gamma d (eqm W E c a)) ->
  derivable Sigma (j_tm Gamma beta (eqm W E (thenm W U E k e) a)) ->
  derivable Sigma (j_tm Gamma (rebased_pullback_leg W U E X k e p c a d beta)
    (rebased_pullback_leg_type W U E X k e p c a d beta)).
Proof.
  intros W_type U_type E_type X_type k_type e_type p_type c_type a_type d_type beta_type.
  set (D := tel_ctx parameters).
  set (M := rebased_pullback_leg_type (v 10) (v 9) (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0)).
  set (args := [beta; d; a; c; p; e; k; X; E; U; W]).
  assert (formed : derivable Sigma (j_ty D M)).
  { change Sigma with ([] ++ Sigma). apply derivable_registry_extension.
    apply (run_sound [] 36 [] _ empty_context). vm_compute. reflexivity. }
  change (derivable Sigma (j_tm Gamma (coh D M args) (M[^ args]))).
  apply reflexivity_apply_coherence; [exact formed| |].
  - apply (coherent_b_sound 25). vm_compute. reflexivity.
  - apply substitution_iff. split; [exact (@type_context _ _ _ formed)|].
    repeat (apply arguments_ext_iff; split; [|assumption]).
    apply arguments_empty_iff. exact (@term_context _ _ _ _ W_type).
Qed.
