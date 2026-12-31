(* A commuting comparison at the target identifies the two transported arrows. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CoherenceSound ContractionReflexivityTyping Presupposition PullbackLiftTotalArrow
  RunSound SubstitutionJudgment TermFormation UnaryArrowTransport.
Import ListNotations.
Local Abbreviation v := var.

Local Definition chain W X a b c h k :=
  glue (mH W X) [a; b; c] [(0, 1, h); (1, 2, k)] 0 2.

Local Definition target_coherence W X a b c h p q :=
  eqq W X a c p (chain W X a b c h q).

Local Definition parameters variance side :=
  [star; star; mapT (v 0) (v 1); mapT (v 0) (v 1); mapT (v 0) (v 1); mapT (v 0) (v 1); mapT (v 0) (v 1);
   eqm (v 0) (v 1) (v 2) (v 3); eqm (v 0) (v 1) (v 4) (v 5);
   eqm (v 0) (v 1) (v 4) (v 6); eqm (v 0) (v 1) (v 5) (v 6);
   target_coherence (v 0) (v 1) (v 4) (v 5) (v 6) (v 8) (v 9) (v 10);
   arrv variance side (v 0) (v 1) (v 3) (v 6)].

Definition pullback_arrow_square_transport_type variance side W X a b A B C l r p q z :=
  let move := PullbackLiftTotalArrow.move_lift_leg variance side W X in
  let total := move b C a A l p z in
  let base := move b C b B (reflT (mapT W X) b) q z in
  eqT (arrv variance side W X b B)
    (move a A b B (reverse_map_equality W X a b l) (reverse_map_equality W X A B r) total)
    base.

Definition pullback_arrow_square_transport variance side W X a b A B C l r p q agreement z :=
  gencoh (parameters variance side)
    (pullback_arrow_square_transport_type variance side (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6)
      (v 7) (v 8) (v 9) (v 10) (v 12))
    [W; X; a; b; A; B; C; l; r; p; q; agreement; z].

Local Lemma empty_context : derivable [] (j_ctx []).
Proof. eapply derive; [apply r_empty|constructor]. Qed.

Theorem pullback_arrow_square_transport_typed Σ Γ variance side W X a b A B C l r p q agreement z :
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ a (mapT W X)) -> derivable Σ (j_tm Γ b (mapT W X)) ->
  derivable Σ (j_tm Γ A (mapT W X)) -> derivable Σ (j_tm Γ B (mapT W X)) ->
  derivable Σ (j_tm Γ C (mapT W X)) ->
  derivable Σ (j_tm Γ l (eqm W X a b)) -> derivable Σ (j_tm Γ r (eqm W X A B)) ->
  derivable Σ (j_tm Γ p (eqm W X A C)) -> derivable Σ (j_tm Γ q (eqm W X B C)) ->
  derivable Σ (j_tm Γ agreement (target_coherence W X A B C r p q)) ->
  derivable Σ (j_tm Γ z (arrv variance side W X b C)) ->
  derivable Σ (j_tm Γ (pullback_arrow_square_transport variance side W X a b A B C l r p q agreement z)
    (pullback_arrow_square_transport_type variance side W X a b A B C l r p q z)).
Proof.
  intros W_type X_type a_type b_type A_type B_type C_type l_type r_type p_type q_type agreement_type z_type.
  set (D := tel_ctx (parameters variance side)).
  set (T := pullback_arrow_square_transport_type variance side (v 12) (v 11) (v 10) (v 9)
    (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 2) (v 0)).
  set (args := [z; agreement; q; p; r; l; C; B; A; b; a; X; W]).
  assert (formed : derivable Σ (j_ty D T)).
  { change Σ with ([] ++ Σ). apply derivable_registry_extension.
    apply (run_sound [] 36 [] _ empty_context). destruct variance, side; vm_compute; reflexivity. }
  replace (pullback_arrow_square_transport_type variance side W X a b A B C l r p q z)
    with (T[^ args]) by (now destruct variance, side).
  replace (pullback_arrow_square_transport variance side W X a b A B C l r p q agreement z)
    with (coh D T args) by (now destruct variance, side).
  apply reflexivity_apply_coherence; [exact formed| |].
  - apply (coherent_b_sound 25). destruct variance, side; vm_compute; reflexivity.
  - apply substitution_iff. split; [exact (type_context _ _ _ formed)|].
    destruct variance, side; repeat (apply arguments_ext_iff; split; [|assumption]);
      apply arguments_empty_iff; exact (term_context _ _ _ _ W_type).
Qed.
