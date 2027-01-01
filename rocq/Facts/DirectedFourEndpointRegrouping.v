(* Regroup four endpoint changes around the first change. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CanonicalCylinderPostcomposition CoherenceSound ContractionReflexivityTyping
  CylinderEvaluationPostcomposition EndpointPathNormalForms PullbackLiftTotalArrow Presupposition RunSound SubstitutionJudgment TermFormation.
Import ListNotations.
Local Abbreviation v := var.

Section Regroup.
Context (variance : sign) (side : side)
  (W X a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 p1 q1 p2 q2 p3 q3 p4 q4 z : tm).
Local Abbreviation move := (PullbackLiftTotalArrow.move_lift_leg variance side W X).
Local Definition grouped_first :=
  move a0 b0 a2 b2 (cylinder_endpoint_chain W X a2 a1 a0 p2 p1)
    (cylinder_endpoint_chain W X b2 b1 b0 q2 q1) z.
Local Definition source := move a3 b3 a4 b4 p4 q4 (move a2 b2 a3 b3 p3 q3 grouped_first).
Local Definition regrouped_first := move a0 b0 a1 b1 p1 q1 z.
Local Definition regrouped_left := three_endpoint_paths W X a1 a2 a3 a4 p2 p3 p4.
Local Definition regrouped_right := three_endpoint_paths W X b1 b2 b3 b4 q2 q3 q4.
Local Definition target := move a1 b1 a4 b4 regrouped_left regrouped_right regrouped_first.
Definition directed_four_endpoint_regrouping_type := eqT (arrv variance side W X a4 b4) source target.
End Regroup.

Local Definition parameters variance side :=
  [star;star;
   mapT (v 0) (v 1);mapT (v 0) (v 1);mapT (v 0) (v 1);mapT (v 0) (v 1);mapT (v 0) (v 1);
   mapT (v 0) (v 1);mapT (v 0) (v 1);mapT (v 0) (v 1);mapT (v 0) (v 1);mapT (v 0) (v 1);
   eqm (v 0) (v 1) (v 3) (v 2);eqm (v 0) (v 1) (v 8) (v 7);
   eqm (v 0) (v 1) (v 4) (v 3);eqm (v 0) (v 1) (v 9) (v 8);
   eqm (v 0) (v 1) (v 5) (v 4);eqm (v 0) (v 1) (v 10) (v 9);
   eqm (v 0) (v 1) (v 6) (v 5);eqm (v 0) (v 1) (v 11) (v 10);
   arrv variance side (v 0) (v 1) (v 2) (v 7)].
Local Definition shape variance side :=
  directed_four_endpoint_regrouping_type variance side (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6)
    (v 7) (v 8) (v 9) (v 10) (v 11) (v 12) (v 13) (v 14) (v 15) (v 16) (v 17) (v 18) (v 19) (v 20).
Definition directed_four_endpoint_regrouping variance side W X a0 a1 a2 a3 a4 b0 b1 b2 b3 b4
  p1 q1 p2 q2 p3 q3 p4 q4 z :=
  gencoh (parameters variance side) (shape variance side)
    [W;X;a0;a1;a2;a3;a4;b0;b1;b2;b3;b4;p1;q1;p2;q2;p3;q3;p4;q4;z].

Local Lemma coherence variance side : coherent (tel_ctx (parameters variance side))
  (lower_ty (length (parameters variance side)) (shape variance side)).
Proof. apply (coherent_b_sound 44). destruct variance, side; vm_compute; reflexivity. Qed.

Local Lemma empty : derivable [] (j_ctx []).
Proof. eapply derive; [apply r_empty|constructor]. Qed.

Local Lemma context_typed variance side : derivable [] (j_ctx (tel_ctx (parameters variance side))).
Proof.
  destruct variance, side; apply (run_sound [] 50 [] _ empty); vm_compute; reflexivity.
Qed.

Local Lemma formed variance side : derivable [] (j_ty (tel_ctx (parameters variance side))
  (lower_ty (length (parameters variance side)) (shape variance side))).
Proof.
  pose proof (context_typed variance side) as context.
  destruct variance, side; apply (run_at_sound [] 44 60 _ _ context); vm_compute; reflexivity.
Qed.

Theorem directed_four_endpoint_regrouping_typed Σ Γ variance side W X a0 a1 a2 a3 a4 b0 b1 b2 b3 b4
  p1 q1 p2 q2 p3 q3 p4 q4 z :
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ a0 (mapT W X)) -> derivable Σ (j_tm Γ a1 (mapT W X)) ->
  derivable Σ (j_tm Γ a2 (mapT W X)) -> derivable Σ (j_tm Γ a3 (mapT W X)) ->
  derivable Σ (j_tm Γ a4 (mapT W X)) ->
  derivable Σ (j_tm Γ b0 (mapT W X)) -> derivable Σ (j_tm Γ b1 (mapT W X)) ->
  derivable Σ (j_tm Γ b2 (mapT W X)) -> derivable Σ (j_tm Γ b3 (mapT W X)) ->
  derivable Σ (j_tm Γ b4 (mapT W X)) ->
  derivable Σ (j_tm Γ p1 (eqm W X a1 a0)) -> derivable Σ (j_tm Γ q1 (eqm W X b1 b0)) ->
  derivable Σ (j_tm Γ p2 (eqm W X a2 a1)) -> derivable Σ (j_tm Γ q2 (eqm W X b2 b1)) ->
  derivable Σ (j_tm Γ p3 (eqm W X a3 a2)) -> derivable Σ (j_tm Γ q3 (eqm W X b3 b2)) ->
  derivable Σ (j_tm Γ p4 (eqm W X a4 a3)) -> derivable Σ (j_tm Γ q4 (eqm W X b4 b3)) ->
  derivable Σ (j_tm Γ z (arrv variance side W X a0 b0)) ->
  derivable Σ (j_tm Γ (directed_four_endpoint_regrouping variance side W X a0 a1 a2 a3 a4 b0 b1 b2 b3 b4
    p1 q1 p2 q2 p3 q3 p4 q4 z)
    (directed_four_endpoint_regrouping_type variance side W X a0 a1 a2 a3 a4 b0 b1 b2 b3 b4
      p1 q1 p2 q2 p3 q3 p4 q4 z)).
Proof.
  intros Wt Xt a0t a1t a2t a3t a4t b0t b1t b2t b3t b4t p1t q1t p2t q2t p3t q3t p4t q4t zt.
  set (D := tel_ctx (parameters variance side)).
  set (T := lower_ty (length (parameters variance side)) (shape variance side)).
  set (args := [z;q4;p4;q3;p3;q2;p2;q1;p1;b4;b3;b2;b1;b0;a4;a3;a2;a1;a0;X;W]).
  pose proof (derivable_registry_extension [] Σ _ (formed variance side)) as model.
  change (derivable Σ (j_tm Γ (coh D T args)
    (directed_four_endpoint_regrouping_type variance side W X a0 a1 a2 a3 a4 b0 b1 b2 b3 b4
      p1 q1 p2 q2 p3 q3 p4 q4 z))).
  replace (directed_four_endpoint_regrouping_type variance side W X a0 a1 a2 a3 a4 b0 b1 b2 b3 b4
    p1 q1 p2 q2 p3 q3 p4 q4 z) with (T[^args]) by (destruct variance, side; reflexivity).
  apply reflexivity_apply_coherence; [exact model|apply coherence|].
  apply substitution_iff. split; [exact (Presupposition.type_context _ _ _ model)|].
  unfold args, D, parameters.
  apply arguments_ext_iff. split; [|destruct variance, side; exact zt].
  repeat (apply arguments_ext_iff; split; [|assumption]).
  apply arguments_empty_iff. exact (term_context _ _ _ _ Wt).
Qed.
