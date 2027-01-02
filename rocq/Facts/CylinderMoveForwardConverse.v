(* Reverse the comparison of a transported directed arrow. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CoherenceSound ContractionReflexivityTyping DirectedPullbackCylinder
  Presupposition PullbackLiftTotalArrow RunSound SubstitutionJudgment TermFormation.
Import ListNotations.
Local Abbreviation v := var.

Local Definition backward s W X a b A B l r y :=
  PullbackLiftTotalArrow.move_lift_leg Cocart s W X A B a b l r y.
Local Definition forward s W X a b A B l r x :=
  mv (gap_at s) (cylinder_hom s W X) a b A B x l r.
Definition cylinder_move_forward_converse_type s W X a b A B l r x y :=
  eqT (cellT s W X A B) (forward s W X a b A B l r x) y.
Local Definition parameters s :=
  [star; star; mapT (v 0) (v 1); mapT (v 0) (v 1); mapT (v 0) (v 1); mapT (v 0) (v 1);
   eqm (v 0) (v 1) (v 2) (v 4); eqm (v 0) (v 1) (v 3) (v 5);
   cellT s (v 0) (v 1) (v 2) (v 3); cellT s (v 0) (v 1) (v 4) (v 5);
   eqT (cellT s (v 0) (v 1) (v 2) (v 3)) (v 8)
     (backward s (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 9))].
Local Definition template s :=
  cylinder_move_forward_converse_type s (v 10) (v 9) (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 2) (v 1).
Definition cylinder_move_forward_converse s W X a b A B l r x y h :=
  coh (tel_ctx (parameters s)) (template s) [h; y; x; r; l; B; A; b; a; X; W].
Local Lemma instantiate s W X a b A B l r x y h :
  (template s)[^ [h; y; x; r; l; B; A; b; a; X; W]] =
    cylinder_move_forward_converse_type s W X a b A B l r x y.
Proof. destruct s; reflexivity. Qed.
Local Lemma empty_context : derivable [] (j_ctx []).
Proof. eapply derive; [apply r_empty|constructor]. Qed.

Theorem cylinder_move_forward_converse_typed Σ Γ s W X a b A B l r x y h :
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ a (mapT W X)) -> derivable Σ (j_tm Γ b (mapT W X)) ->
  derivable Σ (j_tm Γ A (mapT W X)) -> derivable Σ (j_tm Γ B (mapT W X)) ->
  derivable Σ (j_tm Γ l (eqm W X a A)) -> derivable Σ (j_tm Γ r (eqm W X b B)) ->
  derivable Σ (j_tm Γ x (cellT s W X a b)) -> derivable Σ (j_tm Γ y (cellT s W X A B)) ->
  derivable Σ (j_tm Γ h (eqT (cellT s W X a b) x (backward s W X a b A B l r y))) ->
  derivable Σ (j_tm Γ (cylinder_move_forward_converse s W X a b A B l r x y h)
    (cylinder_move_forward_converse_type s W X a b A B l r x y)).
Proof.
  intros Wt Xt atype btype At Bt lt rt xt yt ht.
  assert (formed : derivable Σ (j_ty (tel_ctx (parameters s)) (template s))).
  { change Σ with ([] ++ Σ). apply derivable_registry_extension.
    apply (run_sound [] 53 [] _ empty_context). destruct s; vm_compute; reflexivity. }
  unfold cylinder_move_forward_converse; rewrite <- (instantiate s W X a b A B l r x y h).
  apply reflexivity_apply_coherence; [exact formed| |].
  - apply (coherent_b_sound 36). destruct s; vm_compute; reflexivity.
  - apply substitution_iff. split; [exact (type_context _ _ _ formed)|].
    destruct s; repeat (apply arguments_ext_iff; split; [|assumption]);
      apply arguments_empty_iff; exact (term_context _ _ _ _ Wt).
Qed.
