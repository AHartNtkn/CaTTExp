(* Forward interval endpoint transport respects equations of its arrow and both paths. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CoherenceSound ContractionReflexivityTyping Presupposition DirectedPullbackCylinder
  RunSound SubstitutionJudgment TermFormation.
Import ListNotations.
Local Abbreviation v := var.

Local Definition parameters side :=
  [star; star; mapT (v 0) (v 1); mapT (v 0) (v 1); mapT (v 0) (v 1); mapT (v 0) (v 1);
   eqm (v 0) (v 1) (v 2) (v 4); eqm (v 0) (v 1) (v 3) (v 5);
   eqm (v 0) (v 1) (v 2) (v 4); eqm (v 0) (v 1) (v 3) (v 5);
   cellT side (v 0) (v 1) (v 2) (v 3); cellT side (v 0) (v 1) (v 2) (v 3);
   eqq (v 0) (v 1) (v 2) (v 4) (v 6) (v 8); eqq (v 0) (v 1) (v 3) (v 5) (v 7) (v 9);
   eqT (cellT side (v 0) (v 1) (v 2) (v 3)) (v 10) (v 11)].

Definition cylinder_move_congruence_type side W X a b A B l r l' r' z z' :=
  let move := mv (gap_at side) (cylinder_hom side W X) a b A B in
  eqT (cellT side W X A B) (move z l r) (move z' l' r').

Definition cylinder_move_congruence side W X a b A B l r l' r' z z' kl kr kz :=
  gencoh (parameters side)
    (cylinder_move_congruence_type side (v 0) (v 1) (v 2) (v 3) (v 4) (v 5)
      (v 6) (v 7) (v 8) (v 9) (v 10) (v 11))
    [W; X; a; b; A; B; l; r; l'; r'; z; z'; kl; kr; kz].

Local Lemma empty_context : derivable [] (j_ctx []).
Proof. eapply derive; [apply r_empty|constructor]. Qed.

Theorem cylinder_move_congruence_typed Σ Γ side W X a b A B l r l' r' z z' kl kr kz :
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ a (mapT W X)) -> derivable Σ (j_tm Γ b (mapT W X)) ->
  derivable Σ (j_tm Γ A (mapT W X)) -> derivable Σ (j_tm Γ B (mapT W X)) ->
  derivable Σ (j_tm Γ l (eqm W X a A)) -> derivable Σ (j_tm Γ r (eqm W X b B)) ->
  derivable Σ (j_tm Γ l' (eqm W X a A)) -> derivable Σ (j_tm Γ r' (eqm W X b B)) ->
  derivable Σ (j_tm Γ z (cellT side W X a b)) ->
  derivable Σ (j_tm Γ z' (cellT side W X a b)) ->
  derivable Σ (j_tm Γ kl (eqq W X a A l l')) -> derivable Σ (j_tm Γ kr (eqq W X b B r r')) ->
  derivable Σ (j_tm Γ kz (eqT (cellT side W X a b) z z')) ->
  derivable Σ (j_tm Γ (cylinder_move_congruence side W X a b A B l r l' r' z z' kl kr kz)
    (cylinder_move_congruence_type side W X a b A B l r l' r' z z')).
Proof.
  intros W_type X_type a_type b_type A_type B_type l_type r_type l'_type r'_type z_type z'_type kl_type kr_type kz_type.
  set (D := tel_ctx (parameters side)).
  set (C := cylinder_move_congruence_type side (v 14) (v 13) (v 12) (v 11)
    (v 10) (v 9) (v 8) (v 7) (v 6) (v 5) (v 4) (v 3)).
  set (args := [kz; kr; kl; z'; z; r'; l'; r; l; B; A; b; a; X; W]).
  assert (formed : derivable Σ (j_ty D C)).
  { change Σ with ([] ++ Σ). apply derivable_registry_extension.
    apply (run_sound [] 36 [] _ empty_context). destruct side; vm_compute; reflexivity. }
  replace (cylinder_move_congruence_type side W X a b A B l r l' r' z z')
    with (C[^ args]) by (now destruct side).
  replace (cylinder_move_congruence side W X a b A B l r l' r' z z' kl kr kz)
    with (coh D C args) by (now destruct side).
  apply reflexivity_apply_coherence; [exact formed| |].
  - apply (coherent_b_sound 26). destruct side; vm_compute; reflexivity.
  - apply substitution_iff. split; [exact (type_context _ _ _ formed)|].
    destruct side; repeat (apply arguments_ext_iff; split; [|assumption]);
      apply arguments_empty_iff; exact (term_context _ _ _ _ W_type).
Qed.
