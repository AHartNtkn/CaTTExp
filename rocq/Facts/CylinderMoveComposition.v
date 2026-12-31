(* Consecutive forward endpoint transports of an interval evaluation compose. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CoherenceSound ContractionReflexivityTyping Presupposition
  RunSound SubstitutionJudgment TermFormation DirectedPullbackCylinder.
Import ListNotations.
Local Abbreviation v := var.

Local Definition parameters side :=
  [star; star; mapT (v 0) (v 1); mapT (v 0) (v 1); mapT (v 0) (v 1); mapT (v 0) (v 1);
   mapT (v 0) (v 1); mapT (v 0) (v 1); cellT side (v 0) (v 1) (v 2) (v 3);
   eqm (v 0) (v 1) (v 2) (v 4); eqm (v 0) (v 1) (v 3) (v 5);
   eqm (v 0) (v 1) (v 4) (v 6); eqm (v 0) (v 1) (v 5) (v 7)].

Local Definition chain W X a b c h k :=
  glue (mH W X) [a; b; c] [(0, 1, h); (1, 2, k)] 0 2.

Definition cylinder_move_composition_type side W X a b A B C D z l r l' r' :=
  let move := mv (gap_at side) (cylinder_hom side W X) in
  eqT (cellT side W X C D)
    (move A B C D (move a b A B z l r) l' r')
    (move a b C D z (chain W X a A C l l') (chain W X b B D r r')).

Definition cylinder_move_composition side W X a b A B C D z l r l' r' :=
  gencoh (parameters side)
    (cylinder_move_composition_type side (v 0) (v 1) (v 2) (v 3)
      (v 4) (v 5) (v 6) (v 7) (v 8) (v 9) (v 10) (v 11) (v 12))
    [W; X; a; b; A; B; C; D; z; l; r; l'; r'].

Local Lemma empty_context : derivable [] (j_ctx []).
Proof. eapply derive; [apply r_empty|constructor]. Qed.

Theorem cylinder_move_composition_typed Σ Γ side W X a b A B C D z l r l' r' :
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ a (mapT W X)) -> derivable Σ (j_tm Γ b (mapT W X)) ->
  derivable Σ (j_tm Γ A (mapT W X)) -> derivable Σ (j_tm Γ B (mapT W X)) ->
  derivable Σ (j_tm Γ C (mapT W X)) -> derivable Σ (j_tm Γ D (mapT W X)) ->
  derivable Σ (j_tm Γ z (cellT side W X a b)) ->
  derivable Σ (j_tm Γ l (eqm W X a A)) -> derivable Σ (j_tm Γ r (eqm W X b B)) ->
  derivable Σ (j_tm Γ l' (eqm W X A C)) -> derivable Σ (j_tm Γ r' (eqm W X B D)) ->
  derivable Σ (j_tm Γ (cylinder_move_composition side W X a b A B C D z l r l' r')
    (cylinder_move_composition_type side W X a b A B C D z l r l' r')).
Proof.
  intros W_type X_type a_type b_type A_type B_type C_type D_type z_type l_type r_type l'_type r'_type.
  set (K := tel_ctx (parameters side)).
  set (T := cylinder_move_composition_type side (v 12) (v 11) (v 10) (v 9)
    (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0)).
  set (args := [r'; l'; r; l; z; D; C; B; A; b; a; X; W]).
  assert (formed : derivable Σ (j_ty K T)).
  { change Σ with ([] ++ Σ). apply derivable_registry_extension.
    apply (run_sound [] 35 [] _ empty_context). destruct side; vm_compute; reflexivity. }
  replace (cylinder_move_composition_type side W X a b A B C D z l r l' r') with (T[^ args])
    by (now destruct side).
  replace (cylinder_move_composition side W X a b A B C D z l r l' r')
    with (coh K T args) by (now destruct side).
  apply reflexivity_apply_coherence; [exact formed| |].
  - apply (coherent_b_sound 25). destruct side; vm_compute; reflexivity.
  - apply substitution_iff. split; [exact (type_context _ _ _ formed)|].
    destruct side; repeat (apply arguments_ext_iff; split; [|assumption]);
      apply arguments_empty_iff; exact (term_context _ _ _ _ W_type).
Qed.
