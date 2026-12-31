(* Forward interval transport along the inverse endpoint paths. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CoherenceSound ContractionReflexivityTyping DirectedPullbackCylinder
  Presupposition RunSound SubstitutionJudgment TermFormation UnaryArrowTransport.
Import ListNotations.
Local Abbreviation v := var.

Local Definition parameters side :=
  [star; star; mapT (v 0) (v 1); mapT (v 0) (v 1); mapT (v 0) (v 1); mapT (v 0) (v 1);
   cellT side (v 0) (v 1) (v 2) (v 3); eqm (v 0) (v 1) (v 4) (v 2); eqm (v 0) (v 1) (v 5) (v 3)].

Definition inverse_cylinder_move_type side W X a b A B z l r :=
  eqT (cellT side W X A B)
    (mv (gap_at side) (cylinder_hom side W X) a b A B z (reverse_map_equality W X A a l) (reverse_map_equality W X B b r))
    (move_unary_arrow (gap_at side) W X a b A B l r z).

Definition inverse_cylinder_move side W X a b A B z l r :=
  gencoh (parameters side)
    (inverse_cylinder_move_type side (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8))
    [W; X; a; b; A; B; z; l; r].

Local Lemma empty_context : derivable [] (j_ctx []).
Proof. eapply derive; [apply r_empty|constructor]. Qed.

Theorem inverse_cylinder_move_typed Σ Γ side W X a b A B z l r :
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ a (mapT W X)) -> derivable Σ (j_tm Γ b (mapT W X)) ->
  derivable Σ (j_tm Γ A (mapT W X)) -> derivable Σ (j_tm Γ B (mapT W X)) ->
  derivable Σ (j_tm Γ z (cellT side W X a b)) ->
  derivable Σ (j_tm Γ l (eqm W X A a)) -> derivable Σ (j_tm Γ r (eqm W X B b)) ->
  derivable Σ (j_tm Γ (inverse_cylinder_move side W X a b A B z l r)
    (inverse_cylinder_move_type side W X a b A B z l r)).
Proof.
  intros W_type X_type a_type b_type A_type B_type z_type l_type r_type.
  set (D := tel_ctx (parameters side)).
  set (C := inverse_cylinder_move_type side (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0)).
  set (args := [r; l; z; B; A; b; a; X; W]).
  assert (formed : derivable Σ (j_ty D C)).
  { change Σ with ([] ++ Σ). apply derivable_registry_extension.
    apply (run_sound [] 36 [] _ empty_context). destruct side; vm_compute; reflexivity. }
  replace (inverse_cylinder_move_type side W X a b A B z l r) with (C[^ args]) by (now destruct side).
  replace (inverse_cylinder_move side W X a b A B z l r) with (coh D C args) by (now destruct side).
  apply reflexivity_apply_coherence; [exact formed| |].
  - apply (coherent_b_sound 24). destruct side; vm_compute; reflexivity.
  - apply substitution_iff. split; [exact (type_context _ _ _ formed)|].
    destruct side; repeat (apply arguments_ext_iff; split; [|assumption]);
      apply arguments_empty_iff; exact (term_context _ _ _ _ W_type).
Qed.
