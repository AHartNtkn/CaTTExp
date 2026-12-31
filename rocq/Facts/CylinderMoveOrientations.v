(* Comparing the two directions of endpoint transport for a cylinder evaluation. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CoherenceSound ContractionReflexivityTyping DirectedPullbackCylinder
  Presupposition RunSound SubstitutionJudgment TermFormation UnaryArrowTransport.
Import ListNotations.
Local Abbreviation v := var.

Local Definition parameters side (inverse : bool) :=
  let edge a b := if inverse then eqm (v 0) (v 1) b a else eqm (v 0) (v 1) a b in
  [star; star; mapT (v 0) (v 1); mapT (v 0) (v 1); mapT (v 0) (v 1); mapT (v 0) (v 1);
   cellT side (v 0) (v 1) (v 2) (v 3); edge (v 2) (v 4); edge (v 3) (v 5)].

Local Lemma empty_context : derivable [] (j_ctx []).
Proof. eapply derive; [apply r_empty|constructor]. Qed.

Local Lemma checked_move_coherence Σ Γ D A args :
  Check.run [] 36 [] (j_ty D A) = Check.fine ->
  Decide.coherent_b 24 D A = true -> derivable Σ (j_args Γ args D) ->
  derivable Σ (j_tm Γ (coh D A args) (A[^ args])).
Proof.
  intros checked coherent arguments.
  assert (formed : derivable Σ (j_ty D A)).
  { change Σ with ([] ++ Σ). apply derivable_registry_extension.
    exact (run_sound [] 36 [] _ empty_context checked). }
  apply reflexivity_apply_coherence; [exact formed|now apply (coherent_b_sound 24)|].
  apply substitution_iff. split; [exact (type_context _ _ _ formed)|exact arguments].
Qed.

Definition unary_arrow_move_comparison_type side W X a b A B z l r :=
  eqT (cellT side W X A B)
    (mv (gap_at side) (cylinder_hom side W X) a b A B z l r)
    (move_unary_arrow (gap_at side) W X a b A B (reverse_map_equality W X a A l) (reverse_map_equality W X b B r) z).

Definition unary_arrow_move_comparison side W X a b A B z l r :=
  gencoh (parameters side false)
    (unary_arrow_move_comparison_type side (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8))
    [W; X; a; b; A; B; z; l; r].

Theorem unary_arrow_move_comparison_typed Σ Γ side W X a b A B z l r :
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ a (mapT W X)) -> derivable Σ (j_tm Γ b (mapT W X)) ->
  derivable Σ (j_tm Γ A (mapT W X)) -> derivable Σ (j_tm Γ B (mapT W X)) ->
  derivable Σ (j_tm Γ z (cellT side W X a b)) ->
  derivable Σ (j_tm Γ l (eqm W X a A)) -> derivable Σ (j_tm Γ r (eqm W X b B)) ->
  derivable Σ (j_tm Γ (unary_arrow_move_comparison side W X a b A B z l r)
    (unary_arrow_move_comparison_type side W X a b A B z l r)).
Proof.
  intros W_type X_type a_type b_type A_type B_type z_type l_type r_type.
  set (D := tel_ctx (parameters side false)).
  set (C := unary_arrow_move_comparison_type side (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0)).
  set (args := [r; l; z; B; A; b; a; X; W]).
  replace (unary_arrow_move_comparison_type side W X a b A B z l r) with (C[^ args]) by (now destruct side).
  replace (unary_arrow_move_comparison side W X a b A B z l r) with (coh D C args) by (now destruct side).
  apply (checked_move_coherence Σ Γ D C args).
  - destruct side; vm_compute; reflexivity.
  - destruct side; vm_compute; reflexivity.
  - destruct side; repeat (apply arguments_ext_iff; split; [|assumption]);
      apply arguments_empty_iff; exact (term_context _ _ _ _ W_type).
Qed.

Definition inverse_cylinder_move_type side W X a b A B z l r :=
  eqT (cellT side W X A B)
    (mv (gap_at side) (cylinder_hom side W X) a b A B z (reverse_map_equality W X A a l) (reverse_map_equality W X B b r))
    (move_unary_arrow (gap_at side) W X a b A B l r z).

Definition inverse_cylinder_move side W X a b A B z l r :=
  gencoh (parameters side true)
    (inverse_cylinder_move_type side (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8))
    [W; X; a; b; A; B; z; l; r].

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
  set (D := tel_ctx (parameters side true)).
  set (C := inverse_cylinder_move_type side (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0)).
  set (args := [r; l; z; B; A; b; a; X; W]).
  replace (inverse_cylinder_move_type side W X a b A B z l r) with (C[^ args]) by (now destruct side).
  replace (inverse_cylinder_move side W X a b A B z l r) with (coh D C args) by (now destruct side).
  apply (checked_move_coherence Σ Γ D C args).
  - destruct side; vm_compute; reflexivity.
  - destruct side; vm_compute; reflexivity.
  - destruct side; repeat (apply arguments_ext_iff; split; [|assumption]);
      apply arguments_empty_iff; exact (term_context _ _ _ _ W_type).
Qed.
