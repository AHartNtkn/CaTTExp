(* Read the directed evaluation in a prescribed endpoint frame. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CylinderEvaluationComparison CylinderEvaluationPostcomposition CylinderMoveLaws
  DirectedArrowEquality DirectedPullbackCylinder LaxCommaProjectionTransport Presupposition ResultTypeFormation UnaryPathAlgebra.

Section Rebase.
Context (s : side) (W X a b A B C D z w u l r L R h k left right el er : tm).
Local Definition move := mv (gap_at s) (cylinder_hom s W X) a b C D z.
Local Definition old_left := cylinder_endpoint_chain W X a A C l L.
Local Definition old_right := cylinder_endpoint_chain W X b B D r R.
Local Definition reverse_left := unary_path_comparison_reverse W X a C old_left left el.
Local Definition reverse_right := unary_path_comparison_reverse W X b D old_right right er.
Local Definition transport :=
  cylinder_move_congruence s W X a b C D left right old_left old_right z z reverse_left reverse_right
    (reflT (cellT s W X a b) z).
Local Definition readout := cylinder_evaluation_comparison s W X a b A B C D z w u l r L R h k.
Definition cylinder_evaluation_rebase :=
  directed_arrow_equality_chain Cocart s W X C D (move left right) (move old_left old_right) u transport readout.
Definition cylinder_evaluation_rebase_type := eqT (cellT s W X C D) (move left right) u.
End Rebase.

Local Lemma arrow_ends Σ Γ s W X C D x y :
  derivable Σ (j_ty Γ (eqT (cellT s W X C D) x y)) ->
  derivable Σ (j_tm Γ x (cellT s W X C D)) /\ derivable Σ (j_tm Γ y (cellT s W X C D)).
Proof. destruct s; now apply typed_cell_endpoints. Qed.

Theorem cylinder_evaluation_rebase_typed Σ Γ s W X a b A B C D z w u l r L R h k left right el er :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ a (mapT W X)) -> derivable Σ (j_tm Γ b (mapT W X)) ->
  derivable Σ (j_tm Γ A (mapT W X)) -> derivable Σ (j_tm Γ B (mapT W X)) ->
  derivable Σ (j_tm Γ C (mapT W X)) -> derivable Σ (j_tm Γ D (mapT W X)) ->
  derivable Σ (j_tm Γ z (cellT s W X a b)) -> derivable Σ (j_tm Γ w (cellT s W X A B)) ->
  derivable Σ (j_tm Γ u (cellT s W X C D)) ->
  derivable Σ (j_tm Γ l (eqm W X a A)) -> derivable Σ (j_tm Γ r (eqm W X b B)) ->
  derivable Σ (j_tm Γ L (eqm W X A C)) -> derivable Σ (j_tm Γ R (eqm W X B D)) ->
  derivable Σ (j_tm Γ h
    (eqT (cellT s W X A B) (mv (gap_at s) (cylinder_hom s W X) a b A B z l r) w)) ->
  derivable Σ (j_tm Γ k
    (eqT (cellT s W X C D) (mv (gap_at s) (cylinder_hom s W X) A B C D w L R) u)) ->
  derivable Σ (j_tm Γ left (eqm W X a C)) -> derivable Σ (j_tm Γ right (eqm W X b D)) ->
  derivable Σ (j_tm Γ el (eqq W X a C (cylinder_endpoint_chain W X a A C l L) left)) ->
  derivable Σ (j_tm Γ er (eqq W X b D (cylinder_endpoint_chain W X b B D r R) right)) ->
  derivable Σ (j_tm Γ (cylinder_evaluation_rebase s W X a b A B C D z w u l r L R h k left right el er)
    (cylinder_evaluation_rebase_type s W X a b C D z u left right)).
Proof.
  intros registry Wt Xt atype btype At Bt Ct Dt zt wt ut lt rt Lt Rt ht kt left_t right_t etl etr.
  pose proof (CylinderEvaluationComparison.cylinder_evaluation_comparison_typed s W X a b A B C D z w u l r L R h k
    Σ Γ registry Wt Xt atype btype At Bt Ct Dt zt wt ut lt rt Lt Rt ht kt) as pasted.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry etl)) as el_type.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry etr)) as er_type.
  apply typed_cell_endpoints in el_type as [old_l _].
  apply typed_cell_endpoints in er_type as [old_r _].
  pose proof (unary_path_comparison_reverse_typed _ _ _ _ _ _ _ _ _
    Wt Xt atype Ct old_l left_t etl) as back_l.
  pose proof (unary_path_comparison_reverse_typed _ _ _ _ _ _ _ _ _
    Wt Xt btype Dt old_r right_t etr) as back_r.
  pose proof (cylinder_move_congruence_typed _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    Wt Xt atype btype Ct Dt left_t right_t old_l old_r zt zt back_l back_r
    (directed_arrow_refl_typed Σ Γ Cocart s W X a b z registry zt)) as aligned.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry aligned)) as aligned_type.
  destruct (arrow_ends Σ Γ s W X C D _ _ aligned_type) as [from_t via_t].
  exact (directed_arrow_equality_chain_typed Σ Γ Cocart s W X C D _ _ u _ _
    registry Wt Xt Ct Dt from_t via_t ut aligned pasted).
Qed.
