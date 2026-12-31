(* Moving the evaluation of both cylinders to their prescribed endpoints. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CanonicalCylinderPostcomposition ContractionReflexivity CylinderEvaluationPostcomposition
  CylinderMoveComposition CylinderMoveCongruence DirectedArrowEquality DirectedPullbackCylinder
  LaxCommaProjectionTransport LiftArrowTransformEquations Presupposition ResultTypeFormation.

Section Evaluation.
Context (side : side) (W X a b A B C D z w u l r L R h k : tm).
Local Definition move := mv (gap_at side) (cylinder_hom side W X).
Local Definition from := move a b A B z l r.
Local Definition finish := move A B C D w L R.
Local Definition start_path := cylinder_endpoint_chain W X a A C l L.
Local Definition finish_path := cylinder_endpoint_chain W X b B D r R.
Local Definition step0 := move a b C D z start_path finish_path.
Local Definition step1 := move A B C D from L R.
Local Definition e0 := directed_arrow_equality_reverse Cocart side W X C D step1 step0
  (cylinder_move_composition side W X a b A B C D z l r L R).
Local Definition e1 := cylinder_move_congruence side W X A B C D L R L R from w
  (reflT (eqm W X A C) L) (reflT (eqm W X B D) R) h.
Local Definition chord := directed_arrow_equality_chain Cocart side W X C D.

Definition cylinder_evaluation_comparison_type := eqT (cellT side W X C D) step0 u.
Definition cylinder_evaluation_comparison := chord step0 finish u (chord step0 step1 finish e0 e1) k.

Local Lemma ends Sigma Gamma slot p q z0 z1 :
  derivable Sigma (j_ty Gamma (eqT (cellT slot W X p q) z0 z1)) ->
  derivable Sigma (j_tm Gamma z0 (cellT slot W X p q)) /\ derivable Sigma (j_tm Gamma z1 (cellT slot W X p q)).
Proof. destruct slot; intro formed; now apply typed_cell_endpoints in formed. Qed.

Theorem cylinder_evaluation_comparison_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma a (mapT W X)) -> derivable Sigma (j_tm Gamma b (mapT W X)) ->
  derivable Sigma (j_tm Gamma A (mapT W X)) -> derivable Sigma (j_tm Gamma B (mapT W X)) ->
  derivable Sigma (j_tm Gamma C (mapT W X)) -> derivable Sigma (j_tm Gamma D (mapT W X)) ->
  derivable Sigma (j_tm Gamma z (cellT side W X a b)) ->
  derivable Sigma (j_tm Gamma w (cellT side W X A B)) -> derivable Sigma (j_tm Gamma u (cellT side W X C D)) ->
  derivable Sigma (j_tm Gamma l (eqm W X a A)) -> derivable Sigma (j_tm Gamma r (eqm W X b B)) ->
  derivable Sigma (j_tm Gamma L (eqm W X A C)) -> derivable Sigma (j_tm Gamma R (eqm W X B D)) ->
  derivable Sigma (j_tm Gamma h (eqT (cellT side W X A B) from w)) ->
  derivable Sigma (j_tm Gamma k (eqT (cellT side W X C D) finish u)) ->
  derivable Sigma (j_tm Gamma cylinder_evaluation_comparison cylinder_evaluation_comparison_type).
Proof.
  intros registry W_type X_type a_type b_type A_type B_type C_type D_type z_type w_type u_type l_type r_type L_type R_type h_type k_type.
  pose proof (cylinder_move_composition_typed Sigma Gamma side W X a b A B C D z l r L R
    W_type X_type a_type b_type A_type B_type C_type D_type z_type l_type r_type L_type R_type) as merged.
  destruct (ends Sigma Gamma side C D _ _ (Logic.proj2 (term_presupposition _ _ _ _ registry merged)))
    as [step1_type step0_type].
  pose proof (directed_arrow_refl_typed Sigma Gamma Cocart side W X C D step1 registry step1_type) as refl1.
  pose proof (LaxCommaProjectionTransport.chain_typed Sigma Gamma Cocart side W X C D step1 step0 step1 _ _
    W_type X_type C_type D_type step1_type step0_type step1_type merged refl1) as eq0.
  destruct (ends Sigma Gamma side A B _ _ (Logic.proj2 (term_presupposition _ _ _ _ registry h_type)))
    as [from_type _].
  destruct (ends Sigma Gamma side C D _ _ (Logic.proj2 (term_presupposition _ _ _ _ registry k_type)))
    as [finish_type _].
  pose proof (LiftArrowTransformEquations.map_path_refl_typed Sigma Gamma W X A C L registry L_type) as refl_l.
  pose proof (LiftArrowTransformEquations.map_path_refl_typed Sigma Gamma W X B D R registry R_type) as refl_r.
  pose proof (cylinder_move_congruence_typed Sigma Gamma side W X A B C D L R L R from w _ _ h
    W_type X_type A_type B_type C_type D_type L_type R_type L_type R_type from_type w_type refl_l refl_r h_type) as eq1.
  pose proof (directed_arrow_equality_chain_typed Sigma Gamma Cocart side W X C D step0 step1 finish _ _
    registry W_type X_type C_type D_type step0_type step1_type finish_type eq0 eq1) as eq01.
  exact (directed_arrow_equality_chain_typed Sigma Gamma Cocart side W X C D step0 finish u _ _
    registry W_type X_type C_type D_type step0_type finish_type u_type eq01 k_type).
Qed.
End Evaluation.
