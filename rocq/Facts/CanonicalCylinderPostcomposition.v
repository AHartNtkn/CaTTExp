(* Compare a postcomposed cylinder with the cylinder of the postcomposed arrow. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ArrowFormation ArrowFuel ArrowIntervalFormation ArrowMapCylinder ArrowMapShape
  CanonicalCylinderEvaluation CoherenceSound ContractionReflexivityTyping CylinderEndpointProjection
  CylinderEvaluationPostcomposition CylinderMoveComposition CylinderPostcomposition CylinderUniqueness DirectedPullbackCylinder
  FibrationUnaryWhiskering PlanarPostcompositionTyping Presupposition ProductProjectionTyping
  ResultTypeFormation RunSound SphereBridgeTyping SubstitutionJudgment TermFormation TensorUnit UnaryCanonicalCylinder.
Import ListNotations.
Local Abbreviation v := var.

Local Definition chain_parameters :=
  [star; star; mapT (v 0) (v 1); mapT (v 0) (v 1); mapT (v 0) (v 1);
   eqm (v 0) (v 1) (v 2) (v 3); eqm (v 0) (v 1) (v 3) (v 4)].
Local Lemma empty_context : derivable [] (j_ctx []).
Proof. eapply derive; [apply r_empty|constructor]. Qed.

Lemma cylinder_endpoint_chain_typed Σ Γ W X a b c h k :
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ a (mapT W X)) -> derivable Σ (j_tm Γ b (mapT W X)) ->
  derivable Σ (j_tm Γ c (mapT W X)) ->
  derivable Σ (j_tm Γ h (eqm W X a b)) -> derivable Σ (j_tm Γ k (eqm W X b c)) ->
  derivable Σ (j_tm Γ (cylinder_endpoint_chain W X a b c h k) (eqm W X a c)).
Proof.
  intros W_type X_type a_type b_type c_type h_type k_type.
  set (D := tel_ctx chain_parameters).
  set (C := eqm (v 6) (v 5) (v 4) (v 2)).
  set (args := [k; h; c; b; a; X; W]).
  assert (formed : derivable Σ (j_ty D C)).
  { change Σ with ([] ++ Σ). apply derivable_registry_extension.
    apply (run_sound [] 28 [] _ empty_context). vm_compute. reflexivity. }
  change (derivable Σ (j_tm Γ (coh D C args) (C[^ args]))).
  apply reflexivity_apply_coherence; [exact formed| |].
  - apply (coherent_b_sound 20). vm_compute. reflexivity.
  - apply substitution_iff. split; [exact (type_context _ _ _ formed)|].
    repeat (apply arguments_ext_iff; split; [|assumption]).
    apply arguments_empty_iff. exact (term_context _ _ _ _ W_type).
Qed.

Local Lemma interval_cel_shape side W X m :
  CylinderPostcomposition.cyl side W I_ X m = Cel (cylinder_hom side W X) m.
Proof. now destruct side. Qed.

Local Lemma interval_eval_shape side W X m b :
  CylinderPostcomposition.eval side W I_ X m (Iend b) =
    pullback_cylinder_end side W X m b.
Proof. now destruct side, b. Qed.

Local Lemma interval_post_shape side W E X m p :
  CylinderPostcomposition.post side W I_ E X m p =
  CylinderEndpointProjection.binary_post side W E X m p.
Proof. now destruct side. Qed.

Local Lemma interval_arrow_cell_shape side W E m :
  at_arrow (the_I (gap_at side)) (Cel (cylinder_hom side W E) m) =
  Cel (view (cellT side W E (pullback_cylinder_end side W E m false) (pullback_cylinder_end side W E m true)))
    (unary_cylinder_eval side W E m).
Proof.
  assert (shape : hom_of (at_arrow (the_I (gap_at side)) (Cel (cylinder_hom side W E) m)) =
    view (cellT side W E (pullback_cylinder_end side W E m false) (pullback_cylinder_end side W E m true))).
  { rewrite at_arrow_hom. cbn [hom_of]. now destruct side. }
  unfold unary_cylinder_eval.
  destruct (at_arrow (the_I (gap_at side)) (Cel (cylinder_hom side W E) m)) as [H z].
  cbn [hom_of term] in *. now rewrite shape.
Qed.

Local Lemma post_endpoint_type_shape side W E X m p b :
  cylinder_post_endpoint_type side W I_ E X m p (Iend b) =
  eqm W X (pullback_cylinder_end side W X (CylinderEndpointProjection.binary_post side W E X m p) b)
    (thenm W E X (pullback_cylinder_end side W E m b) p).
Proof. unfold cylinder_post_endpoint_type. now rewrite !interval_eval_shape, interval_post_shape. Qed.

Local Lemma post_arrow_type_shape side W E X m p :
  let post := CylinderEndpointProjection.binary_post side W E X m p in
  cylinder_post_arrow_type side W I_ E X m p (Iend false) (Iend true) Iarr =
  CylinderEvaluationPostcomposition.evaluated_agreement_type side W E X p
    (pullback_cylinder_end side W E m false) (pullback_cylinder_end side W E m true) (unary_cylinder_eval side W E m)
    (pullback_cylinder_end side W X post false) (pullback_cylinder_end side W X post true) (unary_cylinder_eval side W X post)
    (cylinder_post_endpoint side W I_ E X m p (Iend false)) (cylinder_post_endpoint side W I_ E X m p (Iend true)).
Proof.
  unfold cylinder_post_arrow_type, CylinderEvaluationPostcomposition.evaluated_agreement_type.
  cbv zeta. rewrite !interval_eval_shape, !interval_cel_shape, !interval_post_shape.
  change (Slot I_ (Iend false) (Iend true) Iarr (gap_at side)) with (the_I (gap_at side)).
  rewrite (interval_arrow_cell_shape side W E m).
  reflexivity.
Qed.

Local Lemma interval_post_typed Σ Γ side W E X m p :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ I_ star) ->
  derivable Σ (j_tm Γ E star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ m (maps (cylinder_inputs side W) E)) ->
  derivable Σ (j_tm Γ p (mapT E X)) ->
  derivable Σ (j_tm Γ (CylinderEndpointProjection.binary_post side W E X m p)
    (maps (cylinder_inputs side W) X)).
Proof.
  intros registry W_type I_type E_type X_type m_type p_type.
  destruct side.
  all: apply planar_postcomposition_typed; try assumption; now repeat constructor.
Qed.

Local Lemma cylinder_input_shape side W : cylinder_inputs side W = CylinderPostcomposition.shape side W I_.
Proof. now destruct side. Qed.

Section Postcompose.
Context (side : side) (W E X a b z p : tm).
Local Definition m := unary_cylinder_part side W E a b z 0.
Local Definition l := unary_cylinder_part side W E a b z 1.
Local Definition r := unary_cylinder_part side W E a b z 2.
Local Definition post := CylinderEndpointProjection.binary_post side W E X m p.
Local Definition A := thenm W E X a p.
Local Definition B := thenm W E X b p.
Local Definition new := post_lift_cell Cocart side W E X a b z p.
Local Definition a0 := pullback_cylinder_end side W E m false.
Local Definition b0 := pullback_cylinder_end side W E m true.
Local Definition a1 := pullback_cylinder_end side W X post false.
Local Definition b1 := pullback_cylinder_end side W X post true.
Local Definition pa0 := thenm W E X a0 p.
Local Definition pb0 := thenm W E X b0 p.
Local Definition L := cylinder_post_endpoint side W I_ E X m p (Iend false).
Local Definition R := cylinder_post_endpoint side W I_ E X m p (Iend true).
Local Definition lp := term (postc (Cel (Hm W E a0 a) l) X p).
Local Definition rp := term (postc (Cel (Hm W E b0 b) r) X p).
Local Definition first := cylinder_endpoint_chain W X a1 pa0 A L lp.
Local Definition second := cylinder_endpoint_chain W X b1 pb0 B R rp.
Local Definition same := unary_cylinder_part side W E a b z 3.
Local Definition post_same := cylinder_post_arrow side W I_ E X m p (Iend false) (Iend true) Iarr.

Definition canonical_postcomposed_cylinder :=
  unary_cylinder_to_center side W X A B new post first second
    (cylinder_evaluation_postcomposition side W E X p a0 b0 a b (unary_cylinder_eval side W E m) z l r same
      a1 b1 (unary_cylinder_eval side W X post) L R post_same).

Definition canonical_postcomposed_cylinder_type :=
  eqT (maps (cylinder_inputs side W) X) (unary_cylinder_part side W X A B new 0) post.

Theorem canonical_postcomposed_cylinder_typed Σ Γ :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ E star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ a (mapT W E)) -> derivable Σ (j_tm Γ b (mapT W E)) ->
  derivable Σ (j_tm Γ z (cellT side W E a b)) -> derivable Σ (j_tm Γ p (mapT E X)) ->
  derivable Σ (j_tm Γ canonical_postcomposed_cylinder canonical_postcomposed_cylinder_type).
Proof.
  intros registry W_type E_type X_type a_type b_type z_type p_type.
  destruct (unary_canonical_cylinder_typed Σ Γ side W E a b z registry W_type E_type a_type b_type z_type)
    as (m_type & l_type & r_type & evaluation).
  rewrite unary_cylinder_to_move in evaluation.
  destruct (free_arrow_typed Σ Γ (term_context _ _ _ _ W_type)) as (I_type & end_type & Iarr_type).
  pose proof (interval_post_typed Σ Γ side W E X m p registry W_type I_type E_type X_type m_type p_type) as post_type.
  pose proof (CylinderEndpointProjection.endpoint_typed Σ Γ side W E m false registry m_type) as a0_type.
  pose proof (CylinderEndpointProjection.endpoint_typed Σ Γ side W E m true registry m_type) as b0_type.
  pose proof (CylinderEndpointProjection.endpoint_typed Σ Γ side W X post false registry post_type) as a1_type.
  pose proof (CylinderEndpointProjection.endpoint_typed Σ Γ side W X post true registry post_type) as b1_type.
  pose proof (thenm_typed Σ Γ W E X a p W_type E_type X_type a_type p_type) as A_type.
  pose proof (thenm_typed Σ Γ W E X b p W_type E_type X_type b_type p_type) as B_type.
  pose proof (thenm_typed Σ Γ W E X a0 p W_type E_type X_type a0_type p_type) as pa0_type.
  pose proof (thenm_typed Σ Γ W E X b0 p W_type E_type X_type b0_type p_type) as pb0_type.
  pose proof (post_lift_cell_typed Σ Γ Cocart side W E X a b z p registry
    W_type E_type X_type a_type b_type z_type p_type) as new_type.
  pose proof (sphere_post_equation_typed Σ Γ W E X a0 a l p registry W_type E_type X_type a0_type a_type l_type p_type) as lp_type.
  pose proof (sphere_post_equation_typed Σ Γ W E X b0 b r p registry W_type E_type X_type b0_type b_type r_type p_type) as rp_type.
  assert (m_shape : derivable Σ (j_tm Γ m (maps (CylinderPostcomposition.shape side W I_) E))).
  { rewrite <- cylinder_input_shape. exact m_type. }
  pose proof (cylinder_post_endpoint_typed Σ Γ side W I_ E X m p (Iend false) W_type I_type E_type X_type
    m_shape p_type (end_type false)) as left_post.
  pose proof (cylinder_post_endpoint_typed Σ Γ side W I_ E X m p (Iend true) W_type I_type E_type X_type
    m_shape p_type (end_type true)) as right_post.
  rewrite post_endpoint_type_shape in left_post, right_post.
  pose proof (cylinder_endpoint_chain_typed Σ Γ W X a1 pa0 A L lp W_type X_type a1_type pa0_type A_type left_post lp_type) as first_type.
  pose proof (cylinder_endpoint_chain_typed Σ Γ W X b1 pb0 B R rp W_type X_type b1_type pb0_type B_type right_post rp_type) as second_type.
  pose proof (unary_cylinder_eval_typed Σ Γ side W E m registry m_type) as eval_m.
  pose proof (unary_cylinder_eval_typed Σ Γ side W X post registry post_type) as eval_post.
  pose proof (cylinder_post_arrow_typed Σ Γ side W I_ E X m p (Iend false) (Iend true) Iarr
    W_type I_type E_type X_type m_shape p_type (end_type false) (end_type true) Iarr_type) as equation.
  rewrite post_arrow_type_shape in equation.
  pose proof (cylinder_evaluation_postcomposition_typed side W E X p a0 b0 a b (unary_cylinder_eval side W E m) z l r same
    a1 b1 (unary_cylinder_eval side W X post) L R post_same Σ Γ registry W_type E_type X_type p_type a0_type b0_type a_type b_type
    eval_m z_type l_type r_type evaluation a1_type b1_type eval_post left_post right_post equation) as final_eq.
  unfold canonical_postcomposed_cylinder, canonical_postcomposed_cylinder_type.
  apply unary_cylinder_to_center_typed; try assumption.
Qed.
End Postcompose.
