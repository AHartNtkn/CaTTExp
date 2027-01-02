(* Compute the directed evaluation of a native binary path composite. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ArrowFuel ArrowTensorMapTyping CylinderMoveLaws BinaryEqualityChainNormalization ContractionReflexivityTyping
  CylinderEndpointBinaryChain CylinderEndpointProjection CylinderEquationEvaluation
  CylinderEquationEvaluationCongruence DirectedArrowEquality DirectedEquationTailCongruence
  EqualityPathTransport Presupposition PureCylinderEquationEvaluationChain ResultTypeFormation.
Import ListNotations.
Module C := CylinderEquationEvaluationCongruence.
Module P := PureCylinderEquationEvaluationChain.
Local Lemma arrow_endpoints Σ Γ s W X a b x y :
  derivable Σ (j_ty Γ (eqT (cellT s W X a b) x y)) ->
  derivable Σ (j_tm Γ x (cellT s W X a b)) /\ derivable Σ (j_tm Γ y (cellT s W X a b)).
Proof. destruct s; now apply typed_cell_endpoints. Qed.

Local Lemma witness_endpoints Σ Γ s W X a b x y p q :
  let T := eqT (cellT s W X a b) x y in
  derivable Σ (j_ty Γ (eqT T p q)) ->
  derivable Σ (j_tm Γ p T) /\ derivable Σ (j_tm Γ q T).
Proof. intros T. unfold T. destruct s; now apply typed_cell_endpoints. Qed.

Local Lemma directed_ends Σ Γ s W X a b :
  derivable Σ (j_ty Γ (cellT s W X a b)) ->
  derivable Σ (j_tm Γ a (mapT W X)) /\ derivable Σ (j_tm Γ b (mapT W X)).
Proof. destruct s; now apply typed_cell_endpoints. Qed.

Local Lemma view_witness s W X a b x y h k :
  let T := eqT (cellT s W X a b) x y in eqT T h k = cell Eq (gap_at s) T h k.
Proof. now destruct s. Qed.

Local Lemma witness_gap Sigma s W X a b x y :
  derivable Sigma (j_side (s_gap Eq (gap_at s) (eqT (cellT s W X a b) x y))).
Proof. eapply derive; [apply r_side|constructor]. destruct s; split; solve [discriminate|reflexivity]. Qed.

Section Readout.
Context (s : side) (W J X m n k e f i j arrow : tm).
Local Definition T := maps (CylinderEndpointProjection.shape s W J) X.
Local Definition raw := CylinderEndpointBinaryChain.binary_chain s W J X m n k e f.
Local Definition pure := pure_binary_chain s W J X m n k e f.
Local Definition normalize := binary_equality_chain_normalization s W J X m n k e f.
Local Definition a := C.A s W J X k i.
Local Definition b := C.B s W J X k j.
Local Definition A := cellT s W X a b.
Local Definition lhs := C.moved s W J X m k i j arrow raw.
Local Definition rhs := C.moved s W J X m k i j arrow pure.
Local Definition finish := C.w s W J X k i j arrow.
Local Definition actual := cylinder_equation_evaluation s W J X m k raw i j arrow.
Local Definition normalized := cylinder_equation_evaluation s W J X m k pure i j arrow.
Local Definition transported := pure_cylinder_equation_evaluation_chain_pasted s W J X m n k e f i j arrow.
Local Definition adjustment := C.changed s W J X m k raw pure normalize i j arrow.
Local Definition type_of_readout := eqT A lhs finish.
Local Definition first := cylinder_equation_evaluation_congruence s W J X m k raw pure normalize i j arrow.
Local Definition later := pure_cylinder_equation_evaluation_chain s W J X m n k e f i j arrow.
Local Definition chain := directed_arrow_equality_chain Cocart s W X a b lhs rhs finish adjustment.
Local Definition second :=
  directed_equation_tail_congruence s W X a b lhs rhs finish adjustment normalized transported later.

Definition cylinder_equation_evaluation_chain_readout := chain transported.
Definition cylinder_equation_evaluation_chain_readout_type :=
  eqT type_of_readout actual cylinder_equation_evaluation_chain_readout.
Definition cylinder_equation_evaluation_chain_comparison :=
  equality_path_rebase true (gap_at s) type_of_readout actual (chain normalized)
    cylinder_equation_evaluation_chain_readout first second.

Local Ltac endpoints registry proof lhs rhs :=
  let formed := fresh in
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry proof)) as formed;
  apply typed_cell_endpoints in formed as [lhs rhs].
Theorem cylinder_equation_evaluation_chain_comparison_typed Σ Γ :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ J star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ m T) -> derivable Σ (j_tm Γ n T) -> derivable Σ (j_tm Γ k T) ->
  derivable Σ (j_tm Γ e (eqT T m n)) -> derivable Σ (j_tm Γ f (eqT T n k)) ->
  derivable Σ (j_tm Γ i (maps [] J)) -> derivable Σ (j_tm Γ j (maps [] J)) ->
  derivable Σ (j_tm Γ arrow (cell To 0 (maps [] J) i j)) ->
  derivable Σ (j_tm Γ cylinder_equation_evaluation_chain_comparison cylinder_equation_evaluation_chain_readout_type).
Proof.
  intros registry Wt Jt Xt mt nt kt et ft it jt arrow_t.
  pose proof (binary_equality_chain_normalization_typed Σ Γ s W J X m n k e f registry
    Wt Jt Xt mt nt kt et ft) as norm_t.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry norm_t)) as norms.
  assert (legs : derivable Σ (j_tm Γ raw (eqT T m k)) /\
    derivable Σ (j_tm Γ pure (eqT T m k))).
  { unfold raw, pure, T. destruct s; now apply typed_cell_endpoints in norms. }
  destruct legs as [raw_t pure_t].
  pose proof (cylinder_equation_evaluation_congruence_typed Σ Γ s W J X m k raw pure normalize i j arrow
    Wt Jt Xt mt kt raw_t pure_t norm_t it jt arrow_t) as first_t.
  pose proof (pure_cylinder_equation_evaluation_chain_typed Σ Γ s W J X m n k e f i j arrow
    Wt Jt Xt mt nt kt et ft it jt arrow_t) as later_t.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry first_t)) as first_type.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry later_t)) as later_type.
  destruct (witness_endpoints Σ Γ s W X a b lhs finish actual (chain normalized) first_type) as [actual_t combined_t].
  destruct (witness_endpoints Σ Γ s W X a b rhs finish normalized transported later_type) as [normalized_t transported_t].
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry normalized_t)) as evaluated_type.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry actual_t)) as actual_type.
  destruct (arrow_endpoints Σ Γ s W X a b lhs finish actual_type) as [lhs_t finish_t].
  destruct (arrow_endpoints Σ Γ s W X a b rhs finish evaluated_type) as [rhs_t _].
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry finish_t)) as finish_type.
  destruct (directed_ends Σ Γ s W X a b finish_type) as [atype btype].
  assert (adjustment_t : derivable Σ (j_tm Γ adjustment (eqT A lhs rhs))).
  { unfold adjustment, C.changed.
    pose proof (CylinderEndpointProjection.evaluated_equation_typed Σ Γ s W J X m k raw i Wt Jt Xt mt kt raw_t it) as li.
    pose proof (CylinderEndpointProjection.evaluated_equation_typed Σ Γ s W J X m k raw j Wt Jt Xt mt kt raw_t jt) as rj.
    pose proof (CylinderEndpointProjection.evaluated_equation_typed Σ Γ s W J X m k pure i Wt Jt Xt mt kt pure_t it) as lp.
    pose proof (CylinderEndpointProjection.evaluated_equation_typed Σ Γ s W J X m k pure j Wt Jt Xt mt kt pure_t jt) as rp.
    endpoints registry li origin_a stop_a.
    endpoints registry rj origin_b stop_b.
    pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry mt)) as carrier_formed.
    unfold T in carrier_formed, mt.
    assert (zt : derivable Σ (j_tm Γ (C.z s W J X m i j arrow)
      (cellT s W X (C.a s W J X m i) (C.b s W J X m j)))).
    { destruct s.
      - pose proof (arrow_map_at_arrow_slot_typed Σ Γ [W] [] X m (Slot J i j arrow 1)
          eq_refl carrier_formed mt it jt arrow_t) as read.
        now rewrite at_arrow_hom in read.
      - pose proof (arrow_map_at_arrow_slot_typed Σ Γ [] [W] X m (Slot J i j arrow 0)
          eq_refl carrier_formed mt it jt arrow_t) as read.
        now rewrite at_arrow_hom in read. }
    refine (CylinderMoveLaws.cylinder_move_congruence_typed _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      Wt Xt origin_a origin_b stop_a stop_b li rj lp rp zt zt _ _ _).
    - exact (C.cylinder_equation_endpoint_action_typed Σ Γ s W J X m k raw pure normalize i
        Wt Jt Xt mt kt raw_t pure_t norm_t it).
    - exact (C.cylinder_equation_endpoint_action_typed Σ Γ s W J X m k raw pure normalize j
        Wt Jt Xt mt kt raw_t pure_t norm_t jt).
    - exact (directed_arrow_refl_typed _ _ Cocart _ _ _ _ _ _ registry zt). }
  pose proof (directed_equation_tail_congruence_typed Σ Γ s W X a b lhs rhs finish adjustment normalized transported later
    Wt Xt atype btype lhs_t rhs_t finish_t adjustment_t normalized_t transported_t later_t) as second_t.
  pose proof (directed_arrow_equality_chain_typed Σ Γ Cocart s W X a b lhs rhs finish adjustment transported
    registry Wt Xt atype btype lhs_t rhs_t finish_t adjustment_t transported_t) as result_t.
  pose proof (witness_gap Σ s W X a b lhs finish) as gap.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry actual_t)) as readout_t.
  unfold cylinder_equation_evaluation_chain_comparison, cylinder_equation_evaluation_chain_readout_type.
  assert (shape : forall x y, eqT type_of_readout x y = cell Eq (gap_at s) type_of_readout x y)
    by (intros; exact (view_witness s W X a b lhs finish _ _)).
  change (derivable Σ (j_tm Γ first (eqT type_of_readout actual (chain normalized)))) in first_t.
  change (derivable Σ (j_tm Γ second (eqT type_of_readout (chain normalized) cylinder_equation_evaluation_chain_readout))) in second_t.
  rewrite shape in first_t, second_t |- *.
  exact (equality_path_rebase_typed Σ Γ true (gap_at s) type_of_readout actual (chain normalized)
    cylinder_equation_evaluation_chain_readout first second registry readout_t gap actual_t combined_t result_t first_t second_t).
Qed.
End Readout.
