(* Compute the directed evaluation of a native binary path reversal. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import BinaryEqualitySpanNormalization ContractionReflexivity OrderedTensorDirectBeta DirectedArrowEquality CylinderEndpointProjection EqualityTelescopeFormation
  CylinderEquationNormalizedReadout Presupposition PureCylinderEquationReverse ResultTypeFormation.

Module P := PureCylinderEquationReverse.
Section Readout.
Context (s : side) (W J X m k e i j arrow : tm).
Local Definition T := maps (CylinderEndpointProjection.shape s W J) X.
Local Definition raw := equality_span_map (CylinderEndpointProjection.shape s W J) X k m k e (reflT T k).
Local Definition pure := P.reverse s W J X k m e.
Local Definition normalize := binary_equality_span_normalization s W J X k m k e (reflT T k).
Local Definition transported :=
  directed_arrow_equality_chain Cocart s W X (P.e s W J X k i) (P.e s W J X k j)
    (P.original s W J X k m e i j arrow) (P.corrected s W J X k m e i j arrow) (P.z s W J X i j arrow k)
    (P.adjustment s W J X k m e i j arrow) (P.inverse_comparison s W J X k m e i j arrow).
Local Definition later := pure_cylinder_equation_reverse s W J X k m e i j arrow.
Definition cylinder_equation_evaluation_reverse_readout :=
  cylinder_equation_normalized_readout s W J X m k raw pure normalize i j arrow transported.
Definition cylinder_equation_evaluation_reverse_readout_type :=
  cylinder_equation_normalized_readout_type s W J X m k raw pure normalize i j arrow transported.
Definition cylinder_equation_evaluation_reverse_comparison :=
  cylinder_equation_normalized_comparison s W J X m k raw pure normalize i j arrow transported later.

Theorem cylinder_equation_evaluation_reverse_comparison_typed Σ Γ :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ J star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ m T) -> derivable Σ (j_tm Γ k T) ->
  derivable Σ (j_tm Γ e (eqT T k m)) ->
  derivable Σ (j_tm Γ i (maps [] J)) -> derivable Σ (j_tm Γ j (maps [] J)) ->
  derivable Σ (j_tm Γ arrow (cell To 0 (maps [] J) i j)) ->
  derivable Σ (j_tm Γ cylinder_equation_evaluation_reverse_comparison cylinder_equation_evaluation_reverse_readout_type).
Proof.
  intros registry Wt Jt Xt mt kt et it jt arrow_t.
  assert (idt : derivable Σ (j_tm Γ (reflT T k) (eqT T k k))).
  { pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry kt)) as Tt.
    pose proof (equality_type_formation_at_last_gap _ _ _ _ _ Tt kt kt) as formed.
    unfold T in *. destruct s; exact (refl_at_typed Σ Γ 2 _ _ _ formed). }
  pose proof (binary_equality_span_normalization_typed Σ Γ s W J X k m k e (reflT T k)
    registry Wt Jt Xt kt mt kt et idt) as norm_t.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry norm_t)) as norms.
  assert (legs : derivable Σ (j_tm Γ raw (eqT T m k)) /\
    derivable Σ (j_tm Γ pure (eqT T m k))).
  { unfold binary_equality_span_normalization_type in norms.
    unfold raw, pure, T, P.reverse, P.A in *. destruct s; apply typed_cell_endpoints in norms; exact norms. }
  destruct legs as [raw_t pure_t].
  pose proof (pure_cylinder_equation_reverse_typed Σ Γ s W J X k m e i j arrow
    Wt Jt Xt kt mt et it jt arrow_t) as later_t.
  rewrite pure_cylinder_equation_reverse_instance_shape in later_t.
  exact (cylinder_equation_normalized_comparison_typed s W J X m k raw pure normalize i j arrow transported later
    Σ Γ registry Wt Jt Xt mt kt raw_t pure_t norm_t it jt arrow_t later_t).
Qed.
End Readout.
