(* Compute the directed evaluation of the native binary equality span. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import BinaryEqualitySpanNormalization CylinderEndpointProjection CylinderEquationNormalizedReadout
  OrderedTensorDirectBeta Presupposition PureCylinderEquationEvaluationSpan ResultTypeFormation.

Section Readout.
Context (s : side) (W J X m n k e f i j arrow : tm).
Local Definition inputs := CylinderEndpointProjection.shape s W J.
Local Definition B := maps inputs X.
Local Definition raw := equality_span_map inputs X m n k e f.
Local Definition pure := pure_binary_span s W J X m n k e f.
Local Definition normalize := binary_equality_span_normalization s W J X m n k e f.
Local Definition transported := pure_cylinder_equation_evaluation_span_pasted s W J X m n k e f i j arrow.
Local Definition later := pure_cylinder_equation_evaluation_span s W J X m n k e f i j arrow.
Definition cylinder_equation_evaluation_span_readout :=
  cylinder_equation_normalized_readout s W J X n k raw pure normalize i j arrow transported.
Definition cylinder_equation_evaluation_span_readout_type :=
  cylinder_equation_normalized_readout_type s W J X n k raw pure normalize i j arrow transported.
Definition cylinder_equation_evaluation_span_comparison :=
  cylinder_equation_normalized_comparison s W J X n k raw pure normalize i j arrow transported later.

Theorem cylinder_equation_evaluation_span_comparison_typed Σ Γ :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ J star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ m B) -> derivable Σ (j_tm Γ n B) -> derivable Σ (j_tm Γ k B) ->
  derivable Σ (j_tm Γ e (eqT B m n)) -> derivable Σ (j_tm Γ f (eqT B m k)) ->
  derivable Σ (j_tm Γ i (maps [] J)) -> derivable Σ (j_tm Γ j (maps [] J)) ->
  derivable Σ (j_tm Γ arrow (cell To 0 (maps [] J) i j)) ->
  derivable Σ (j_tm Γ cylinder_equation_evaluation_span_comparison cylinder_equation_evaluation_span_readout_type).
Proof.
  intros registry Wt Jt Xt mt nt kt et ft it jt arrow_t.
  pose proof (binary_equality_span_normalization_typed Σ Γ s W J X m n k e f registry
    Wt Jt Xt mt nt kt et ft) as norm_t.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry norm_t)) as norms.
  assert (legs : derivable Σ (j_tm Γ raw (eqT B n k)) /\
    derivable Σ (j_tm Γ pure (eqT B n k))).
  { unfold raw, pure, B, inputs. destruct s; now apply typed_cell_endpoints in norms. }
  destruct legs as [raw_t pure_t].
  pose proof (pure_cylinder_equation_evaluation_span_typed Σ Γ s W J X m n k e f i j arrow
    Wt Jt Xt mt nt kt et ft it jt arrow_t) as later_t.
  exact (cylinder_equation_normalized_comparison_typed s W J X n k raw pure normalize i j arrow transported later
    Σ Γ registry Wt Jt Xt nt kt raw_t pure_t norm_t it jt arrow_t later_t).
Qed.
End Readout.
