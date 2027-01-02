(* Compute the directed evaluation of a native binary path composite. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import BinaryEqualityChainNormalization CylinderEndpointBinaryChain CylinderEndpointProjection
  CylinderEquationNormalizedReadout Presupposition PureCylinderEquationEvaluationChain ResultTypeFormation.

Section Readout.
Context (s : side) (W J X m n k e f i j arrow : tm).
Local Definition T := maps (CylinderEndpointProjection.shape s W J) X.
Local Definition raw := CylinderEndpointBinaryChain.binary_chain s W J X m n k e f.
Local Definition pure := pure_binary_chain s W J X m n k e f.
Local Definition normalize := binary_equality_chain_normalization s W J X m n k e f.
Local Definition transported := pure_cylinder_equation_evaluation_chain_pasted s W J X m n k e f i j arrow.
Local Definition later := pure_cylinder_equation_evaluation_chain s W J X m n k e f i j arrow.
Definition cylinder_equation_evaluation_chain_readout :=
  cylinder_equation_normalized_readout s W J X m k raw pure normalize i j arrow transported.
Definition cylinder_equation_evaluation_chain_readout_type :=
  cylinder_equation_normalized_readout_type s W J X m k raw pure normalize i j arrow transported.
Definition cylinder_equation_evaluation_chain_comparison :=
  cylinder_equation_normalized_comparison s W J X m k raw pure normalize i j arrow transported later.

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
  pose proof (pure_cylinder_equation_evaluation_chain_typed Σ Γ s W J X m n k e f i j arrow
    Wt Jt Xt mt nt kt et ft it jt arrow_t) as later_t.
  exact (cylinder_equation_normalized_comparison_typed s W J X m k raw pure normalize i j arrow transported later
    Σ Γ registry Wt Jt Xt mt kt raw_t pure_t norm_t it jt arrow_t later_t).
Qed.
End Readout.
