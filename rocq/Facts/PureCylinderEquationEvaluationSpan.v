(* Directed interval evaluation of an operation-free binary equality span. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import BinaryEqualitySpanNormalization CoherenceSound ContractionReflexivityTyping
  CylinderEndpointProjection CylinderEquationEvaluation CylinderEvaluationSpan CylinderMoveLaws
  CylinderPostcomposition DirectedArrowEquality DirectedPullbackCylinder Presupposition RunSound
  SubstitutionJudgment TermFormation.
Import ListNotations.
Local Abbreviation v := var.
Local Definition T s W J X := maps (CylinderEndpointProjection.shape s W J) X.

Section Span.
Context (s : side) (W J X m n k e f : tm).
Local Definition span_pair := pure_binary_span s W J X m n k e f.
Local Definition span_at_point x t := CylinderEndpointProjection.evaluate s W J X x t.
Local Definition path x y e0 t := CylinderEndpointProjection.evaluated_equation s W J X x y e0 t.
Local Definition span_first_at t := path m n e t.
Local Definition span_second_at t := path m k f t.
Local Definition span_combined_at t := path n k span_pair t.
Local Definition span_difference t :=
  cylinder_endpoint_difference W X (span_at_point m t) (span_at_point n t) (span_at_point k t) (span_first_at t) (span_second_at t).
Definition pure_binary_span_endpoint_type i :=
  eqq W X (span_at_point n i) (span_at_point k i) (span_combined_at i) (span_difference i).
End Span.

Local Definition params s :=
  let B := T s (v 0) (v 1) (v 2) in
  [star;star;star;B;B;B;eqT B (v 3) (v 4);eqT B (v 3) (v 5);maps [] (v 1)].
Definition pure_binary_span_endpoint s W J X m n k e f i :=
  gencoh (params s)
    (pure_binary_span_endpoint_type s (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8))
    [W;J;X;m;n;k;e;f;i].

Section Evaluation.
Context (s : side) (W J X m n k e f i j arrow : tm).
Local Definition pair := span_pair s W J X m n k e f.
Local Definition at_point := span_at_point s W J X.
Local Definition at_interval x :=
  term (at_arrow (Slot J i j arrow (gap_at s)) (CylinderPostcomposition.cyl s W J X x)).
Local Definition evaluate x y e0 := cylinder_equation_evaluation s W J X x y e0 i j arrow.
Local Definition first_at := span_first_at s W J X m n e.
Local Definition second_at := span_second_at s W J X m k f.
Local Definition combined_at := span_combined_at s W J X m n k e f.
Local Definition difference := span_difference s W J X m n k e f.
Local Definition move := mv (gap_at s) (cylinder_hom s W X) (at_point n i) (at_point n j) (at_point k i) (at_point k j).
Local Definition start := move (at_interval n) (combined_at i) (combined_at j).
Local Definition middle := move (at_interval n) (difference i) (difference j).
Local Definition finish := at_interval k.
Definition pure_cylinder_equation_evaluation_span_pasted :=
  directed_arrow_equality_chain Cocart s W X (at_point k i) (at_point k j) start middle finish
    (cylinder_move_congruence s W X (at_point n i) (at_point n j) (at_point k i) (at_point k j)
      (combined_at i) (combined_at j) (difference i) (difference j) (at_interval n) (at_interval n)
      (pure_binary_span_endpoint s W J X m n k e f i) (pure_binary_span_endpoint s W J X m n k e f j)
      (reflT (cellT s W X (at_point n i) (at_point n j)) (at_interval n)))
    (cylinder_evaluation_span s W X (at_point m i) (at_point m j) (at_point n i) (at_point n j)
      (at_point k i) (at_point k j) (at_interval m) (at_interval n) (at_interval k)
      (first_at i) (first_at j) (second_at i) (second_at j) (evaluate m n e) (evaluate m k f)).
Definition pure_cylinder_equation_evaluation_span_type :=
  eqT (eqT (cellT s W X (at_point k i) (at_point k j)) start finish)
    (evaluate n k pair) pure_cylinder_equation_evaluation_span_pasted.
End Evaluation.

Local Definition parameters s :=
  params s ++ [maps [] (v 1);cell To 0 (maps [] (v 1)) (v 8) (v 9)].
Local Definition template s :=
  pure_cylinder_equation_evaluation_span_type s (v 10) (v 9) (v 8) (v 7) (v 6) (v 5) (v 4) (v 3)
    (v 2) (v 1) (v 0).
Definition pure_cylinder_equation_evaluation_span s W J X m n k e f i j arrow :=
  coh (tel_ctx (parameters s)) (template s) [arrow;j;i;f;e;k;n;m;X;J;W].
Local Lemma empty_context : derivable [] (j_ctx []).
Proof. eapply derive; [apply r_empty|constructor]. Qed.
Local Lemma template_formed s : derivable [] (j_ty (tel_ctx (parameters s)) (template s)).
Proof.
  apply (run_sound [] 65 [] _ empty_context).
  destruct s.
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
Qed.

Theorem pure_cylinder_equation_evaluation_span_typed Σ Γ s W J X m n k e f i j arrow :
  let B := T s W J X in
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ J star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ m B) -> derivable Σ (j_tm Γ n B) -> derivable Σ (j_tm Γ k B) ->
  derivable Σ (j_tm Γ e (eqT B m n)) -> derivable Σ (j_tm Γ f (eqT B m k)) ->
  derivable Σ (j_tm Γ i (maps [] J)) -> derivable Σ (j_tm Γ j (maps [] J)) ->
  derivable Σ (j_tm Γ arrow (cell To 0 (maps [] J) i j)) ->
  derivable Σ (j_tm Γ (pure_cylinder_equation_evaluation_span s W J X m n k e f i j arrow)
    (pure_cylinder_equation_evaluation_span_type s W J X m n k e f i j arrow)).
Proof.
  intros B Wt Jt Xt mt nt kt et ft it jt arrow_t.
  pose proof (derivable_registry_extension [] Σ _ (template_formed s)) as formed.
  replace (pure_cylinder_equation_evaluation_span_type s W J X m n k e f i j arrow)
    with ((template s)[^ [arrow;j;i;f;e;k;n;m;X;J;W]]) by (destruct s; vm_compute; reflexivity).
  apply reflexivity_apply_coherence; [exact formed| |].
  - apply (coherent_b_sound 55). destruct s; vm_compute; reflexivity.
  - apply substitution_iff. split; [exact (type_context _ _ _ formed)|].
    destruct s; repeat (apply arguments_ext_iff; split; [|assumption]);
      apply arguments_empty_iff; exact (term_context _ _ _ _ Wt).
Qed.
