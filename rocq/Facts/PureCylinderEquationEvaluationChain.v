(* Directed interval evaluation respects operation-free binary path composition. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CoherenceSound ContractionReflexivityTyping CylinderEndpointProjection CylinderEquationEvaluation CylinderEvaluationComparison CylinderEvaluationPostcomposition
  CylinderMoveLaws CylinderPostcomposition DirectedArrowEquality DirectedPullbackCylinder
  Presupposition RunSound SubstitutionJudgment TermFormation.
Import ListNotations.
Local Abbreviation v := var.

Local Definition span_parameters s :=
  let T := maps (CylinderEndpointProjection.shape s (v 0) (v 1)) (v 2) in
  [star;star;star;T;T;T;eqT T (v 3) (v 4);eqT T (v 4) (v 5)].
Definition pure_binary_chain s W J X m n k e f :=
  gencoh (span_parameters s)
    (eqT (maps (CylinderEndpointProjection.shape s (v 0) (v 1)) (v 2)) (v 3) (v 5))
    [W;J;X;m;n;k;e;f].

Local Definition endpoint_parameters s := span_parameters s ++ [maps [] (v 1)].
Definition pure_binary_endpoint_chain_type s W J X m n k e f i :=
  let ev x := CylinderEndpointProjection.evaluate s W J X x i in
  let ap x y p := CylinderEndpointProjection.evaluated_equation s W J X x y p i in
  eqq W X (ev m) (ev k) (ap m k (pure_binary_chain s W J X m n k e f))
    (cylinder_endpoint_chain W X (ev m) (ev n) (ev k) (ap m n e) (ap n k f)).
Definition pure_binary_endpoint_chain s W J X m n k e f i :=
  gencoh (endpoint_parameters s)
    (pure_binary_endpoint_chain_type s (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8))
    [W;J;X;m;n;k;e;f;i].

Section Chain.
Context (s : side) (W J X m n k e f i j arrow : tm).
Local Definition pair := pure_binary_chain s W J X m n k e f.
Local Definition at_point x t := CylinderEndpointProjection.evaluate s W J X x t.
Local Definition path x y e0 t := CylinderEndpointProjection.evaluated_equation s W J X x y e0 t.
Local Definition at_interval x :=
  term (at_arrow (Slot J i j arrow (gap_at s)) (CylinderPostcomposition.cyl s W J X x)).
Local Definition evaluate x y e0 := cylinder_equation_evaluation s W J X x y e0 i j arrow.
Local Definition first_at t := path m n e t.
Local Definition second_at t := path n k f t.
Local Definition combined_at t := path m k pair t.
Local Definition pasted_at t :=
  cylinder_endpoint_chain W X (at_point m t) (at_point n t) (at_point k t) (first_at t) (second_at t).
Local Definition move := mv (gap_at s) (cylinder_hom s W X) (at_point m i) (at_point m j) (at_point k i) (at_point k j).
Local Definition start := move (at_interval m) (combined_at i) (combined_at j).
Local Definition middle := move (at_interval m) (pasted_at i) (pasted_at j).
Local Definition finish := at_interval k.
Definition pure_cylinder_equation_evaluation_chain_pasted :=
  directed_arrow_equality_chain Cocart s W X (at_point k i) (at_point k j) start middle finish
    (cylinder_move_congruence s W X (at_point m i) (at_point m j) (at_point k i) (at_point k j)
      (combined_at i) (combined_at j) (pasted_at i) (pasted_at j) (at_interval m) (at_interval m)
      (pure_binary_endpoint_chain s W J X m n k e f i)
      (pure_binary_endpoint_chain s W J X m n k e f j)
      (reflT (cellT s W X (at_point m i) (at_point m j)) (at_interval m)))
    (cylinder_evaluation_comparison s W X (at_point m i) (at_point m j) (at_point n i) (at_point n j)
      (at_point k i) (at_point k j) (at_interval m) (at_interval n) (at_interval k)
      (first_at i) (first_at j) (second_at i) (second_at j) (evaluate m n e) (evaluate n k f)).
Definition pure_cylinder_equation_evaluation_chain_type :=
  eqT (eqT (cellT s W X (at_point k i) (at_point k j)) start finish)
    (evaluate m k pair) pure_cylinder_equation_evaluation_chain_pasted.
End Chain.

Local Definition parameters s :=
  let T := maps (CylinderEndpointProjection.shape s (v 0) (v 1)) (v 2) in
  [star;star;star;T;T;T;eqT T (v 3) (v 4);eqT T (v 4) (v 5);maps [] (v 1);maps [] (v 1);
    cell To 0 (maps [] (v 1)) (v 8) (v 9)].
Definition pure_cylinder_equation_evaluation_chain s W J X m n k e f i j arrow :=
  gencoh (parameters s) (pure_cylinder_equation_evaluation_chain_type s (v 0) (v 1) (v 2) (v 3) (v 4) (v 5)
    (v 6) (v 7) (v 8) (v 9) (v 10)) [W;J;X;m;n;k;e;f;i;j;arrow].

Theorem pure_cylinder_equation_evaluation_chain_typed Σ Γ s W J X m n k e f i j arrow :
  let src := CylinderEndpointProjection.shape s W J in
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ J star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ m (maps src X)) -> derivable Σ (j_tm Γ n (maps src X)) -> derivable Σ (j_tm Γ k (maps src X)) ->
  derivable Σ (j_tm Γ e (eqT (maps src X) m n)) -> derivable Σ (j_tm Γ f (eqT (maps src X) n k)) ->
  derivable Σ (j_tm Γ i (maps [] J)) -> derivable Σ (j_tm Γ j (maps [] J)) ->
  derivable Σ (j_tm Γ arrow (cell To 0 (maps [] J) i j)) ->
  derivable Σ (j_tm Γ (pure_cylinder_equation_evaluation_chain s W J X m n k e f i j arrow)
    (pure_cylinder_equation_evaluation_chain_type s W J X m n k e f i j arrow)).
Proof.
  intros src Wt Jt Xt mt nt kt et ft it jt arrow_t.
  set (D := tel_ctx (parameters s)).
  set (C := pure_cylinder_equation_evaluation_chain_type s (v 10) (v 9) (v 8) (v 7) (v 6) (v 5) (v 4)
    (v 3) (v 2) (v 1) (v 0)).
  set (args := [arrow;j;i;f;e;k;n;m;X;J;W]).
  assert (formed : derivable Σ (j_ty D C)).
  { change Σ with ([] ++ Σ). apply derivable_registry_extension.
    apply (run_sound [] 65 []); [eapply derive; [apply r_empty|constructor]|].
    destruct s.
    - vm_compute. reflexivity.
    - vm_compute. reflexivity. }
  replace (pure_cylinder_equation_evaluation_chain_type s W J X m n k e f i j arrow) with (C[^ args])
    by (destruct s; vm_compute; reflexivity).
  replace (pure_cylinder_equation_evaluation_chain s W J X m n k e f i j arrow)
    with (coh D C args) by (destruct s; vm_compute; reflexivity).
  apply reflexivity_apply_coherence; [exact formed| |].
  - apply (coherent_b_sound 54). destruct s; vm_compute; reflexivity.
  - apply substitution_iff. split; [exact (type_context _ _ _ formed)|].
    destruct s; repeat (apply arguments_ext_iff; split; [|assumption]);
      apply arguments_empty_iff; exact (term_context _ _ _ _ Wt).
Qed.
