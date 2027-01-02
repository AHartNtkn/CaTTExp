(* Higher comparisons of binary equations act on their directed evaluations. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CoherenceSound ContractionReflexivityTyping CylinderEndpointProjection
  CylinderEquationEvaluation CylinderMoveLaws CylinderPostcomposition DirectedArrowEquality DirectedPullbackCylinder
  Presupposition RunSound SubstitutionJudgment TermFormation.
Import ListNotations.
Local Abbreviation v := var.

Local Definition base s W J X := maps (CylinderEndpointProjection.shape s W J) X.
Local Definition ev := CylinderEndpointProjection.evaluate.
Local Definition ap := CylinderEndpointProjection.evaluated_equation.
Local Definition endpoint_parameters s :=
  let T := base s (v 0) (v 1) (v 2) in
  [star;star;star;T;T;eqT T (v 3) (v 4);eqT T (v 3) (v 4);
    eqT (eqT T (v 3) (v 4)) (v 5) (v 6);maps [] (v 1)].
Local Definition endpoint_action_type s W J X m n p q i :=
  eqq W X (ev s W J X m i) (ev s W J X n i) (ap s W J X m n p i) (ap s W J X m n q i).
Definition cylinder_equation_endpoint_action s W J X m n p q h i :=
  gencoh (endpoint_parameters s) (endpoint_action_type s (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 8))
    [W;J;X;m;n;p;q;h;i].
Local Definition parameters s := endpoint_parameters s ++
  [maps [] (v 1);cell To 0 (maps [] (v 1)) (v 8) (v 9)].

Section Path.
Context (s : side) (W J X m n p q h i j arrow : tm).
Local Definition a := ev s W J X m i.
Local Definition b := ev s W J X m j.
Local Definition A := ev s W J X n i.
Local Definition B := ev s W J X n j.
Local Definition z := term (at_arrow (Slot J i j arrow (gap_at s)) (CylinderPostcomposition.cyl s W J X m)).
Local Definition w := term (at_arrow (Slot J i j arrow (gap_at s)) (CylinderPostcomposition.cyl s W J X n)).
Local Definition l x := ap s W J X m n x i.
Local Definition r x := ap s W J X m n x j.
Local Definition moved x := mv (gap_at s) (cylinder_hom s W X) a b A B z (l x) (r x).
Local Definition compare x := cylinder_equation_evaluation s W J X m n x i j arrow.
Local Definition changed := cylinder_move_congruence s W X a b A B (l p) (r p) (l q) (r q) z z
  (cylinder_equation_endpoint_action s W J X m n p q h i)
  (cylinder_equation_endpoint_action s W J X m n p q h j)
  (reflT (cellT s W X a b) z).
Definition cylinder_equation_evaluation_congruence_type :=
  eqT (eqT (cellT s W X A B) (moved p) w) (compare p)
    (directed_arrow_equality_chain Cocart s W X A B (moved p) (moved q) w changed (compare q)).
End Path.

Definition cylinder_equation_evaluation_congruence s W J X m n p q h i j arrow :=
  gencoh (parameters s) (cylinder_equation_evaluation_congruence_type s (v 0) (v 1) (v 2) (v 3)
    (v 4) (v 5) (v 6) (v 7) (v 8) (v 9) (v 10)) [W;J;X;m;n;p;q;h;i;j;arrow].

Theorem cylinder_equation_evaluation_congruence_typed Σ Γ s W J X m n p q h i j arrow :
  let T := base s W J X in
  let P := eqT T m n in
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ J star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ m T) -> derivable Σ (j_tm Γ n T) ->
  derivable Σ (j_tm Γ p P) -> derivable Σ (j_tm Γ q P) -> derivable Σ (j_tm Γ h (eqT P p q)) ->
  derivable Σ (j_tm Γ i (maps [] J)) -> derivable Σ (j_tm Γ j (maps [] J)) ->
  derivable Σ (j_tm Γ arrow (cell To 0 (maps [] J) i j)) ->
  derivable Σ (j_tm Γ (cylinder_equation_evaluation_congruence s W J X m n p q h i j arrow)
    (cylinder_equation_evaluation_congruence_type s W J X m n p q h i j arrow)).
Proof.
  intros T P Wt Jt Xt mt nt pt qt ht it jt arrow_t.
  set (D := tel_ctx (parameters s)).
  set (C := cylinder_equation_evaluation_congruence_type s (v 10) (v 9) (v 8) (v 7) (v 6) (v 5) (v 4)
    (v 3) (v 2) (v 1) (v 0)).
  set (args := [arrow;j;i;h;q;p;n;m;X;J;W]).
  assert (formed : derivable Σ (j_ty D C)).
  { change Σ with ([] ++ Σ). apply derivable_registry_extension.
    apply (run_sound [] 60 []); [eapply derive; [apply r_empty|constructor]|].
    destruct s.
    - vm_compute. reflexivity.
    - vm_compute. reflexivity. }
  replace (cylinder_equation_evaluation_congruence_type s W J X m n p q h i j arrow) with (C[^ args])
    by (destruct s; vm_compute; reflexivity).
  replace (cylinder_equation_evaluation_congruence s W J X m n p q h i j arrow)
    with (coh D C args) by (destruct s; vm_compute; reflexivity).
  apply reflexivity_apply_coherence; [exact formed| |].
  - apply (coherent_b_sound 45). destruct s; vm_compute; reflexivity.
  - apply substitution_iff. split; [exact (type_context _ _ _ formed)|].
    destruct s; repeat (apply arguments_ext_iff; split; [|assumption]);
      apply arguments_empty_iff; exact (term_context _ _ _ _ Wt).
Qed.

Theorem cylinder_equation_endpoint_action_typed Σ Γ s W J X m n p q h i :
  let T := base s W J X in let P := eqT T m n in
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ J star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ m T) -> derivable Σ (j_tm Γ n T) ->
  derivable Σ (j_tm Γ p P) -> derivable Σ (j_tm Γ q P) -> derivable Σ (j_tm Γ h (eqT P p q)) ->
  derivable Σ (j_tm Γ i (maps [] J)) ->
  derivable Σ (j_tm Γ (cylinder_equation_endpoint_action s W J X m n p q h i)
    (endpoint_action_type s W J X m n p q i)).
Proof.
  intros T P Wt Jt Xt mt nt pt qt ht it.
  set (D := tel_ctx (endpoint_parameters s)).
  set (C := endpoint_action_type s (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 2) (v 0)).
  set (args := [i;h;q;p;n;m;X;J;W]).
  assert (formed : derivable Σ (j_ty D C)).
  { change Σ with ([] ++ Σ). apply derivable_registry_extension.
    apply (run_sound [] 35 []); [eapply derive; [apply r_empty|constructor]|].
    destruct s; vm_compute; reflexivity. }
  replace (endpoint_action_type s W J X m n p q i) with (C[^ args])
    by (destruct s; vm_compute; reflexivity).
  replace (cylinder_equation_endpoint_action s W J X m n p q h i)
    with (coh D C args) by (destruct s; vm_compute; reflexivity).
  apply reflexivity_apply_coherence; [exact formed| |].
  - apply (coherent_b_sound 26). destruct s; vm_compute; reflexivity.
  - apply substitution_iff. split; [exact (type_context _ _ _ formed)|].
    destruct s; repeat (apply arguments_ext_iff; split; [|assumption]);
      apply arguments_empty_iff; exact (term_context _ _ _ _ Wt).
Qed.
