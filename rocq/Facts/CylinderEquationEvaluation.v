(* Evaluating a binary map equation as a comparison of directed arrows. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CoherenceSound ContractionReflexivityTyping CylinderEndpointProjection CylinderPostcomposition
  Presupposition RunSound SubstitutionJudgment TermFormation.
Import ListNotations.
Local Abbreviation v := var.

Local Definition parameters side :=
  CylinderEndpointProjection.parameters side ++
  [maps [] (v 1); cell To 0 (maps [] (v 1)) (v 6) (v 7)].

Definition cylinder_equation_evaluation_type side W J X m n eq i j arrow :=
  let slot := Slot J i j arrow (gap_at side) in
  let cyl := CylinderPostcomposition.cyl side W J X in
  let evaluate := CylinderEndpointProjection.evaluate side W J X in
  let a := evaluate m i in let b := evaluate m j in
  let A := evaluate n i in let B := evaluate n j in
  let l := CylinderEndpointProjection.evaluated_equation side W J X m n eq i in
  let r := CylinderEndpointProjection.evaluated_equation side W J X m n eq j in
  eqT (cellT side W X A B)
    (mv (gap_at side) (hom_of (cyl m)) a b A B (term (at_arrow slot (cyl m))) l r)
    (term (at_arrow slot (cyl n))).

Definition cylinder_equation_evaluation side W J X m n eq i j arrow :=
  gencoh (parameters side)
    (cylinder_equation_evaluation_type side (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8))
    [W; J; X; m; n; eq; i; j; arrow].

Local Lemma empty_context : derivable [] (j_ctx []).
Proof. eapply derive; [apply r_empty|constructor]. Qed.

Theorem cylinder_equation_evaluation_typed Σ Γ side W J X m n eq i j arrow :
  let src := CylinderEndpointProjection.shape side W J in
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ J star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ m (maps src X)) -> derivable Σ (j_tm Γ n (maps src X)) ->
  derivable Σ (j_tm Γ eq (eqT (maps src X) m n)) ->
  derivable Σ (j_tm Γ i (maps [] J)) -> derivable Σ (j_tm Γ j (maps [] J)) ->
  derivable Σ (j_tm Γ arrow (cell To 0 (maps [] J) i j)) ->
  derivable Σ (j_tm Γ (cylinder_equation_evaluation side W J X m n eq i j arrow)
    (cylinder_equation_evaluation_type side W J X m n eq i j arrow)).
Proof.
  intros src W_type J_type X_type m_type n_type eq_type i_type j_type arrow_type.
  set (D := tel_ctx (parameters side)).
  set (C := cylinder_equation_evaluation_type side (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0)).
  set (args := [arrow; j; i; eq; n; m; X; J; W]).
  assert (formed : derivable Σ (j_ty D C)).
  { change Σ with ([] ++ Σ). apply derivable_registry_extension.
    apply (run_sound [] 36 [] _ empty_context). destruct side; vm_compute; reflexivity. }
  replace (cylinder_equation_evaluation_type side W J X m n eq i j arrow) with (C[^ args])
    by (now destruct side).
  replace (cylinder_equation_evaluation side W J X m n eq i j arrow) with (coh D C args)
    by (now destruct side).
  apply reflexivity_apply_coherence; [exact formed| |].
  - apply (coherent_b_sound 24). destruct side; vm_compute; reflexivity.
  - apply substitution_iff. split; [exact (type_context _ _ _ formed)|].
    destruct side; repeat (apply arguments_ext_iff; split; [|assumption]);
      apply arguments_empty_iff; exact (term_context _ _ _ _ W_type).
Qed.
