(* The directed observation of the specified binary square, in the posted S frame. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CoherenceSound DirectedPostcompositionEquality FibrationUnaryWhiskering
  CylinderMoveForwardConverse CylinderEndpointPostcompositionCoherences CylinderEndpointProjection CylinderEquationEvaluation CylinderEvaluationComparison
  CylinderEvaluationPostcomposition CylinderPostcomposition CylinderMoveLaws CylinderEndpointConjugationCancellation DirectedArrowEquality
  DirectedPullbackCylinder EqualityTelescopeFormation ProductProjectionTyping ContractionReflexivityTyping Presupposition RunSound SubstitutionJudgment TermFormation.
Import ListNotations.
Local Abbreviation v := var.

Section Whisk.
Context (s : side) (W J U X m p q h i j arrow : tm).
Local Definition left := CylinderPostcomposition.post s W J U X m p.
Local Definition right := CylinderPostcomposition.post s W J U X m q.
Local Definition end_ := CylinderEndpointProjection.evaluate s W J.
Local Definition a := end_ U m i.
Local Definition b := end_ U m j.
Local Definition slot := Slot J i j arrow (gap_at s).
Local Definition value Y f := term (at_arrow slot (CylinderPostcomposition.cyl s W J Y f)).
Local Definition z := value U m.
Local Definition left_a := thenm W U X a p.
Local Definition left_b := thenm W U X b p.
Local Definition right_a := thenm W U X a q.
Local Definition right_b := thenm W U X b q.
Local Definition raw_E := value X left.
Local Definition raw_S := value X right.
Local Definition arrow_E := post_lift_cell Cocart s W U X a b z p.
Local Definition arrow_S := post_lift_cell Cocart s W U X a b z q.
Local Definition square := CylinderEndpointPostcompositionCoherences.binary_whisk_eq_at s W J U X m p q h.
Local Definition at_square k := CylinderEndpointProjection.evaluated_equation s W J X left right square k.
Local Definition read_square := cylinder_equation_evaluation s W J X left right square i j arrow.
Local Definition l := cylinder_post_endpoint s W J U X m p.
Local Definition r := cylinder_post_endpoint s W J U X m q.
Local Definition l_arrow := cylinder_post_arrow s W J U X m p i j arrow.
Local Definition r_arrow := cylinder_post_arrow s W J U X m q i j arrow.
Local Definition unary_square x := wh W U X x p q h.
Local Definition norm_square k := cylinder_endpoint_whisk_eq s W J U X m p q h k.
Local Definition correction k :=
  let a := end_ X left k in
  let b := thenm W U X (end_ U m k) p in
  let c := thenm W U X (end_ U m k) q in
  cylinder_endpoint_conjugation_cancellation W X a (end_ X right k) c (at_square k)
    (cylinder_endpoint_chain W X a b c (l k) (unary_square (end_ U m k))) (r k) (norm_square k).
Local Definition pure_square :=
  directed_postcomposition_equality Cocart s W U X a b z p q h.
Local Definition forward_square :=
  cylinder_move_forward_converse s W X left_a left_b right_a right_b (unary_square a) (unary_square b)
    arrow_E arrow_S pure_square.
Local Definition native :=
  cylinder_evaluation_comparison s W X (end_ X left i) (end_ X left j)
    (end_ X right i) (end_ X right j) right_a right_b raw_E raw_S arrow_S
    (at_square i) (at_square j) (r i) (r j) read_square r_arrow.
Local Definition normalized :=
  cylinder_evaluation_comparison s W X (end_ X left i) (end_ X left j)
    left_a left_b right_a right_b raw_E arrow_E arrow_S
    (l i) (l j) (unary_square a) (unary_square b) l_arrow
    forward_square.
Local Definition chain := cylinder_endpoint_chain W X.
Local Definition native_left := chain (end_ X left i) (end_ X right i) right_a (at_square i) (r i).
Local Definition native_right := chain (end_ X left j) (end_ X right j) right_b (at_square j) (r j).
Local Definition normalized_left := chain (end_ X left i) left_a right_a (l i) (unary_square a).
Local Definition normalized_right := chain (end_ X left j) left_b right_b (l j) (unary_square b).
Local Definition move := mv (gap_at s) (cylinder_hom s W X) (end_ X left i) (end_ X left j) right_a right_b raw_E.
Local Definition native_start := move native_left native_right.
Local Definition normalized_start := move normalized_left normalized_right.
Local Definition adjust :=
  cylinder_move_congruence s W X (end_ X left i) (end_ X left j) right_a right_b
    native_left native_right normalized_left normalized_right raw_E raw_E (correction i) (correction j)
    (reflT (cellT s W X (end_ X left i) (end_ X left j)) raw_E).
Local Definition witness_type := eqT (cellT s W X right_a right_b) native_start arrow_S.
Local Definition comparison := directed_arrow_equality_chain Cocart s W X right_a right_b
  native_start normalized_start arrow_S adjust normalized.
Local Definition visible_type := eqT witness_type native comparison.
End Whisk.

Local Definition parameters s :=
  [star; star; star; star; maps (CylinderEndpointProjection.shape s (v 0) (v 1)) (v 2);
   mapT (v 2) (v 3); mapT (v 2) (v 3); eqm (v 2) (v 3) (v 5) (v 6);
   maps [] (v 1); maps [] (v 1); cell To 0 (maps [] (v 1)) (v 8) (v 9)].
Local Definition template s :=
  visible_type s (v 10) (v 9) (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0).
Local Lemma model_coherence s : side_holds (s_coherent (tel_ctx (parameters s)) (template s)).
Proof. apply (coherent_b_sound 90); destruct s; vm_compute; reflexivity. Qed.
Definition cylinder_equation_whisk_readout s W J U X m p q h i j arrow :=
  coh (tel_ctx (parameters s)) (template s) [arrow; j; i; h; q; p; m; X; U; J; W].
Local Lemma empty_context : derivable [] (j_ctx []).
Proof. eapply derive; [apply r_empty|constructor]. Qed.
Lemma model_native s :
  derivable [] (j_tm (tel_ctx (parameters s)) (native s (v 10) (v 9) (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0)) (witness_type s (v 10) (v 9) (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0))).
Proof. destruct s; apply (run_sound [] 45 [] _ empty_context); vm_compute; reflexivity. Qed.
