(* The directed observation of the binary postcomposition associator. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CoherenceSound DirectedPostcompositionEquality FibrationUnaryWhiskering
  CylinderMoveForwardConverse CylinderEndpointPostcompositionCoherences CylinderEndpointProjection CylinderEquationEvaluation CylinderEvaluationComparison
  CylinderEvaluationPostcomposition CylinderPostcomposition CylinderMoveLaws CylinderAssocEndpointCancellation DirectedArrowEquality
  DirectedPullbackCylinder ContractionReflexivityTyping Presupposition RunSound SubstitutionJudgment TermFormation.
Import ListNotations.
Local Abbreviation v := var.

Section Assoc.
Context (s : side) (W J U E X m p q i j arrow : tm).
Local Definition post := CylinderPostcomposition.post s W J.
Local Definition middle := post U E m p.
Local Definition left := post E X middle q.
Local Definition own_comp := thenm U E X p q.
Local Definition right := post U X m own_comp.
Local Definition end_ := CylinderEndpointProjection.evaluate s W J.
Local Definition a := end_ U m i.
Local Definition b := end_ U m j.
Local Definition slot := Slot J i j arrow (gap_at s).
Local Definition value Y f := term (at_arrow slot (CylinderPostcomposition.cyl s W J Y f)).
Local Definition z := value U m.
Local Definition to_E k := thenm W U E (end_ U m k) p.
Local Definition left_at k := thenm W E X (to_E k) q.
Local Definition right_at k := thenm W U X (end_ U m k) own_comp.
Local Definition left_a := left_at i.
Local Definition left_b := left_at j.
Local Definition right_a := right_at i.
Local Definition right_b := right_at j.
Local Definition raw_E := value X left.
Local Definition raw_S := value X right.
Local Definition mid_arrow := post_lift_cell Cocart s W U E a b z p.
Local Definition arrow_E := post_lift_cell Cocart s W E X (to_E i) (to_E j) mid_arrow q.
Local Definition arrow_S := post_lift_cell Cocart s W U X a b z own_comp.
Local Definition square := CylinderEndpointPostcompositionCoherences.binary_assoc_at s W J U E X m p q.
Local Definition at_square k := CylinderEndpointProjection.evaluated_equation s W J X left right square k.
Local Definition read_square := cylinder_equation_evaluation s W J X left right square i j arrow.
Local Definition mid_beta := cylinder_post_endpoint s W J U E m p.
Local Definition outer_beta := cylinder_post_endpoint s W J E X middle q.
Local Definition posted_beta k := term (postc (Cel (Hm W E (end_ E middle k) (to_E k)) (mid_beta k)) X q).
Local Definition l k := cylinder_endpoint_chain W X (end_ X left k) (thenm W E X (end_ E middle k) q)
  (left_at k) (outer_beta k) (posted_beta k).
Local Definition r := cylinder_post_endpoint s W J U X m own_comp.
Local Definition l_arrow :=
  cylinder_evaluation_postcomposition s W E X q (end_ E middle i) (end_ E middle j) (to_E i) (to_E j)
    (value E middle) mid_arrow (mid_beta i) (mid_beta j) (cylinder_post_arrow s W J U E m p i j arrow)
    (end_ X left i) (end_ X left j) raw_E (outer_beta i) (outer_beta j) (cylinder_post_arrow s W J E X middle q i j arrow).
Local Definition r_arrow := cylinder_post_arrow s W J U X m own_comp i j arrow.
Local Definition unary_square x := assoc3 W U E X x p q.
Local Definition norm_square k := cylinder_endpoint_assoc s W J U E X m p q k.
Local Definition correction k :=
  cylinder_assoc_endpoint_cancellation W X (end_ X left k) (thenm W E X (end_ E middle k) q) (left_at k)
    (right_at k) (end_ X right k) (outer_beta k) (posted_beta k) (unary_square (end_ U m k))
    (r k) (at_square k) (norm_square k).
Local Definition pure_square :=
  directed_postcomposition_associativity false Cocart s W U E X a b z p q.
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
End Assoc.

Local Definition parameters s :=
  [star; star; star; star; star; maps (CylinderEndpointProjection.shape s (v 0) (v 1)) (v 2);
   mapT (v 2) (v 3); mapT (v 3) (v 4);
   maps [] (v 1); maps [] (v 1); cell To 0 (maps [] (v 1)) (v 8) (v 9)].
Local Definition template s :=
  visible_type s (v 10) (v 9) (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0).
Local Lemma model_coherence s : side_holds (s_coherent (tel_ctx (parameters s)) (template s)).
Proof. apply (coherent_b_sound 96); destruct s; vm_compute; reflexivity. Qed.
Definition cylinder_equation_assoc_readout s W J U E X m p q i j arrow :=
  coh (tel_ctx (parameters s)) (template s) [arrow; j; i; q; p; m; X; E; U; J; W].
Local Lemma empty_context : derivable [] (j_ctx []).
Proof. eapply derive; [apply r_empty|constructor]. Qed.
Lemma model_native s :
  derivable [] (j_tm (tel_ctx (parameters s)) (native s (v 10) (v 9) (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0)) (witness_type s (v 10) (v 9) (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0))).
Proof. destruct s; apply (run_sound [] 45 [] _ empty_context); vm_compute; reflexivity. Qed.
