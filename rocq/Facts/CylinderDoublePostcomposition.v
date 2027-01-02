(* Evaluate a twice-posted cylinder in the nested unary posting frame. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ArrowIntervalFormation CanonicalCylinderPostcomposition
  CylinderEndpointProjection CylinderEvaluationPostcomposition CylinderPostcomposition
  DirectedPullbackCylinder FibrationUnaryWhiskering ProductProjectionTyping Presupposition SphereBridgeTyping TermFormation UnaryCanonicalCylinder.

Module Post := CanonicalCylinderPostcomposition.
Section DoublePost.
Context (s : side) (W U E X start p q : tm).
Local Definition at_end Y f which := pullback_cylinder_end s W Y f which.
Local Definition a := at_end U start false.
Local Definition b := at_end U start true.
Local Definition z := unary_cylinder_eval s W U start.
Local Definition m := CylinderEndpointProjection.binary_post s W U E start p.
Local Definition A := thenm W U E a p.
Local Definition B := thenm W U E b p.
Local Definition w := post_lift_cell Cocart s W U E a b z p.
Local Definition l := cylinder_post_endpoint s W I_ U E start p (Iend false).
Local Definition r := cylinder_post_endpoint s W I_ U E start p (Iend true).
Local Definition h := cylinder_post_arrow s W I_ U E start p (Iend false) (Iend true) Iarr.
Local Definition n := CylinderEndpointProjection.binary_post s W E X m q.
Local Definition a0 := at_end E m false.
Local Definition b0 := at_end E m true.
Local Definition a1 := at_end X n false.
Local Definition b1 := at_end X n true.
Local Definition L := cylinder_post_endpoint s W I_ E X m q (Iend false).
Local Definition R := cylinder_post_endpoint s W I_ E X m q (Iend true).
Local Definition H := cylinder_post_arrow s W I_ E X m q (Iend false) (Iend true) Iarr.
Local Definition a_q := thenm W E X A q.
Local Definition b_q := thenm W E X B q.
Local Definition w_q := post_lift_cell Cocart s W E X A B w q.
Definition cylinder_double_post_boundary (which : bool) :=
  let x := if which then b0 else a0 in
  let y := if which then B else A in
  let x' := if which then b1 else a1 in
  let b0' := if which then R else L in
  let b1' := if which then r else l in
  cylinder_endpoint_chain W X x' (thenm W E X x q) (thenm W E X y q) b0'
    (term (postc (Cel (Hm W E x y) b1') X q)).
Definition cylinder_double_post_witness :=
  cylinder_evaluation_postcomposition s W E X q a0 b0 A B (unary_cylinder_eval s W E m) w l r h
    a1 b1 (unary_cylinder_eval s W X n) L R H.
Definition cylinder_double_post_witness_type :=
  eqT (cellT s W X a_q b_q)
    (unary_cylinder_move s W X n a_q b_q (cylinder_double_post_boundary false) (cylinder_double_post_boundary true))
    w_q.
Theorem cylinder_double_post_witness_typed Σ Γ :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ U star) ->
  derivable Σ (j_tm Γ E star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ start (maps (cylinder_inputs s W) U)) ->
  derivable Σ (j_tm Γ p (mapT U E)) -> derivable Σ (j_tm Γ q (mapT E X)) ->
  derivable Σ (j_tm Γ (cylinder_double_post_boundary false) (eqm W X a1 a_q)) /\
  derivable Σ (j_tm Γ (cylinder_double_post_boundary true) (eqm W X b1 b_q)) /\
  derivable Σ (j_tm Γ cylinder_double_post_witness cylinder_double_post_witness_type).
Proof.
  intros registry Wt Ut Et Xt start_t pt qt.
  destruct (free_arrow_typed Σ Γ (term_context _ _ _ _ Wt)) as (It & ends & Iarr_t).
  pose proof (Post.interval_post_typed Σ Γ s W U E start p registry Wt It Ut Et start_t pt) as mt.
  pose proof (CylinderEndpointProjection.endpoint_typed Σ Γ s W U start false registry start_t) as atype.
  pose proof (CylinderEndpointProjection.endpoint_typed Σ Γ s W U start true registry start_t) as btype.
  pose proof (unary_cylinder_eval_typed Σ Γ s W U start registry start_t) as zt.
  pose proof (post_lift_cell_typed Σ Γ Cocart s W U E a b z p registry Wt Ut Et atype btype zt pt) as wt.
  rewrite Post.cylinder_input_shape in start_t.
  pose proof (cylinder_post_endpoint_typed Σ Γ s W I_ U E start p (Iend false) Wt It Ut Et start_t pt (ends false)) as lt.
  pose proof (cylinder_post_endpoint_typed Σ Γ s W I_ U E start p (Iend true) Wt It Ut Et start_t pt (ends true)) as rt.
  rewrite Post.post_endpoint_type_shape in lt, rt.
  pose proof (cylinder_post_arrow_typed Σ Γ s W I_ U E start p _ _ _ Wt It Ut Et start_t pt (ends false) (ends true) Iarr_t) as ht.
  rewrite Post.post_arrow_type_shape in ht.
  change (derivable Σ (j_tm Γ m (maps (cylinder_inputs s W) E))) in mt.
  pose proof (Post.interval_post_typed Σ Γ s W E X m q registry Wt It Et Xt mt qt) as nt.
  pose proof (CylinderEndpointProjection.endpoint_typed Σ Γ s W E m false registry mt) as a0t.
  pose proof (CylinderEndpointProjection.endpoint_typed Σ Γ s W E m true registry mt) as b0t.
  pose proof (CylinderEndpointProjection.endpoint_typed Σ Γ s W X n false registry nt) as a1t.
  pose proof (CylinderEndpointProjection.endpoint_typed Σ Γ s W X n true registry nt) as b1t.
  pose proof (thenm_typed Σ Γ W U E a p Wt Ut Et atype pt) as At.
  pose proof (thenm_typed Σ Γ W U E b p Wt Ut Et btype pt) as Bt.
  pose proof (thenm_typed Σ Γ W E X A q Wt Et Xt At qt) as Aqt.
  pose proof (thenm_typed Σ Γ W E X B q Wt Et Xt Bt qt) as Bqt.
  pose proof (thenm_typed Σ Γ W E X a0 q Wt Et Xt a0t qt) as a0qt.
  pose proof (thenm_typed Σ Γ W E X b0 q Wt Et Xt b0t qt) as b0qt.
  pose proof (sphere_post_equation_typed Σ Γ W E X a0 A l q registry Wt Et Xt a0t At lt qt) as lqt.
  pose proof (sphere_post_equation_typed Σ Γ W E X b0 B r q registry Wt Et Xt b0t Bt rt qt) as rqt.
  rewrite Post.cylinder_input_shape in mt.
  pose proof (cylinder_post_endpoint_typed Σ Γ s W I_ E X m q (Iend false) Wt It Et Xt mt qt (ends false)) as Lt.
  pose proof (cylinder_post_endpoint_typed Σ Γ s W I_ E X m q (Iend true) Wt It Et Xt mt qt (ends true)) as Rt.
  rewrite Post.post_endpoint_type_shape in Lt, Rt.
  split; [exact (cylinder_endpoint_chain_typed Σ Γ W X a1 (thenm W E X a0 q) a_q L _ Wt Xt a1t a0qt Aqt Lt lqt)|].
  split; [exact (cylinder_endpoint_chain_typed Σ Γ W X b1 (thenm W E X b0 q) b_q R _ Wt Xt b1t b0qt Bqt Rt rqt)|].
  pose proof (unary_cylinder_eval_typed Σ Γ s W E m registry ltac:(now rewrite Post.cylinder_input_shape)) as em.
  pose proof (unary_cylinder_eval_typed Σ Γ s W X n registry nt) as en.
  pose proof (cylinder_post_arrow_typed Σ Γ s W I_ E X m q _ _ _ Wt It Et Xt mt qt (ends false) (ends true) Iarr_t) as Ht.
  rewrite Post.post_arrow_type_shape in Ht.
  unfold cylinder_double_post_witness_type. rewrite unary_cylinder_to_move.
  exact (cylinder_evaluation_postcomposition_typed s W E X q a0 b0 A B (unary_cylinder_eval s W E m) w l r h
    a1 b1 (unary_cylinder_eval s W X n) L R H Σ Γ registry Wt Et Xt qt a0t b0t At Bt
    em wt lt rt ht a1t b1t en Lt Rt Ht).
Qed.
End DoublePost.
