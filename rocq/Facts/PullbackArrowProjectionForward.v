(* The pullback square on directed arrows in its forward endpoint frame. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CylinderMoveForwardConverse DirectedPullbackCylinder FibrationUnaryWhiskering
  ProductProjectionTyping PullbackArrowProjectionAgreement PullbackSquareAt.
Module Arc := PullbackArrowProjectionAgreement.

Definition square_arrow_projection_forward_type s W U E S X e q p t sq a b z :=
  let left x := Arc.endE W U E X e p x in
  let right x := Arc.endS W U S X q t x in
  let side_path x := Arc.sq_at W U E S X e q p t sq x in
  let left_arrow := Arc.E_arrow Cocart s W U E X e p a b z in
  let right_arrow := Arc.S_arrow Cocart s W U S X q t a b z in
  eqT (cellT s W X (right a) (right b))
    (mv (gap_at s) (cylinder_hom s W X) (left a) (left b) (right a) (right b)
      left_arrow (side_path a) (side_path b)) right_arrow.
Definition square_arrow_projection_forward s W U E S X e q p t sq a b z :=
  let left x := Arc.endE W U E X e p x in
  let right x := Arc.endS W U S X q t x in
  let side_path x := Arc.sq_at W U E S X e q p t sq x in
  let left_arrow := Arc.E_arrow Cocart s W U E X e p a b z in
  let right_arrow := Arc.S_arrow Cocart s W U S X q t a b z in
  cylinder_move_forward_converse s W X (left a) (left b) (right a) (right b) (side_path a) (side_path b)
    left_arrow right_arrow (square_arrow_projection_agreement Cocart s W U E S X e q p t sq a b z).

Theorem square_arrow_projection_forward_typed Σ Γ s W U E S X e q p t sq a b z :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ U star) -> derivable Σ (j_tm Γ E star) ->
  derivable Σ (j_tm Γ S star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ e (mapT U E)) -> derivable Σ (j_tm Γ q (mapT U S)) ->
  derivable Σ (j_tm Γ p (mapT E X)) -> derivable Σ (j_tm Γ t (mapT S X)) ->
  derivable Σ (j_tm Γ sq (eqm U X (thenm U E X e p) (thenm U S X q t))) ->
  derivable Σ (j_tm Γ a (mapT W U)) -> derivable Σ (j_tm Γ b (mapT W U)) ->
  derivable Σ (j_tm Γ z (cellT s W U a b)) ->
  derivable Σ (j_tm Γ (square_arrow_projection_forward s W U E S X e q p t sq a b z)
    (square_arrow_projection_forward_type s W U E S X e q p t sq a b z)).
Proof.
  intros registry Wt Ut Et St Xt et qt pt tt sqt atype btype zt.
  pose proof (fun x typed => thenm_typed Σ Γ W U E x e Wt Ut Et typed et) as onE.
  pose proof (fun x typed => thenm_typed Σ Γ W U S x q Wt Ut St typed qt) as onS.
  pose proof (fun x typed => thenm_typed Σ Γ W E X (Arc.onE W U E e x) p Wt Et Xt (onE x typed) pt) as endE.
  pose proof (fun x typed => thenm_typed Σ Γ W S X (Arc.onS W U S q x) t Wt St Xt (onS x typed) tt) as endS.
  pose proof (fun x typed => pullback_square_at_typed Σ Γ W U E S X x e q p t sq
    registry Wt Ut Et St Xt typed et qt pt tt sqt) as paths.
  pose proof (post_lift_cell_typed Σ Γ Cocart s W U E a b z e registry Wt Ut Et atype btype zt et) as ze.
  pose proof (post_lift_cell_typed Σ Γ Cocart s W U S a b z q registry Wt Ut St atype btype zt qt) as zq.
  pose proof (post_lift_cell_typed Σ Γ Cocart s W E X _ _ _ p registry Wt Et Xt (onE a atype) (onE b btype) ze pt) as zep.
  pose proof (post_lift_cell_typed Σ Γ Cocart s W S X _ _ _ t registry Wt St Xt (onS a atype) (onS b btype) zq tt) as zqt.
  pose proof (square_arrow_projection_agreement_typed Cocart s W U E S X e q p t sq a b z Σ Γ
    registry Wt Et St Xt pt tt Ut et qt sqt atype btype zt) as agreeing.
  assert (arrow_shape : forall Y f g, arrv Cocart s W Y f g = cellT s W Y f g).
  { intros; destruct s; reflexivity. }
  rewrite arrow_shape in zep, zqt.
  unfold square_arrow_projection_agreement_type in agreeing. rewrite arrow_shape in agreeing.
  unfold square_arrow_projection_forward, square_arrow_projection_forward_type.
  exact (cylinder_move_forward_converse_typed Σ Γ s W X
    (Arc.endE W U E X e p a) (Arc.endE W U E X e p b) (Arc.endS W U S X q t a) (Arc.endS W U S X q t b)
    (Arc.sq_at W U E S X e q p t sq a) (Arc.sq_at W U E S X e q p t sq b)
    (Arc.E_arrow Cocart s W U E X e p a b z) (Arc.S_arrow Cocart s W U S X q t a b z) _ Wt Xt
    (endE a atype) (endE b btype) (endS a atype) (endS b btype) (paths a atype) (paths b btype) zep zqt agreeing).
Qed.
