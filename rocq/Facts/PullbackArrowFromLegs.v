(* Form a directed arrow in the pullback from the indicated arrows and square. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CylinderEndpointProjection DirectedPullbackCylinder Presupposition ProductProjectionTyping
  PullbackArrowCylinder PullbackArrowEndpointCommutation PullbackFormation PullbackLiftCylinderAgreement PullbackLiftCylinderEndpointProjections PullbackSquareAt ResultTypeFormation UnaryArrowTransport UnaryMapEquations.
Import ListNotations.

Local Opaque thenm pullback_square_at pullback_arrow_cylinder_total_endpoint pullback_arrow_cylinder_base_endpoint.

Section Arrow.
Context (v : sign) (s : side) (W E S X p t a b z w h : tm).
Local Definition P := pull_sg E S X p t.
Local Definition U := gen P 0.
Local Definition e := gen P 1.
Local Definition q := gen P 2.
Local Definition as_E x := thenm W U E x e.
Local Definition as_S x := thenm W U S x q.
Local Definition square x := pullback_square_at W U E S X x e q p t (gen P 3).
Local Definition left x := thenm W E X (as_E x) p.
Local Definition right x := thenm W S X (as_S x) t.
Local Definition reverse x := reverse_map_equality W X (left x) (right x) (square x).
Local Definition m := PullbackArrowEndpointCommutation.lifted v s W E S X p t a b z w h.
Local Definition stop := PullbackArrowEndpointCommutation.stop v a b.
Local Definition at_m := PullbackArrowEndpointCommutation.kW v s W E S X p t a b z w h.
Definition pullback_arrow_from_legs_endpoint :=
  pullback_arrow_endpoint_path v s W E S X p t a b z w h.

Definition pullback_arrow_from_legs :=
  directed_pullback_cylinder s W U m (stop false) (stop true)
    (pullback_arrow_from_legs_endpoint false) (pullback_arrow_from_legs_endpoint true).

Theorem pullback_arrow_from_legs_typed Σ Γ :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ E star) ->
  derivable Σ (j_tm Γ S star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ p (mapT E X)) -> derivable Σ (j_tm Γ t (mapT S X)) ->
  derivable Σ (j_tm Γ a (mapT W U)) -> derivable Σ (j_tm Γ b (mapT W U)) ->
  derivable Σ (j_tm Γ z (arrv v s W E (as_E a) (as_E b))) ->
  derivable Σ (j_tm Γ w (arrv v s W S (as_S a) (as_S b))) ->
  derivable Σ (j_tm Γ h (PullbackLiftCylinderAgreement.arrow_agrees v s W E S X
    (as_E a) (as_E b) (as_S a) (as_S b) z w p t (reverse a) (reverse b))) ->
  derivable Σ (j_tm Γ pullback_arrow_from_legs (arrv v s W U a b)) /\
  forall i, derivable Σ (j_tm Γ (pullback_arrow_from_legs_endpoint i) (eqm W U (at_m i) (stop i))).
Proof.
  intros checked Wt Et St Xt pt tt atype bt zt wt same_t.
  pose proof (pull_typed Σ Γ E S X p t checked Et St Xt pt tt) as Ut.
  pose proof (pull_first_projection_typed Σ Γ E S X p t checked Et St Xt pt tt) as et.
  destruct (pull_second_projection_and_cell_typed Σ Γ E S X p t checked Et St Xt pt tt) as [qt st].
  assert (chosen : forall i, derivable Σ (j_tm Γ (stop i) (mapT W U))).
  { intro i. unfold stop, PullbackArrowEndpointCommutation.stop, PullbackArrowCylinder.selected, PullbackLiftCylinderEndpointProjections.chosen. destruct v, i; assumption. }
  assert (square_t : forall x, derivable Σ (j_tm Γ x (mapT W U)) ->
    derivable Σ (j_tm Γ (square x) (eqm W X (left x) (right x)))).
  { intros x xt. exact (pullback_square_at_typed Σ Γ W U E S X x e q p t (gen P 3)
      checked Wt Ut Et St Xt xt et qt pt tt st). }
  assert (reverse_t : forall x, derivable Σ (j_tm Γ x (mapT W U)) ->
    derivable Σ (j_tm Γ (reverse x) (eqm W X (right x) (left x)))).
  { intros x xt. pose proof (square_t x xt) as sx.
    pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked sx)) as sx_type.
    apply typed_cell_endpoints in sx_type as [lt rt].
    exact (reverse_map_equality_typed Σ Γ W X (left x) (right x) (square x) Wt Xt lt rt sx). }
  destruct (pullback_arrow_cylinder_typed v s W E S X p t a b z w (reverse a) (reverse b) h
    Σ Γ checked Wt Et St Xt pt tt atype bt zt wt (reverse_t a atype) (reverse_t b bt) same_t) as [mt _].
  assert (endpoints_t : forall i, derivable Σ (j_tm Γ (pullback_arrow_from_legs_endpoint i) (eqm W U (at_m i) (stop i)))).
  { intro i.
    exact (Logic.proj2 (pullback_arrow_endpoint_commutation_typed v s W E S X p t a b z w h i Σ Γ
      checked Et St Xt pt tt Wt atype bt zt wt same_t)). }
  split; [|exact endpoints_t].
  pose proof (directed_pullback_cylinder_typed Σ Γ s W U m (stop false) (stop true) _ _
    checked mt (chosen false) (chosen true) (endpoints_t false) (endpoints_t true)) as formed.
  unfold pullback_arrow_from_legs.
  unfold stop, PullbackArrowEndpointCommutation.stop, PullbackArrowCylinder.selected, PullbackLiftCylinderEndpointProjections.chosen in formed |- *.
  destruct v; exact formed.
Qed.
End Arrow.
