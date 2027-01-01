(* The reconstructed arrow projects to each supplied leg. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CylinderEndpointProjection CylinderProjectedArrow DirectedPullbackCylinder FibrationUnaryWhiskering
  ProductProjectionTyping Presupposition ResultTypeFormation PullbackArrowCylinder PullbackArrowEndpointCommutation PullbackArrowFromLegs
  PullbackConeEndpointProjection PullbackEndpointProjectionPasting PullbackFormation PullbackLiftCylinderAgreement
  PullbackLiftCylinderEndpointProjections PullbackLiftCylinderExtraction PullbackLiftEndpointCompatibilityReadout PullbackConeProjectionAgreement PullbackLiftCylinderLegs
  PullbackSquareAt UnaryArrowTransport UnaryCanonicalCylinder.
Import ListNotations.

Section Projection.
Context (v : sign) (s : side) (W E S X p t a b z w h : tm).
Local Definition P := pull_sg E S X p t.
Local Definition U := gen P 0.
Local Definition e := gen P 1.
Local Definition q := gen P 2.
Local Definition as_E x := thenm W U E x e.
Local Definition as_S x := thenm W U S x q.
Local Definition reverse := PullbackLiftEndpointCompatibilityReadout.ArrowReadout.square_reverse W E S X p t.
Local Definition l := reverse a.
Local Definition r := reverse b.
Local Definition m := PullbackArrowFromLegs.m v s W E S X p t a b z w h.
Local Definition stop := PullbackArrowFromLegs.stop v a b.
Local Definition at_end := PullbackArrowFromLegs.at_m v s W E S X p t a b z w h.
Local Definition endpoint := pullback_arrow_from_legs_endpoint v s W E S X p t a b z w h.
Local Definition arr := pullback_arrow_from_legs v s W E S X p t a b z w h.
Local Definition toE := PullbackArrowEndpointCommutation.toE v s W E S X p t a b z w h.
Local Definition toS := PullbackArrowEndpointCommutation.toS v s W E S X p t a b z w h.
Local Definition commutes := pullback_arrow_endpoint_commutation v s W E S X p t a b z w h.
Local Definition Y (first : bool) := if first then E else S.
Local Definition pr (first : bool) := if first then e else q.
Local Definition leg (first : bool) := if first then z else w.
Local Definition leg_beta := PullbackArrowCylinder.leg_beta v s W E S X p t a b z w l r h.
Local Definition on first x := thenm W U (Y first) x (pr first).
Local Definition endpoint_projection first i :=
  pullback_cone_endpoint_projection first E S X p t W (stop i) (at_end i) (toE i) (toS i) (commutes i).

Definition pullback_arrow_projection first :=
  cylinder_projected_arrow s W U (Y first) m (pr first) (stop false) (stop true) (leg first) (leg_beta first)
    (endpoint false) (endpoint true) (endpoint_projection first false) (endpoint_projection first true).

Definition pullback_arrow_projection_type first :=
  eqT (arrv v s W (Y first) (on first a) (on first b))
    (post_lift_cell v s W U (Y first) a b arr (pr first)) (leg first).

Local Lemma cylinder_part_shape first :
  PullbackArrowCylinder.leg v s W E S X p t a b z w first =
  unary_cylinder_part s W (Y first) (on first (stop false)) (on first (stop true)) (leg first) 0.
Proof.
  unfold PullbackArrowCylinder.leg, PullbackArrowCylinder.m, PullbackArrowCylinder.n,
    PullbackLiftCylinderLegs.leg_part, PullbackArrowCylinder.onE, PullbackArrowCylinder.onS,
    stop, PullbackArrowFromLegs.stop, PullbackArrowEndpointCommutation.stop, PullbackArrowCylinder.selected.
  unfold on, Y, pr, leg.
  destruct first, v; reflexivity.
Qed.

Local Lemma arrow_projection_shape first :
  cylinder_projected_arrow_type s W U (Y first) m (pr first) (stop false) (stop true) (leg first)
    (endpoint false) (endpoint true) = pullback_arrow_projection_type first.
Proof.
  unfold cylinder_projected_arrow_type, CylinderProjectedArrow.projected, CylinderProjectedArrow.ell,
    CylinderProjectedArrow.a_post, CylinderProjectedArrow.b_post, pullback_arrow_projection_type,
    arr, pullback_arrow_from_legs, on.
  rewrite PullbackLiftCylinderExtraction.orient_arrow, !PullbackLiftCylinderExtraction.chosen_map_shape.
  rewrite (PullbackLiftCylinderExtraction.orient_post v s W U (Y first) a b).
  reflexivity.
Qed.

Local Lemma projected_endpoint_shape (first i : bool) :
  (if first then toE i else toS i) =
  cylinder_endpoint_projection s W U (Y first) m (pr first)
    (unary_cylinder_part s W (Y first) (on first (stop false)) (on first (stop true)) (leg first) 0)
    (leg_beta first) i (on first (stop i))
    (unary_cylinder_part s W (Y first) (on first (stop false)) (on first (stop true)) (leg first)
      (if i then 2 else 1)).
Proof.
  unfold toE, toS, PullbackArrowEndpointCommutation.toE, PullbackArrowEndpointCommutation.toS,
    pullback_arrow_cylinder_total_endpoint, pullback_arrow_cylinder_base_endpoint, leg_beta,
    PullbackArrowCylinder.leg_beta, PullbackArrowCylinder.E_eval, PullbackArrowCylinder.S_eval.
  unfold PullbackArrowCylinder.m, PullbackArrowCylinder.n, PullbackLiftCylinderLegs.leg_part,
    PullbackArrowCylinder.onE, PullbackArrowCylinder.onS, on, Y, pr, leg,
    stop, PullbackArrowFromLegs.stop, PullbackArrowEndpointCommutation.stop, PullbackArrowCylinder.selected,
    PullbackLiftCylinderEndpointProjections.chosen, m, PullbackArrowFromLegs.m, PullbackArrowEndpointCommutation.lifted.
  destruct first, v; reflexivity.
Qed.

Local Lemma endpoint_path_shape i :
  pullback_cone_endpoint_path E S X p t W (stop i) (at_end i) (toE i) (toS i) (commutes i) = endpoint i.
Proof.
  unfold pullback_cone_endpoint_path, endpoint, pullback_arrow_from_legs_endpoint, pullback_arrow_endpoint_path,
    PullbackConeEndpointProjection.compare_end, PullbackConeEndpointProjection.compare_stop,
    PullbackConeEndpointProjection.square_agreement, PullbackConeEndpointProjection.cone, PullbackConeEndpointProjection.square,
    PullbackArrowEndpointCommutation.from_end, PullbackArrowEndpointCommutation.from_stop,
    PullbackArrowEndpointCommutation.compatible, PullbackArrowEndpointCommutation.endpoint_cone,
    PullbackArrowEndpointCommutation.chosen_square.
  reflexivity.
Qed.

Local Opaque pullback_square_at reverse_map_equality PullbackLiftCylinderAgreement.arrow_agrees thenm
  pullback_arrow_cylinder pullback_arrow_cylinder_total_endpoint pullback_arrow_cylinder_base_endpoint
  pullback_cylinder_end pullback_cone_projection_commutes.

Theorem pullback_arrow_projection_typed Σ Γ first :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ E star) ->
  derivable Σ (j_tm Γ S star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ p (mapT E X)) -> derivable Σ (j_tm Γ t (mapT S X)) ->
  derivable Σ (j_tm Γ a (mapT W U)) -> derivable Σ (j_tm Γ b (mapT W U)) ->
  derivable Σ (j_tm Γ z (arrv v s W E (as_E a) (as_E b))) ->
  derivable Σ (j_tm Γ w (arrv v s W S (as_S a) (as_S b))) ->
  derivable Σ (j_tm Γ h (PullbackLiftCylinderAgreement.arrow_agrees v s W E S X
    (as_E a) (as_E b) (as_S a) (as_S b) z w p t l r)) ->
  derivable Σ (j_tm Γ (pullback_arrow_projection first) (pullback_arrow_projection_type first)).
Proof.
  intros checked Wt Et St Xt pt tt atype bt zt wt same_t.
  pose proof (pull_typed Σ Γ E S X p t checked Et St Xt pt tt) as Ut.
  pose proof (pull_first_projection_typed Σ Γ E S X p t checked Et St Xt pt tt) as et.
  destruct (pull_second_projection_and_cell_typed Σ Γ E S X p t checked Et St Xt pt tt) as [qt ps].
  assert (stops : forall i, derivable Σ (j_tm Γ (stop i) (mapT W U))).
  { intro i. unfold stop, PullbackArrowFromLegs.stop, PullbackArrowEndpointCommutation.stop,
      PullbackArrowCylinder.selected, PullbackLiftCylinderEndpointProjections.chosen.
    destruct v, i; assumption. }
  assert (Yt : derivable Σ (j_tm Γ (Y first) star)) by (destruct first; assumption).
  assert (prt : derivable Σ (j_tm Γ (pr first) (mapT U (Y first)))) by (destruct first; assumption).
  assert (legt : derivable Σ (j_tm Γ (leg first) (arrv v s W (Y first) (on first a) (on first b)))).
  { destruct first; assumption. }
  assert (square_t : forall x, derivable Σ (j_tm Γ x (mapT W U)) ->
    derivable Σ (j_tm Γ (reverse x) (eqm W X
      (thenm W S X (as_S x) t) (thenm W E X (as_E x) p)))).
  { intros x xt.
    pose proof (pullback_square_at_typed Σ Γ W U E S X x e q p t (gen P 3)
      checked Wt Ut Et St Xt xt et qt pt tt ps) as k.
    pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked k)) as k_type.
    apply typed_cell_endpoints in k_type as [left_t right_t].
    exact (reverse_map_equality_typed _ _ _ _ _ _ _ Wt Xt left_t right_t k). }
  destruct (PullbackArrowCylinder.pullback_arrow_cylinder_typed v s W E S X p t a b z w l r h Σ Γ
    checked Wt Et St Xt pt tt atype bt zt wt (square_t a atype) (square_t b bt) same_t) as (mt & projected & ends).
  pose proof (projected first) as global_beta.
  unfold PullbackArrowCylinder.pullback_arrow_cylinder_projection_type in global_beta.
  rewrite cylinder_part_shape in global_beta.
  assert (data : forall i,
    derivable Σ (j_tm Γ (endpoint i) (eqm W U (at_end i) (stop i))) /\
    derivable Σ (j_tm Γ (endpoint_projection first i)
      (eqq W (Y first) (on first (at_end i)) (on first (stop i))
        (PullbackEndpointProjectionPasting.post_path W U (Y first) (pr first) (at_end i) (stop i) (endpoint i))
        (if first then toE i else toS i)))).
  { intro i.
    destruct (pullback_arrow_endpoint_commutation_typed v s W E S X p t a b z w h i Σ Γ
      checked Et St Xt pt tt Wt atype bt zt wt same_t) as [square_eq endpoint_t].
    split; [exact endpoint_t|].
    destruct (ends i) as [toEt toSt].
    pose proof (CylinderEndpointProjection.endpoint_typed Σ Γ s W U m i checked mt) as actual_t.
    unfold PullbackArrowEndpointCommutation.pullback_arrow_endpoint_commutation_type in square_eq.
    change (derivable Σ (j_tm Γ (toE i) (eqm W E (as_E (at_end i)) (as_E (stop i))))) in toEt.
    change (derivable Σ (j_tm Γ (toS i) (eqm W S (as_S (at_end i)) (as_S (stop i))))) in toSt.
    pose proof (pullback_cone_endpoint_projection_typed first E S X p t W (stop i) (at_end i) (toE i) (toS i) (commutes i)
      Σ Γ checked Et St Xt pt tt Wt (stops i) actual_t toEt toSt square_eq) as ep.
    unfold pullback_cone_endpoint_projection_type in ep.
    rewrite endpoint_path_shape in ep.
    destruct first; exact ep. }
  destruct (data false) as [start_t start_proj].
  destruct (data true) as [finish_t finish_proj].
  pose proof (cylinder_projected_arrow_typed s W U (Y first) m (pr first) (stop false) (stop true)
    (leg first) (leg_beta first) (endpoint false) (endpoint true) (endpoint_projection first false) (endpoint_projection first true)
    Σ Γ checked Wt Ut Yt (stops false) (stops true) mt prt) as project.
  rewrite PullbackLiftCylinderExtraction.orient_arrow in legt.
  unfold on in legt.
  unfold stop, PullbackArrowFromLegs.stop, PullbackArrowEndpointCommutation.stop, PullbackArrowCylinder.selected.
  rewrite !PullbackLiftCylinderExtraction.chosen_map_shape in legt.
  specialize (project legt global_beta start_t finish_t).
  unfold CylinderProjectedArrow.l_prescribed, CylinderProjectedArrow.r_prescribed, CylinderProjectedArrow.n_l, CylinderProjectedArrow.n_r in project.
  rewrite projected_endpoint_shape in start_proj, finish_proj.
  cbv beta iota zeta in start_proj, finish_proj.

  rewrite <- arrow_projection_shape.
  exact (project start_proj finish_proj).
Qed.
End Projection.
