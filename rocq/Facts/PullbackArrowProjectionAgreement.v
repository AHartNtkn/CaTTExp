(* A pullback arrow has compatible projections along the pullback square. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import DirectedArrowEquality DirectedEndpointTransportPasting DirectedPostcompositionEquality
  FibrationUnaryWhiskering LiftArrowTransformEquations ProductProjectionTyping PullbackFormation
  PullbackLiftTotalArrow PullbackSquareAt RestrictedLiftProjection SelfPullCellCoherences
  SelfPullSupportingCoherences UnaryArrowTransport.

Local Strategy 1 [pullback_square_at directed_endpoint_transport_pasting_type
  directed_postcomposition_equality_type directed_postcomposition_associativity_type].

Section Projection.
Context (v : sign) (s : side) (W U E S X e q p t sq a b z : tm).
Local Definition ep := thenm U E X e p.
Local Definition qt := thenm U S X q t.
Local Definition onE x := thenm W U E x e.
Local Definition onS x := thenm W U S x q.
Local Definition endE x := thenm W E X (onE x) p.
Local Definition endS x := thenm W S X (onS x) t.
Local Definition endEP x := thenm W U X x ep.
Local Definition endQT x := thenm W U X x qt.
Local Definition post := post_lift_cell v s.
Local Definition move := PullbackLiftTotalArrow.move_lift_leg v s W X.
Local Definition E_arrow := post W E X (onE a) (onE b) (post W U E a b z e) p.
Local Definition S_arrow := post W S X (onS a) (onS b) (post W U S a b z q) t.
Local Definition ep_arrow := post W U X a b z ep.
Local Definition qt_arrow := post W U X a b z qt.
Local Definition left x := assoc3 W U E X x e p.
Local Definition mid x := wh W U X x ep qt sq.
Local Definition right x := assoc3 W U S X x q t.
Local Definition right_rev x := reverse_map_equality W X (endS x) (endQT x) (right x).
Local Definition sq_at x := pullback_square_at W U E S X x e q p t sq.
Local Definition move_l := move (endEP a) (endEP b) (endE a) (endE b) (left a) (left b).
Local Definition move_m := move (endQT a) (endQT b) (endEP a) (endEP b) (mid a) (mid b).
Local Definition move_r := move (endS a) (endS b) (endQT a) (endQT b) (right_rev a) (right_rev b).
Local Definition result := move (endS a) (endS b) (endE a) (endE b) (sq_at a) (sq_at b) S_arrow.
Local Definition step1 := move_l ep_arrow.
Local Definition step2 := move_l (move_m qt_arrow).
Local Definition step3 := move_l (move_m (move_r S_arrow)).
Local Definition eq1 := directed_postcomposition_associativity false v s W U E X a b z e p.
Local Definition eq2 := lift_transport_arrow_equation v s W X (endEP a) (endEP b) (endE a) (endE b)
  (left a) (left b) ep_arrow (move_m qt_arrow) (directed_postcomposition_equality v s W U X a b z ep qt sq).
Local Definition reversed := directed_postcomposition_associativity true v s W U S X a b z q t.
Local Definition lifted := lift_transport_arrow_equation v s W X (endQT a) (endQT b) (endEP a) (endEP b)
  (mid a) (mid b) qt_arrow (move_r S_arrow) reversed.
Local Definition eq3 := lift_transport_arrow_equation v s W X (endEP a) (endEP b) (endE a) (endE b)
  (left a) (left b) (move_m qt_arrow) (move_m (move_r S_arrow)) lifted.
Local Definition eq4 := directed_endpoint_transport_pasting v s W X
  (endE a) (endEP a) (endQT a) (endS a) (endE b) (endEP b) (endQT b) (endS b)
  (left a) (mid a) (right a) (left b) (mid b) (right b) S_arrow.
Local Definition chain := DirectedArrowEquality.directed_arrow_equality_chain v s W X (endE a) (endE b).

Definition square_arrow_projection_agreement_type := eqT (arrv v s W X (endE a) (endE b)) E_arrow result.
Definition square_arrow_projection_agreement :=
  chain E_arrow step2 result (chain E_arrow step1 step2 eq1 eq2) (chain step2 step3 result eq3 eq4).

Local Lemma pasted_type :
  directed_endpoint_transport_pasting_type v s W X
    (endE a) (endEP a) (endQT a) (endS a) (endE b) (endEP b) (endQT b) (endS b)
    (left a) (mid a) (right a) (left b) (mid b) (right b) S_arrow =
  eqT (arrv v s W X (endE a) (endE b)) step3 result.
Proof.
  cbv [directed_endpoint_transport_pasting_type step3 result move_l move_m move_r move
    sq_at pullback_square_at left mid right right_rev endE endEP endQT endS onE onS ep qt].
  reflexivity.
Qed.

Theorem square_arrow_projection_agreement_typed Σ Γ :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ E star) ->
  derivable Σ (j_tm Γ S star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ p (mapT E X)) -> derivable Σ (j_tm Γ t (mapT S X)) ->
  derivable Σ (j_tm Γ U star) ->
  derivable Σ (j_tm Γ e (mapT U E)) -> derivable Σ (j_tm Γ q (mapT U S)) ->
  derivable Σ (j_tm Γ sq (eqm U X ep qt)) ->
  derivable Σ (j_tm Γ a (mapT W U)) -> derivable Σ (j_tm Γ b (mapT W U)) ->
  derivable Σ (j_tm Γ z (arrv v s W U a b)) ->
  derivable Σ (j_tm Γ square_arrow_projection_agreement square_arrow_projection_agreement_type).
Proof.
  intros reg Wt Et St Xt pt tt Ut et q_type sqt atype btype zt.
  pose proof (thenm_typed _ _ _ _ _ _ _ Ut Et Xt et pt) as ept.
  pose proof (thenm_typed _ _ _ _ _ _ _ Ut St Xt q_type tt) as qtt.
  assert (endpoint : forall x, derivable Σ (j_tm Γ x (mapT W U)) ->
    derivable Σ (j_tm Γ (onE x) (mapT W E)) /\
    derivable Σ (j_tm Γ (onS x) (mapT W S)) /\
    derivable Σ (j_tm Γ (endE x) (mapT W X)) /\
    derivable Σ (j_tm Γ (endS x) (mapT W X)) /\
    derivable Σ (j_tm Γ (endEP x) (mapT W X)) /\
    derivable Σ (j_tm Γ (endQT x) (mapT W X)) /\
    derivable Σ (j_tm Γ (left x) (eqm W X (endE x) (endEP x))) /\
    derivable Σ (j_tm Γ (mid x) (eqm W X (endEP x) (endQT x))) /\
    derivable Σ (j_tm Γ (right x) (eqm W X (endS x) (endQT x))) /\
    derivable Σ (j_tm Γ (right_rev x) (eqm W X (endQT x) (endS x)))).
  { intros x xt.
    pose proof (thenm_typed _ _ _ _ _ _ _ Wt Ut Et xt et) as xe.
    pose proof (thenm_typed _ _ _ _ _ _ _ Wt Ut St xt q_type) as xq.
    pose proof (thenm_typed _ _ _ _ _ _ _ Wt Et Xt xe pt) as xp.
    pose proof (thenm_typed _ _ _ _ _ _ _ Wt St Xt xq tt) as xt'.
    pose proof (thenm_typed _ _ _ _ _ _ _ Wt Ut Xt xt ept) as xep.
    pose proof (thenm_typed _ _ _ _ _ _ _ Wt Ut Xt xt qtt) as xqt.
    pose proof (assoc3_typed _ _ _ _ _ _ _ _ _ Wt Ut Et Xt xt et pt) as xl.
    pose proof (wh_typed _ _ _ _ _ _ _ _ _ reg Wt Ut Xt xt ept qtt sqt) as xm.
    pose proof (assoc3_typed _ _ _ _ _ _ _ _ _ Wt Ut St Xt xt q_type tt) as xr.
    pose proof (reverse_map_equality_typed _ _ _ _ _ _ _ Wt Xt xt' xqt xr) as br.
    repeat split; assumption. }
  destruct (endpoint a atype) as (aet & ast & aE & aS & aEP & aQT & al & am & ar & arr).
  destruct (endpoint b btype) as (bet & bst & bE & bS & bEP & bQT & bl & bm & br & brr).
  pose proof (post_lift_cell_typed Σ Γ v s W U S a b z q reg Wt Ut St atype btype zt q_type) as zs.
  pose proof (post_lift_cell_typed Σ Γ v s W S X (onS a) (onS b) _ t reg Wt St Xt ast bst zs tt) as zS.
  pose proof (directed_postcomposition_associativity_typed Σ Γ false v s W U E X a b z e p
    Wt Ut Et Xt atype btype zt et pt) as e1.
  pose proof (directed_postcomposition_equality_typed Σ Γ v s W U X a b z ep qt sq
    Wt Ut Xt atype btype zt ept qtt sqt) as mid_eq.
  pose proof (lift_transport_arrow_equation_typed Σ Γ v s W X (endEP a) (endEP b) (endE a) (endE b)
    (left a) (left b) ep_arrow (move_m qt_arrow) _ reg Wt Xt aEP bEP aE bE al bl mid_eq) as e2.
  pose proof (directed_postcomposition_associativity_typed Σ Γ true v s W U S X a b z q t
    Wt Ut St Xt atype btype zt q_type tt) as rev_eq.
  pose proof (lift_transport_arrow_equation_typed Σ Γ v s W X (endQT a) (endQT b) (endEP a) (endEP b)
    (mid a) (mid b) qt_arrow (move_r S_arrow) _ reg Wt Xt aQT bQT aEP bEP am bm rev_eq) as lift_eq.
  pose proof (lift_transport_arrow_equation_typed Σ Γ v s W X (endEP a) (endEP b) (endE a) (endE b)
    (left a) (left b) (move_m qt_arrow) (move_m (move_r S_arrow)) _ reg Wt Xt aEP bEP aE bE al bl lift_eq) as e3.
  pose proof (directed_endpoint_transport_pasting_typed Σ Γ v s W X
    (endE a) (endEP a) (endQT a) (endS a) (endE b) (endEP b) (endQT b) (endS b)
    (left a) (mid a) (right a) (left b) (mid b) (right b) S_arrow
    Wt Xt aE aEP aQT aS bE bEP bQT bS al am ar bl bm br zS) as e4.
  rewrite pasted_type in e4.
  pose proof (RestrictedLiftProjection.chain_typed_from_equations v s W Σ Γ X (endE a) (endE b) E_arrow step1 step2
    _ _ reg Wt Xt aE bE e1 e2) as eq12.
  pose proof (RestrictedLiftProjection.chain_typed_from_equations v s W Σ Γ X (endE a) (endE b) step2 step3 result
    _ _ reg Wt Xt aE bE e3 e4) as eq34.
  exact (RestrictedLiftProjection.chain_typed_from_equations v s W Σ Γ X (endE a) (endE b) E_arrow step2 result
    _ _ reg Wt Xt aE bE eq12 eq34).
Qed.
End Projection.

Section Pullback.
Context (v : sign) (s : side) (W E S X p t a b z : tm).
Local Definition P := pull_sg E S X p t.
Local Definition U := gen P 0.
Local Definition e := gen P 1.
Local Definition q := gen P 2.
Local Definition sq := gen P 3.

Definition pullback_arrow_projection_agreement_type :=
  square_arrow_projection_agreement_type v s W U E S X e q p t sq a b z.
Definition pullback_arrow_projection_agreement :=
  square_arrow_projection_agreement v s W U E S X e q p t sq a b z.

Theorem pullback_arrow_projection_agreement_typed Σ Γ :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ E star) ->
  derivable Σ (j_tm Γ S star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ p (mapT E X)) -> derivable Σ (j_tm Γ t (mapT S X)) ->
  derivable Σ (j_tm Γ a (mapT W U)) -> derivable Σ (j_tm Γ b (mapT W U)) ->
  derivable Σ (j_tm Γ z (arrv v s W U a b)) ->
  derivable Σ (j_tm Γ pullback_arrow_projection_agreement pullback_arrow_projection_agreement_type).
Proof.
  intros reg Wt Et St Xt pt tt atype btype zt.
  pose proof (pull_typed Σ Γ E S X p t reg Et St Xt pt tt) as Ut.
  pose proof (pull_first_projection_typed Σ Γ E S X p t reg Et St Xt pt tt) as et.
  destruct (pull_second_projection_and_cell_typed Σ Γ E S X p t reg Et St Xt pt tt) as [qt sqt].
  exact (square_arrow_projection_agreement_typed v s W U E S X e q p t sq a b z Σ Γ
    reg Wt Et St Xt pt tt Ut et qt sqt atype btype zt).
Qed.
End Pullback.
