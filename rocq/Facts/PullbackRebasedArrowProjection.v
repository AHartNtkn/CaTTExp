(* Compare the base projections after rebasing the endpoints of a pullback arrow. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CanonicalCylinderPostcomposition CylinderEvaluationPostcomposition DirectedArrowEquality DirectedLiftTransportComposition
  FibrationUnaryWhiskering LiftArrowTransformEquations ProductProjectionTyping PullbackFormation
  PullbackArrowProjectionAgreement PullbackLiftTotalArrow PullbackSquareAt RestrictedLiftProjection SphereBridgeTyping.

Section Projection.
Context (v : sign) (s : side) (W U E S X e q p t sq a b A B l r z : tm).
Local Definition aE := thenm W U E a e.
Local Definition bE := thenm W U E b e.
Local Definition aS := thenm W U S a q.
Local Definition bS := thenm W U S b q.
Local Definition onE x := thenm W E X x p.
Local Definition onS x := thenm W S X x t.
Local Definition zE := post_lift_cell v s W U E a b z e.
Local Definition zS := post_lift_cell v s W U S a b z q.
Local Definition X_arrow_E := post_lift_cell v s W E X aE bE zE p.
Local Definition X_arrow_S := post_lift_cell v s W S X aS bS zS t.
Local Definition move := PullbackLiftTotalArrow.move_lift_leg v s W X.
Local Definition l' := term (postc (Cel (Hm W E A aE) l) X p).
Local Definition r' := term (postc (Cel (Hm W E B bE) r) X p).
Local Definition left_square := pullback_square_at W U E S X a e q p t sq.
Local Definition right_square := pullback_square_at W U E S X b e q p t sq.
Local Definition middle := move (onS aS) (onS bS) (onE aE) (onE bE) left_square right_square X_arrow_S.
Local Definition final_move := move (onE aE) (onE bE) (onE A) (onE B) l' r'.
Local Definition step1 := final_move X_arrow_E.
Local Definition step2 := final_move middle.
Local Definition square_left := cylinder_endpoint_chain W X (onE A) (onE aE) (onS aS) l' left_square.
Local Definition square_right := cylinder_endpoint_chain W X (onE B) (onE bE) (onS bS) r' right_square.
Local Definition result := move (onS aS) (onS bS) (onE A) (onE B) square_left square_right X_arrow_S.
Local Definition square_rebased := PullbackLiftTotalArrow.move_lift_leg v s W E aE bE A B l r zE.
Local Definition projected := post_lift_cell v s W E X A B square_rebased p.
Local Definition eq1 := lift_moved_arrow_postcomposition v s W E X aE bE A B l r zE p.
Local Definition eq2 := lift_transport_arrow_equation v s W X (onE aE) (onE bE) (onE A) (onE B) l' r'
  X_arrow_E middle (square_arrow_projection_agreement v s W U E S X e q p t sq a b z).
Local Definition eq3 := lift_endpoint_transport_composition v s W X (onS aS) (onS bS) (onE aE) (onE bE)
  (onE A) (onE B) X_arrow_S left_square right_square l' r'.
Local Definition chain := directed_arrow_equality_chain v s W X (onE A) (onE B).

Definition square_rebased_arrow_projection_type := eqT (arrv v s W X (onE A) (onE B)) projected result.
Definition square_rebased_arrow_projection :=
  chain projected step2 result (chain projected step1 step2 eq1 eq2) eq3.

Local Lemma projected_arrow_type_shape :
  square_arrow_projection_agreement_type v s W U E S X e q p t sq a b z =
  eqT (arrv v s W X (onE aE) (onE bE)) X_arrow_E middle.
Proof.
  cbv [square_arrow_projection_agreement_type PullbackArrowProjectionAgreement.endE
    PullbackArrowProjectionAgreement.endS PullbackArrowProjectionAgreement.onE PullbackArrowProjectionAgreement.onS
    PullbackArrowProjectionAgreement.E_arrow PullbackArrowProjectionAgreement.S_arrow PullbackArrowProjectionAgreement.result
    PullbackArrowProjectionAgreement.post PullbackArrowProjectionAgreement.move PullbackArrowProjectionAgreement.sq_at
    onE onS aE bE aS bS X_arrow_E X_arrow_S zE zS middle move left_square right_square].
  reflexivity.
Qed.

Local Lemma composite_type_shape :
  lift_endpoint_transport_composition_type v s W X (onS aS) (onS bS) (onE aE) (onE bE)
    (onE A) (onE B) X_arrow_S left_square right_square l' r' =
  eqT (arrv v s W X (onE A) (onE B)) step2 result.
Proof.
  cbv [lift_endpoint_transport_composition_type DirectedEndpointTransportComposition.chain
    cylinder_endpoint_chain step2 result final_move middle move square_left square_right].
  reflexivity.
Qed.

Theorem square_rebased_arrow_projection_components_typed Σ Γ :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ E star) ->
  derivable Σ (j_tm Γ S star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ p (mapT E X)) -> derivable Σ (j_tm Γ t (mapT S X)) ->
  derivable Σ (j_tm Γ U star) ->
  derivable Σ (j_tm Γ e (mapT U E)) -> derivable Σ (j_tm Γ q (mapT U S)) ->
  derivable Σ (j_tm Γ sq (eqm U X (thenm U E X e p) (thenm U S X q t))) ->
  derivable Σ (j_tm Γ a (mapT W U)) -> derivable Σ (j_tm Γ b (mapT W U)) ->
  derivable Σ (j_tm Γ A (mapT W E)) -> derivable Σ (j_tm Γ B (mapT W E)) ->
  derivable Σ (j_tm Γ l (eqm W E A aE)) -> derivable Σ (j_tm Γ r (eqm W E B bE)) ->
  derivable Σ (j_tm Γ z (arrv v s W U a b)) ->
  derivable Σ (j_tm Γ square_left (eqm W X (onE A) (onS aS))) /\
  derivable Σ (j_tm Γ square_right (eqm W X (onE B) (onS bS))) /\
  derivable Σ (j_tm Γ eq1 (eqT (arrv v s W X (onE A) (onE B)) projected step1)) /\
  derivable Σ (j_tm Γ eq2 (eqT (arrv v s W X (onE A) (onE B)) step1 step2)) /\
  derivable Σ (j_tm Γ eq3 (eqT (arrv v s W X (onE A) (onE B)) step2 result)).
Proof.
  intros reg Wt Et St Xt pt tt Ut et qt square_type atype btype At Bt lt rt zt.
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Ut Et atype et) as aEt.
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Ut Et btype et) as bEt.
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Ut St atype qt) as aSt.
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Ut St btype qt) as bSt.
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Et Xt aEt pt) as ae.
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Et Xt bEt pt) as be.
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt St Xt aSt tt) as a_s.
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt St Xt bSt tt) as b_s.
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Et Xt At pt) as ax.
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Et Xt Bt pt) as bx.
  pose proof (sphere_post_equation_typed Σ Γ W E X A aE l p reg Wt Et Xt At aEt lt pt) as l't.
  pose proof (sphere_post_equation_typed Σ Γ W E X B bE r p reg Wt Et Xt Bt bEt rt pt) as r't.
  pose proof (pullback_square_at_typed Σ Γ W U E S X a e q p t sq reg Wt Ut Et St Xt atype et qt pt tt square_type) as ls.
  pose proof (pullback_square_at_typed Σ Γ W U E S X b e q p t sq reg Wt Ut Et St Xt btype et qt pt tt square_type) as rs.
  pose proof (post_lift_cell_typed Σ Γ v s W U E a b z e reg Wt Ut Et atype btype zt et) as zEt.
  pose proof (post_lift_cell_typed Σ Γ v s W U S a b z q reg Wt Ut St atype btype zt qt) as zSt.
  pose proof (post_lift_cell_typed Σ Γ v s W S X aS bS zS t reg Wt St Xt aSt bSt zSt tt) as Zs.
  pose proof (lift_moved_arrow_postcomposition_typed Σ Γ v s W E X aE bE A B l r zE p
    Wt Et Xt aEt bEt At Bt lt rt zEt pt) as first_eq.
  pose proof (square_arrow_projection_agreement_typed v s W U E S X e q p t sq a b z Σ Γ reg Wt Et St Xt pt tt Ut et qt square_type atype btype zt) as agreement.
  rewrite projected_arrow_type_shape in agreement.
  pose proof (lift_transport_arrow_equation_typed Σ Γ v s W X (onE aE) (onE bE) (onE A) (onE B)
    l' r' X_arrow_E middle _ reg Wt Xt ae be ax bx l't r't agreement) as second_eq.
  pose proof (lift_endpoint_transport_composition_typed Σ Γ v s W X (onS aS) (onS bS) (onE aE) (onE bE)
    (onE A) (onE B) X_arrow_S left_square right_square l' r'
    Wt Xt a_s b_s ae be ax bx Zs ls rs l't r't) as last_eq.
  rewrite composite_type_shape in last_eq.
  split.
  { exact (cylinder_endpoint_chain_typed Σ Γ W X (onE A) (onE aE) (onS aS) l' left_square
      Wt Xt ax ae a_s l't ls). }
  split.
  { exact (cylinder_endpoint_chain_typed Σ Γ W X (onE B) (onE bE) (onS bS) r' right_square
      Wt Xt bx be b_s r't rs). }
  repeat split; assumption.
Qed.

Theorem square_rebased_arrow_projection_typed Σ Γ :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ E star) ->
  derivable Σ (j_tm Γ S star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ p (mapT E X)) -> derivable Σ (j_tm Γ t (mapT S X)) ->
  derivable Σ (j_tm Γ U star) ->
  derivable Σ (j_tm Γ e (mapT U E)) -> derivable Σ (j_tm Γ q (mapT U S)) ->
  derivable Σ (j_tm Γ sq (eqm U X (thenm U E X e p) (thenm U S X q t))) ->
  derivable Σ (j_tm Γ a (mapT W U)) -> derivable Σ (j_tm Γ b (mapT W U)) ->
  derivable Σ (j_tm Γ A (mapT W E)) -> derivable Σ (j_tm Γ B (mapT W E)) ->
  derivable Σ (j_tm Γ l (eqm W E A aE)) -> derivable Σ (j_tm Γ r (eqm W E B bE)) ->
  derivable Σ (j_tm Γ z (arrv v s W U a b)) ->
  derivable Σ (j_tm Γ square_left (eqm W X (onE A) (onS aS))) /\
  derivable Σ (j_tm Γ square_right (eqm W X (onE B) (onS bS))) /\
  derivable Σ (j_tm Γ square_rebased_arrow_projection square_rebased_arrow_projection_type).
Proof.
  intros reg Wt Et St Xt pt tt Ut et qt square_type atype btype At Bt lt rt zt.
  destruct (square_rebased_arrow_projection_components_typed Σ Γ
    reg Wt Et St Xt pt tt Ut et qt square_type atype btype At Bt lt rt zt)
    as (left_t & right_t & first_eq & second_eq & last_eq).
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Et Xt At pt) as ax.
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Et Xt Bt pt) as bx.
  pose proof (RestrictedLiftProjection.chain_typed_from_equations v s W Σ Γ X (onE A) (onE B)
    projected step1 step2 _ _ reg Wt Xt ax bx first_eq second_eq) as prefix.
  split; [exact left_t|]. split; [exact right_t|].
  exact (RestrictedLiftProjection.chain_typed_from_equations v s W Σ Γ X (onE A) (onE B)
    projected step2 result _ _ reg Wt Xt ax bx prefix last_eq).
Qed.
End Projection.

Section Pullback.
Context (v : sign) (s : side) (W E S X p t a b A B l r z : tm).
Local Definition P := pull_sg E S X p t.
Local Definition U := gen P 0.
Local Definition e := gen P 1.
Local Definition q := gen P 2.
Local Definition sq := gen P 3.

Local Definition left := square_left W U E S X e q p t sq a A l.
Local Definition right := square_right W U E S X e q p t sq b B r.
Local Definition rebased := square_rebased v s W U E e a b A B l r z.

Definition pullback_rebased_arrow_projection_type :=
  square_rebased_arrow_projection_type v s W U E S X e q p t sq a b A B l r z.
Definition pullback_rebased_arrow_projection :=
  square_rebased_arrow_projection v s W U E S X e q p t sq a b A B l r z.

Local Definition project_E x := thenm W U E x e.
Local Definition project_S x := thenm W U S x q.

Theorem pullback_rebased_arrow_projection_typed Σ Γ :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ E star) ->
  derivable Σ (j_tm Γ S star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ p (mapT E X)) -> derivable Σ (j_tm Γ t (mapT S X)) ->
  derivable Σ (j_tm Γ a (mapT W U)) -> derivable Σ (j_tm Γ b (mapT W U)) ->
  derivable Σ (j_tm Γ A (mapT W E)) -> derivable Σ (j_tm Γ B (mapT W E)) ->
  derivable Σ (j_tm Γ l (eqm W E A (project_E a))) -> derivable Σ (j_tm Γ r (eqm W E B (project_E b))) ->
  derivable Σ (j_tm Γ z (arrv v s W U a b)) ->
  derivable Σ (j_tm Γ left (eqm W X (thenm W E X A p) (thenm W S X (project_S a) t))) /\
  derivable Σ (j_tm Γ right (eqm W X (thenm W E X B p) (thenm W S X (project_S b) t))) /\
  derivable Σ (j_tm Γ pullback_rebased_arrow_projection pullback_rebased_arrow_projection_type).
Proof.
  intros reg Wt Et St Xt pt tt atype btype At Bt lt rt zt.
  pose proof (pull_typed Σ Γ E S X p t reg Et St Xt pt tt) as Ut.
  pose proof (pull_first_projection_typed Σ Γ E S X p t reg Et St Xt pt tt) as et.
  destruct (pull_second_projection_and_cell_typed Σ Γ E S X p t reg Et St Xt pt tt) as [qt sqt].
  exact (square_rebased_arrow_projection_typed v s W U E S X e q p t sq a b A B l r z Σ Γ
    reg Wt Et St Xt pt tt Ut et qt sqt atype btype At Bt lt rt zt).
Qed.
End Pullback.
