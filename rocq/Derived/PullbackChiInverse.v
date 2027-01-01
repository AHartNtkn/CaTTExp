(* The inverse map between the actual pullback χ cones. *)
From Stdlib Require Import Lia.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import FamilyPullbackCommaTyping FibrationPremiseTyping Presupposition
  ProductProjectionTyping PullbackLiftCylinderAgreement PullbackSquareAt UnaryArrowTransport PullbackArrowFromLegs PullbackArrowProjection PullbackChiFrame ResidualFormation ResultTypeFormation.
From CaTTExp.Derived Require Import ChiSourceChange PullbackChiInverseArrow PullbackChiInverseArrowAgreement
  PullbackChiRightFields PullbackChiRightProjection.

Import ListNotations.

Section Lift.
Context (v : sign) (s : side) (S X t : tm) (G : list tm).
Local Definition E := part_of G 0.
Local Definition p := part_of G 1.
Local Definition W := PullbackChiRightProjection.W v s S X t G.
Local Definition V := PullbackChiRightProjection.V v s S X t G.
Local Definition U := PullbackChiRightProjection.U S X t G.
Local Definition a := PullbackChiRightProjection.a' v s S X t G.
Local Definition h := PullbackChiRightProjection.h v s S X t G.
Local Definition ha := PullbackChiRightProjection.ha v s S X t G.
Local Definition z := PullbackChiRightProjection.z v s S X t G.
Local Definition k := PullbackChiRightProjection.k v s S X t G.
Local Definition total_arrow := pullback_chi_inverse_E_arrow v s S X t G.
Local Definition same := pullback_chi_inverse_arrow_agreement v s S X t G.

Definition pullback_chi_inverse_arrow :=
  pullback_arrow_from_legs v s W E S X p t ha z total_arrow k same.
Definition pullback_chi_inverse :=
  lft (pulled_chi_left v s S X t G) [pullback_chi_inverse_arrow;z;h;W] 0.

Local Definition fE x := PullbackArrowFromLegs.as_E W E S X p t x.
Local Definition fS x := PullbackArrowFromLegs.as_S W E S X p t x.
Local Definition square_at x := PullbackArrowFromLegs.reverse W E S X p t x.

Local Lemma source_square_shape :
  reverse_map_equality (PullbackChiInverseArrowAgreement.W v s S X t G) X
    (thenm (PullbackChiInverseArrowAgreement.W v s S X t G) (PullbackChiInverseArrowAgreement.E G) X
      (PullbackChiInverseArrowAgreement.source_amended v s S X t G) (PullbackChiInverseArrowAgreement.p G))
    (PullbackChiInverseArrowAgreement.xS v s S X t G) (PullbackChiInverseArrowAgreement.left_square v s S X t G) = square_at ha.
Proof.
  unfold square_at, PullbackArrowFromLegs.reverse, PullbackArrowFromLegs.square,
    PullbackArrowFromLegs.left, PullbackArrowFromLegs.right, fE, fS.
  unfold PullbackChiInverseArrowAgreement.left_square, PullbackChiInverseRightNormalization.path_source.
  reflexivity.
Qed.

Local Lemma target_square_shape :
  reverse_map_equality (PullbackChiInverseArrowAgreement.W v s S X t G) X
    (thenm (PullbackChiInverseArrowAgreement.W v s S X t G) (PullbackChiInverseArrowAgreement.E G) X
      (PullbackChiInverseArrowAgreement.target_amended v s S X t G) (PullbackChiInverseArrowAgreement.p G))
    (PullbackChiInverseArrowAgreement.yS v s S X t G) (PullbackChiInverseArrowAgreement.right_square v s S X t G) = square_at z.
Proof.
  unfold square_at, PullbackArrowFromLegs.reverse, PullbackArrowFromLegs.square,
    PullbackArrowFromLegs.left, PullbackArrowFromLegs.right, fE, fS.
  unfold PullbackChiInverseArrowAgreement.right_square, PullbackChiInverseRightNormalization.path_target.
  reflexivity.
Qed.

Local Lemma inverse_agreement_shape :
  pullback_chi_inverse_arrow_agreement_type v s S X t G =
    PullbackLiftCylinderAgreement.arrow_agrees v s W E S X
      (fE ha) (fE z) (fS ha) (fS z) total_arrow k p t (square_at ha) (square_at z).
Proof.
  unfold pullback_chi_inverse_arrow_agreement_type.
  rewrite source_square_shape, target_square_shape.
  reflexivity.
Qed.

Definition pullback_chi_inverse_arrow_projection first :=
  pullback_arrow_projection v s W E S X p t ha z total_arrow k same first.
Definition pullback_chi_inverse_arrow_projection_type first :=
  pullback_arrow_projection_type v s W E S X p t ha z total_arrow k same first.

Local Opaque thenm pull_sg PullbackLiftCylinderAgreement.arrow_agrees.

Local Theorem inverse_with_projections_typed Σ Γ :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ S star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ t (mapT S X)) ->
  Forall (derivable Σ) (families_ok Γ [Fibration X v s G]) ->
  derivable Σ (j_tm Γ pullback_chi_inverse
    (mapT (gen (pulled_chi_right v s S X t G) 0) (gen (pulled_chi_left v s S X t G) 0))) /\
  (forall first, derivable Σ (j_tm Γ (pullback_chi_inverse_arrow_projection first)
    (pullback_chi_inverse_arrow_projection_type first))).
Proof.
  intros checked St Xt tt family.
  pose proof (fun i => fibration_part_typed Σ Γ X v s G i family) as field.
  pose proof (field 0 ltac:(cbv; lia)) as Et.
  pose proof (field 1 ltac:(cbv; lia)) as pt.
  destruct (pullback_chi_right_fields_typed v s S X t G Σ Γ checked St Xt tt family)
    as (Wt & ht & zt & _ & kt & _).
  destruct (ordinary_family_pullback_lift_targets_typed Σ Γ v s S X t G checked Xt St tt family)
    as (Ut & _ & atype & _ & _).
  destruct (Logic.proj1 (maps_formation_iff Σ Γ [W] V)
    (Logic.proj2 (term_presupposition _ _ _ _ checked ht))) as (_ & Vt & _).
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Vt Ut ht atype) as ha_t.
  pose proof (pullback_chi_inverse_E_arrow_typed v s S X t G Σ Γ checked St Xt tt family) as total_t.
  pose proof (pullback_chi_inverse_arrow_agreement_typed v s S X t G Σ Γ checked St Xt tt family) as same_t.
  rewrite inverse_agreement_shape in same_t.
  change (derivable Σ (j_tm Γ k (arrv v s W S (fS ha) (fS z)))) in kt.
  change (derivable Σ (j_tm Γ total_arrow (arrv v s W E (fE ha) (fE z)))) in total_t.
  split.
  - destruct (pullback_arrow_from_legs_typed v s W E S X p t ha z total_arrow k same Σ Γ
      checked Wt Et St Xt pt tt ha_t zt total_t kt same_t) as [arrow_t _].
    exact (chi_into_left_typed Σ Γ v s U V a W h z pullback_chi_inverse_arrow checked Ut Vt atype Wt ht zt arrow_t).
  - intro first.
    exact (pullback_arrow_projection_typed v s W E S X p t ha z total_arrow k same Σ Γ first
      checked Wt Et St Xt pt tt ha_t zt total_t kt same_t).
Qed.

Theorem pullback_chi_inverse_typed Σ Γ :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ S star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ t (mapT S X)) ->
  Forall (derivable Σ) (families_ok Γ [Fibration X v s G]) ->
  derivable Σ (j_tm Γ pullback_chi_inverse
    (mapT (gen (pulled_chi_right v s S X t G) 0) (gen (pulled_chi_left v s S X t G) 0))).
Proof.
  intros checked St Xt tt family.
  exact (Logic.proj1 (inverse_with_projections_typed Σ Γ checked St Xt tt family)).
Qed.

Theorem pullback_chi_inverse_arrow_projection_typed Σ Γ first :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ S star) ->
  derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ t (mapT S X)) ->
  Forall (derivable Σ) (families_ok Γ [Fibration X v s G]) ->
  derivable Σ (j_tm Γ (pullback_chi_inverse_arrow_projection first) (pullback_chi_inverse_arrow_projection_type first)).
Proof.
  intros checked St Xt tt family.
  exact (Logic.proj2 (inverse_with_projections_typed Σ Γ checked St Xt tt family) first).
Qed.
End Lift.
