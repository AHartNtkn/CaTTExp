(* The total arrow of the reconstructed inverse cone, at the actual pullback endpoints. *)
From Stdlib Require Import Lia.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import DirectedEndpointSpanReturn PullbackChiPrefixProjection FamilyPullbackCommaTyping FibrationPremiseTyping PullbackFormation CanonicalCylinderPostcomposition CylinderEvaluationPostcomposition
  FibrationUnaryWhiskering Presupposition ProductProjectionTyping ResidualFormation ResultTypeFormation
  PullbackLiftTotalArrow SelfPullSupportingCoherences SphereBridgeTyping UnaryArrowTransport UnaryMapEquations.
From CaTTExp.Derived Require Import ChiCommaReturn FibrationCommaTyping PullbackChiInverseTotal PullbackChiInverseTriangleCoordinates PullbackChiRightProjection.
From CaTTExp.Derived Require Import ChiCommaProjectionTerm FamilyChiReverseSecondProjection.
Import ListNotations.

Local Opaque thenm postc pre glue reverse_map_equality.
Section Arrow.
Context (v : sign) (s : side) (S X t : tm) (G : list tm).
Local Definition W := PullbackChiRightProjection.W v s S X t G.
Local Definition V := PullbackChiRightProjection.V v s S X t G.
Local Definition E := part_of G 0.
Local Definition U := PullbackChiRightProjection.U S X t G.
Local Definition e := PullbackChiRightProjection.e S X t G.
Local Definition J_sig := PullbackChiInverseTotal.J_sig v s S X t G.
Local Definition J := gen J_sig 0.
Local Definition h := PullbackChiRightProjection.h v s S X t G.
Local Definition zE := PullbackChiRightProjection.zE v s S X t G.
Local Definition alpha := PullbackChiRightProjection.aE v s S X t G.
Local Definition ha := PullbackChiRightProjection.ha v s S X t G.
Local Definition haE := thenm W U E ha e.
Local Definition inv := pullback_chi_inverse_total v s S X t G.
Local Definition old_start := thenm W J E inv (thenm J V E (gen J_sig 1) alpha).
Local Definition old_target := thenm W J E inv (gen J_sig 2).
Local Definition flat_start := thenm W V E (thenm W J V inv (gen J_sig 1)) alpha.
Local Definition expected := thenm W V E h alpha.
Local Definition actual_change := PullbackChiRightProjection.lift_change v s S X t G.
Local Definition comma_path := pullback_chi_inverse_triangle_coordinate v s S X t G true.
Local Definition total_path := pullback_chi_inverse_triangle_coordinate v s S X t G false.
Local Definition posted_comma :=
  term (postc (Cel (Hm W V (thenm W J V inv (gen J_sig 1)) h) comma_path) E alpha).
Local Definition source_to_flat := unary_map_span W E expected haE flat_start actual_change
  (reverse_map_equality W E flat_start expected posted_comma).
Local Definition source_path := cylinder_endpoint_chain W E haE flat_start old_start source_to_flat
  (assoc3 W J V E inv (gen J_sig 1) alpha).
Local Definition target_path := reverse_map_equality W E old_target zE total_path.

Local Definition prearrow :=
  pre_lift_cell v s W J E inv (thenm J V E (gen J_sig 1) alpha) (gen J_sig 2) (gen J_sig 3).
Definition pullback_chi_inverse_E_arrow :=
  PullbackLiftTotalArrow.move_lift_leg v s W E old_start old_target haE zE source_path target_path prearrow.
Definition pullback_chi_inverse_total_rebased_arrow :=
  PullbackLiftTotalArrow.move_lift_leg v s W E haE zE expected zE actual_change (reflT (mapT W E) zE)
    pullback_chi_inverse_E_arrow.
Local Definition directed_readback :=
  directed_endpoint_span_return v s W E expected haE flat_start old_start zE old_target
    actual_change (reverse_map_equality W E flat_start expected posted_comma)
    (assoc3 W J V E inv (gen J_sig 1) alpha) target_path prearrow.
Definition pullback_chi_inverse_total_readback :=
  chi_comma_cone_to_map v s V E alpha W h zE pullback_chi_inverse_total_rebased_arrow inv comma_path total_path
    directed_readback.

Definition pullback_chi_inverse_total_readback_first :=
  chi_comma_first_projection v s V E alpha W h zE pullback_chi_inverse_total_rebased_arrow inv comma_path total_path
    directed_readback.

Definition pullback_chi_inverse_total_readback_first_type :=
  ChiCommaProjectionReadout.comma_first_projection_type v s V E alpha W h zE
    pullback_chi_inverse_total_rebased_arrow inv comma_path total_path directed_readback.

Definition pullback_chi_inverse_total_readback_second :=
  chi_comma_second_projection v s V E alpha W h zE pullback_chi_inverse_total_rebased_arrow inv comma_path total_path
    directed_readback.

Definition pullback_chi_inverse_total_readback_second_type :=
  ChiCommaProjectionReadout.comma_second_projection_type v s V E alpha W h zE
    pullback_chi_inverse_total_rebased_arrow inv comma_path total_path directed_readback.

Local Theorem inverse_arrow_and_readback_typed Σ Γ :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ S star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ t (mapT S X)) ->
  Forall (derivable Σ) (families_ok Γ [Fibration X v s G]) ->
  derivable Σ (j_tm Γ pullback_chi_inverse_E_arrow (arrv v s W E haE zE)) /\
  derivable Σ (j_tm Γ pullback_chi_inverse_total_readback
    (eqm W J (lft J_sig [pullback_chi_inverse_total_rebased_arrow; zE; h; W] 0) inv)) /\
  (derivable Σ (j_tm Γ pullback_chi_inverse_total_readback_first pullback_chi_inverse_total_readback_first_type) /\
   derivable Σ (j_tm Γ pullback_chi_inverse_total_readback_second pullback_chi_inverse_total_readback_second_type)).
Proof.
  intros checked St Xt tt family.
  pose proof (pullback_chi_inverse_total_typed v s S X t G Σ Γ checked St Xt tt family) as ivt.
  pose proof (pullback_chi_inverse_triangle_coordinate_typed v s S X t G true Σ Γ checked St Xt tt family) as comma_t.
  pose proof (pullback_chi_inverse_triangle_coordinate_typed v s S X t G false Σ Γ checked St Xt tt family) as total_t.
  change (derivable Σ (j_tm Γ inv (mapT W J))) in ivt.
  destruct (Logic.proj1 (maps_formation_iff Σ Γ [W] J)
    (Logic.proj2 (term_presupposition _ _ _ _ checked ivt))) as (_ & Jt & Ws).
  pose proof (Forall_inv Ws) as Wt.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked comma_t)) as comma_type.
  apply typed_cell_endpoints in comma_type as [flat_coordinate_type ht].
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked total_t)) as total_type.
  apply typed_cell_endpoints in total_type as [old_target_type zEt].
  destruct (Logic.proj1 (maps_formation_iff Σ Γ [W] V)
    (Logic.proj2 (term_presupposition _ _ _ _ checked ht))) as (_ & Vt & _).
  destruct (Logic.proj1 (maps_formation_iff Σ Γ [W] E)
    (Logic.proj2 (term_presupposition _ _ _ _ checked zEt))) as (_ & Et & _).
  pose proof (fun i => fibration_part_typed Σ Γ X v s G i family) as field.
  pose proof (field 1 ltac:(cbv; lia)) as pt.
  pose proof (field 2 ltac:(cbv; lia)) as atype.
  destruct (ordinary_family_pullback_lift_targets_typed Σ Γ v s S X t G checked Xt St tt family)
    as (Ut & _ & pulled_alpha_type & _ & target_compare).
  destruct (family_pullback_comma_typed Σ Γ v s E S X (part_of G 1) t checked Et St Xt pt tt)
    as (_ & Tt & _ & _ & change_t & _).
  pose proof (thenm_typed _ _ _ _ _ _ _ Vt Tt Et change_t atype) as alpha_type.
  pose proof (pull_first_projection_typed Σ Γ E S X (part_of G 1) t checked Et St Xt pt tt) as et.
  pose proof (pullback_chi_source_change_typed Σ Γ W V U E h
    (PullbackChiRightProjection.a' v s S X t G) alpha e
    (PullbackChiRightProjection.target_beta v s S X t G)
    checked Wt Vt Ut Et ht pulled_alpha_type alpha_type et target_compare) as change_type.
  destruct (lax_comma_generators_typed Σ Γ v s V E alpha checked Vt Et alpha_type) as (_ & j1 & j2 & j3).
  pose proof (thenm_typed _ _ _ _ _ _ _ Jt Vt Et j1 alpha_type) as raw_start_type.
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Jt Et ivt raw_start_type) as old_start_type.
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Vt Et flat_coordinate_type alpha_type) as flat_start_type.
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Vt Et ht alpha_type) as expected_type.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked change_type)) as change_formed.
  apply typed_cell_endpoints in change_formed as [_ haE_type].
  pose proof (sphere_post_equation_typed _ _ _ _ _ _ _ _ _ checked Wt Vt Et flat_coordinate_type ht comma_t alpha_type)
    as posted_type.
  pose proof (reverse_map_equality_typed _ _ _ _ _ _ _ Wt Et flat_start_type expected_type posted_type) as posted_back.
  pose proof (unary_map_span_typed _ _ W E expected haE flat_start _ _ checked Wt Et expected_type
    haE_type flat_start_type change_type posted_back) as flat_path_type.
  pose proof (assoc3_typed _ _ _ _ _ _ _ _ _ Wt Jt Vt Et ivt j1 alpha_type) as nested_path_type.
  pose proof (cylinder_endpoint_chain_typed _ _ W E haE flat_start old_start _ _ Wt Et
    haE_type flat_start_type old_start_type flat_path_type nested_path_type) as source_type.
  pose proof (reverse_map_equality_typed _ _ _ _ _ _ _ Wt Et old_target_type zEt total_t) as target_type.
  pose proof (pre_lift_cell_typed Σ Γ v s W J E inv (thenm J V E (gen J_sig 1) alpha)
    (gen J_sig 2) (gen J_sig 3) checked Wt Jt Et ivt raw_start_type j2 j3) as zt.
  pose proof (PullbackLiftTotalArrow.move_lift_leg_typed Σ Γ v s W E old_start old_target haE zE
    source_path target_path prearrow Wt Et old_start_type old_target_type haE_type zEt source_type target_type zt) as arrow_t.
  split; [exact arrow_t|].
  pose proof (unary_map_refl_typed Σ Γ W E zE Wt Et zEt) as keep_target.
  pose proof (PullbackLiftTotalArrow.move_lift_leg_typed Σ Γ v s W E haE zE expected zE actual_change _ _
    Wt Et haE_type zEt expected_type zEt change_type keep_target arrow_t) as rebased_t.
  pose proof (directed_endpoint_span_return_typed Σ Γ v s W E expected haE flat_start old_start zE old_target
    actual_change _ _ target_path prearrow Wt Et expected_type haE_type flat_start_type old_start_type zEt old_target_type
    change_type posted_back nested_path_type target_type zt) as reading.
  split.
  - exact (chi_comma_cone_to_map_typed v s V E alpha W h zE pullback_chi_inverse_total_rebased_arrow inv comma_path total_path
    _ Σ Γ checked Vt Et alpha_type Wt ht zEt rebased_t ivt comma_t total_t reading).
  - exact (FamilyChiReverseSecondProjection.chi_comma_projections_typed v s V E alpha W h zE pullback_chi_inverse_total_rebased_arrow inv comma_path total_path
      directed_readback Σ Γ checked Vt Et alpha_type Wt ht zEt rebased_t ivt comma_t total_t reading).
Qed.

Theorem pullback_chi_inverse_E_arrow_typed Σ Γ :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ S star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ t (mapT S X)) ->
  Forall (derivable Σ) (families_ok Γ [Fibration X v s G]) ->
  derivable Σ (j_tm Γ pullback_chi_inverse_E_arrow (arrv v s W E haE zE)).
Proof.
  intros checked St Xt tt family.
  exact (Logic.proj1 (inverse_arrow_and_readback_typed Σ Γ checked St Xt tt family)).
Qed.

Theorem pullback_chi_inverse_total_readback_typed Σ Γ :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ S star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ t (mapT S X)) ->
  Forall (derivable Σ) (families_ok Γ [Fibration X v s G]) ->
  derivable Σ (j_tm Γ pullback_chi_inverse_total_readback
    (eqm W J (lft J_sig [pullback_chi_inverse_total_rebased_arrow; zE; h; W] 0) inv)).
Proof.
  intros checked St Xt tt family.
  exact (Logic.proj1 (Logic.proj2 (inverse_arrow_and_readback_typed Σ Γ checked St Xt tt family))).
Qed.
Theorem pullback_chi_inverse_total_readback_first_typed Σ Γ :
  definitions_ok Σ -> derivable Σ (j_tm Γ S star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ t (mapT S X)) ->
  Forall (derivable Σ) (families_ok Γ [Fibration X v s G]) ->
  derivable Σ (j_tm Γ pullback_chi_inverse_total_readback_first pullback_chi_inverse_total_readback_first_type).
Proof.
  intros checked St Xt tt family.
  exact (Logic.proj1 (Logic.proj2 (Logic.proj2 (inverse_arrow_and_readback_typed Σ Γ checked St Xt tt family)))).
Qed.
Theorem pullback_chi_inverse_total_readback_second_typed Σ Γ :
  definitions_ok Σ -> derivable Σ (j_tm Γ S star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ t (mapT S X)) ->
  Forall (derivable Σ) (families_ok Γ [Fibration X v s G]) ->
  derivable Σ (j_tm Γ pullback_chi_inverse_total_readback_second pullback_chi_inverse_total_readback_second_type).
Proof.
  intros checked St Xt tt family.
  exact (Logic.proj2 (Logic.proj2 (Logic.proj2 (inverse_arrow_and_readback_typed Σ Γ checked St Xt tt family)))).
Qed.
End Arrow.
