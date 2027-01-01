(* Normalize the base arrow of the inverse comparison at the pullback square. *)
From Stdlib Require Import Lia.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CylinderEvaluationPostcomposition DirectedFourEndpointRegrouping FibrationUnaryWhiskering PullbackChiFrame
  FamilyPullbackCommaTyping FibrationPremiseTyping LiftCarrierFormation Presupposition PullbackChiPrefixProjection
  ProductProjectionTyping PullbackFormation PullbackLiftTotalArrow PullbackSquareAt ResidualFormation ResultTypeFormation
  SelfPullSupportingCoherences SphereBridgeTyping TermFormation UnaryArrowTransport UnaryMapEquations.
From CaTTExp.Derived Require Import ChiForwardNaturality FibrationCommaTyping ChiRightBaseCoordinate LeftConeArrowAtMap PullbackChiInverseBaseTriangle
  PullbackChiRightProjection.
Import PrefixedLeftConeArrow ListNotations.

Local Opaque thenm PullbackLiftTotalArrow.move_lift_leg postc glue assoc3 reverse_map_equality.
Section RightNormalization.
Context (v : sign) (s : side) (S X t : tm) (G : list tm).
Local Definition E := part_of G 0.
Local Definition p := part_of G 1.
Local Definition P := pull_sg E S X p t.
Local Definition U := gen P 0.
Local Definition e := gen P 1.
Local Definition q := gen P 2.
Local Definition V := PullbackChiRightProjection.V v s S X t G.
Local Definition W := PullbackChiRightProjection.W v s S X t G.
Local Definition h := PullbackChiRightProjection.h v s S X t G.
Local Definition z := PullbackChiRightProjection.z v s S X t G.
Local Definition aE := PullbackChiRightProjection.aE v s S X t G.
Local Definition zE := thenm W U E z e.
Local Definition ha := PullbackChiRightProjection.ha v s S X t G.
Local Definition haE := PullbackChiRightProjection.haE v s S X t G.
Local Definition move := PullbackLiftTotalArrow.move_lift_leg v s W X.
Local Definition k := PullbackChiRightProjection.k v s S X t G.
Local Definition as_S x := thenm W U S x q.
Local Definition as_E x := thenm W U E x e.
Local Definition to_X x := thenm W E X x p.
Local Definition old_base x := thenm W S X (as_S x) t.
Local Definition a0 := old_base ha.
Local Definition b0 := old_base z.
Local Definition a1 := to_X (as_E ha).
Local Definition b1 := to_X zE.
Local Definition a2 := to_X haE.
Local Definition b2 := b1.
Local Definition a3 := thenm W V X h (thenm V E X aE p).
Local Definition b3 := b1.
Local Definition path_source := pullback_square_at W U E S X ha e q p t (gen P 3).
Local Definition path_target := pullback_square_at W U E S X z e q p t (gen P 3).
Local Definition p2 :=
  term (postc (Cel (Hm W E haE (as_E ha)) (PullbackChiRightProjection.lift_change v s S X t G)) X p).
Local Definition q2 := term (postc (Cel (Hm W E zE zE) (reflT (mapT W E) zE)) X p).
Local Definition p3 := reverse_map_equality W X a2 a3 (assoc3 W V E X h aE p).
Local Definition q3 := reflT (mapT W X) b3.

Local Definition B_sig := PullbackChiInverseBaseTriangle.B_sig v s S X t G.
Local Definition B := gen B_sig 0.
Local Definition face := thenm B V X (gen B_sig 1) (thenm V E X aE p).
Local Definition prefix := PullbackChiInverseBaseTriangle.prefixed v s S X t G.
Local Definition a4 := thenm W B X prefix face.
Local Definition b4 := thenm W B X prefix (gen B_sig 2).
Local Definition right_a := PullbackChiInverseBaseTriangle.right_a v s S X t G.
Local Definition triangle := pullback_chi_inverse_base_triangle v s S X t G.
Local Definition p4 :=
  LeftConeArrowAtMap.f_left v s X V (thenm V E X aE p) W h b3 right_a prefix triangle.
Local Definition q4 :=
  LeftConeArrowAtMap.f_right v s X V (thenm V E X aE p) W h b3 right_a prefix triangle.
Local Definition kX := post_lift_cell v s W S X (as_S ha) (as_S z) k t.
Local Definition aL := PullbackChiInverseBaseTriangle.left_a v s S X t G.
Local Definition zL := PullbackChiInverseBaseTriangle.left_z v s S X t G.
Local Definition J := PullbackChiInverseBaseTriangle.J v s S X t G.
Local Definition l := PullbackChiInverseBaseTriangle.L v s S X t G.
Local Definition inv := PullbackChiInverseBaseTriangle.inv v s S X t G.

Definition pullback_chi_inverse_right_normalization :=
  directed_four_endpoint_regrouping v s W X a0 a1 a2 a3 a4 b0 b1 b2 b3 b4
    path_source path_target p2 q2 p3 q3 p4 q4 kX.

Definition pullback_chi_inverse_right_shared_arrow :=
  DirectedFourEndpointRegrouping.target v s W X a0 a1 a2 a3 a4 b0 b1 b2 b3 b4
    path_source path_target p2 q2 p3 q3 p4 q4 kX.

Definition pullback_chi_inverse_right_normalization_type :=
  eqT (arrv v s W X a4 b4)
    (compared_left_cone_arrow v s X V (thenm V E X aE p) J W inv (gen l 1) zL aL h b3 right_a triangle)
    pullback_chi_inverse_right_shared_arrow.

Local Lemma normalization_shape :
  directed_four_endpoint_regrouping_type v s W X a0 a1 a2 a3 a4 b0 b1 b2 b3 b4
    path_source path_target p2 q2 p3 q3 p4 q4 kX = pullback_chi_inverse_right_normalization_type.
Proof.
  unfold directed_four_endpoint_regrouping_type, DirectedFourEndpointRegrouping.source,
    DirectedFourEndpointRegrouping.grouped_first, pullback_chi_inverse_right_normalization_type,
    pullback_chi_inverse_right_shared_arrow, compared_left_cone_arrow, LeftConeArrowAtMap.result,
    right_a, PullbackChiInverseBaseTriangle.right_a, right_base_arrow.
  reflexivity.
Qed.
Theorem pullback_chi_inverse_right_normalization_typed Σ Γ :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ S star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ t (mapT S X)) ->
  Forall (derivable Σ) (families_ok Γ [Fibration X v s G]) ->
  derivable Σ (j_tm Γ pullback_chi_inverse_right_normalization pullback_chi_inverse_right_normalization_type).
Proof.
  intros checked St Xt tt family.
  pose proof (fun i => fibration_part_typed Σ Γ X v s G i family) as field.
  pose proof (field 0 ltac:(cbv; lia)) as Et.
  pose proof (field 1 ltac:(cbv; lia)) as pt.
  pose proof (field 2 ltac:(cbv; lia)) as atype.
  pose proof (pull_typed Σ Γ E S X p t checked Et St Xt pt tt) as Ut.
  pose proof (pull_first_projection_typed Σ Γ E S X p t checked Et St Xt pt tt) as et.
  destruct (pull_second_projection_and_cell_typed Σ Γ E S X p t checked Et St Xt pt tt) as [qt square].
  destruct (family_pullback_comma_typed Σ Γ v s E S X p t checked Et St Xt pt tt)
    as (Vt & Tt & _ & _ & h0t & _ & _).
  destruct (ordinary_family_pullback_lift_targets_typed Σ Γ v s S X t G checked Xt St tt family)
    as (_ & _ & a't & _ & a_beta).
  pose proof (thenm_typed _ _ _ _ _ _ _ Vt Tt Et h0t atype) as aEt.
  destruct (PullbackChiRightFields.pullback_chi_right_fields_typed v s S X t G Σ Γ checked St Xt tt family)
    as (Wt & ht & zt & _ & kt & _).
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Vt Ut ht a't) as hat.
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Vt Et ht aEt) as haEt.
  pose proof (pullback_chi_source_change_typed Σ Γ W V U E h
    (PullbackChiRightProjection.a' v s S X t G) aE e (PullbackChiRightProjection.target_beta v s S X t G)
    checked Wt Vt Ut Et ht a't aEt et a_beta) as lift_path.
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Ut Et hat et) as a_e.
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Ut Et zt et) as z_e.
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Ut St hat qt) as a_s.
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Ut St zt qt) as z_s.
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt St Xt a_s tt) as a0t.
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt St Xt z_s tt) as b0t.
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Et Xt a_e pt) as a1t.
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Et Xt z_e pt) as b1t.
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Et Xt haEt pt) as a2t.
  pose proof (thenm_typed _ _ _ _ _ _ _ Vt Et Xt aEt pt) as a_base_t.
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Vt Xt ht a_base_t) as a3t.
  pose proof (pullback_square_at_typed Σ Γ W U E S X ha e q p t (gen P 3)
    checked Wt Ut Et St Xt hat et qt pt tt square) as p1t.
  pose proof (pullback_square_at_typed Σ Γ W U E S X z e q p t (gen P 3)
    checked Wt Ut Et St Xt zt et qt pt tt square) as q1t.
  pose proof (sphere_post_equation_typed _ _ _ _ _ _ _ _ _
    checked Wt Et Xt haEt a_e lift_path pt) as p2t.
  pose proof (unary_map_refl_typed _ _ _ _ _ Wt Et z_e) as target_id.
  pose proof (sphere_post_equation_typed _ _ _ _ _ _ _ _ _
    checked Wt Et Xt z_e z_e target_id pt) as q2t.
  pose proof (assoc3_typed _ _ _ _ _ _ _ _ _ Wt Vt Et Xt ht aEt pt) as source_assoc.
  pose proof (reverse_map_equality_typed _ _ _ _ _ _ _ Wt Xt a2t a3t source_assoc) as p3t.
  pose proof (unary_map_refl_typed _ _ _ _ _ Wt Xt b1t) as q3t.
  pose proof (post_lift_cell_typed _ _ v s _ _ _ _ _ _ _ checked Wt St Xt a_s z_s kt tt) as kXt.
  destruct (pullback_chi_inverse_base_triangle_typed v s S X t G Σ Γ checked St Xt tt family) as [tr _].
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked tr)) as tr_type.
  apply typed_cell_endpoints in tr_type as [prefix_t right_t].
  apply term_derivation_iff in right_t as (ps & row & premises).
  change (rule_tm Σ Γ (lft B_sig [right_a;b3;h;W] 0) = Some (ps,mapT W B)) in row.
  destruct (lift_rule_inputs _ _ _ _ _ _ _ row premises) as (_ & _ & _ & right_fields).
  destruct (read_left_cone Σ Γ v s X V (thenm V E X aE p) W h b3 right_a right_fields)
    as (_ & _ & _ & right_arrow_t).
  destruct (left_cone_arrow_at_map_with_paths_typed v s X V (thenm V E X aE p) W h b3 right_a prefix triangle
    Σ Γ checked Xt Vt a_base_t Wt ht b1t right_arrow_t prefix_t tr) as (_ & p4t & q4t).
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked p4t)) as p4_type.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked q4t)) as q4_type.
  apply typed_cell_endpoints in p4_type as [a4t _].
  apply typed_cell_endpoints in q4_type as [b4t _].
  rewrite <- normalization_shape.
  exact (directed_four_endpoint_regrouping_typed Σ Γ v s W X a0 a1 a2 a3 a4 b0 b1 b2 b3 b4
    path_source path_target p2 q2 p3 q3 p4 q4 kX
    Wt Xt a0t a1t a2t a3t a4t b0t b1t b1t b1t b4t p1t q1t p2t q2t p3t q3t p4t q4t kXt).
Qed.
End RightNormalization.
