(* The inverse part of the actual projected right roundtrip on either coordinate. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ContractionReflexivityTyping FibrationCommaFormation LastRelativeMapEquationSyntax UnaryArrowTransport LiftCarrierFormation
  JudgmentPresentations Presupposition ProductProjectionTyping PullbackChiFrame
  ResidualFormation ResultTypeFormation.
From CaTTExp.Derived Require Import ChiBaseTriangleProjection ProjectedInverseCoordinatePasting
  ChiForwardNaturality ChiLeftConeProjection ChiLeftProjectionCoordinates FibrationCommaTyping PullbackChiInverse PullbackChiLeftProjection
  PullbackChiInverseLeftProjection PullbackChiInversePointTotalEndpoint PullbackChiInverseProjectedCoordinates
  PullbackChiInverseTotalTriangle PullbackChiInverseTriangleCoordinates PullbackChiRightProjectedRoundtrip.
Import ListNotations.
Module Rt := PullbackChiRightProjectedRoundtrip.
Module Tr := PullbackChiInverseTriangleCoordinates.
Module Point := PullbackChiInversePointTotalEndpoint.
Module Inv := PullbackChiInverseLeftProjection.
Local Opaque thenm glue postc pre wh reverse_map_equality assoc3.
Section Inverse.
Context (v : sign) (s : side) (S X t : tm) (G : list tm) (first : bool).
Local Definition W := Rt.A v s S X t G.
Local Definition J := Rt.B v s S X t G.
Local Definition D := Rt.D v s S X t G.
Local Definition R := Rt.C v s S X t G.
Local Definition C := Tr.C v s S X t G first.
Local Definition i := Rt.inv v s S X t G.
Local Definition l := Rt.pi_L v s S X t G.
Local Definition chi := Rt.fwd_E v s S X t G.
Local Definition p := Tr.piR v s S X t G first.
Local Definition q := Tr.piL v s S X t G first.
Local Definition n := Rt.inv_E v s S X t G.
Local Definition right := Rt.pi_R v s S X t G.
Local Definition y := Point.coord S X t G first J (gen (Inv.L v s S X t G) 1) (gen (Inv.L v s S X t G) 2).
Local Definition z := Tr.intended v s S X t G first.
Local Definition sq := pullback_chi_inverse_left_square v s S X t G.
Local Definition tr := pullback_chi_inverse_total_triangle v s S X t G.
Local Definition beta_l := Point.beta v s S X t G first J (gen (Inv.L v s S X t G) 1)
  (gen (Inv.L v s S X t G) 2) (gen (Inv.L v s S X t G) 3).
Local Definition beta_h := Tr.betaL v s S X t G first.
Local Definition beta_r := Tr.betaR v s S X t G first.
Local Definition beta_i := Point.posted_beta v s S X t G first.
Local Definition rp := Rt.projected_fwd v s S X t G.
Local Definition route := Rt.first v s S X t G.
Local Definition beta_p := ProjectedInverseCoordinatePasting.edge J D R C l chi p q y beta_l beta_h.

Definition pullback_chi_right_projected_inverse_coordinate :=
  projected_inverse_coordinate_pasting W J D R C i l chi p q n right y z sq tr beta_l beta_h beta_r beta_i
    (pullback_chi_inverse_projected_coordinate v s S X t G first).
Definition pullback_chi_right_projected_inverse_coordinate_type :=
  relative_map_equation_naturality_type W J R C i p right rp z y beta_r beta_p route beta_i.

Theorem pullback_chi_right_projected_inverse_coordinate_typed Σ Γ :
  definitions_ok Σ -> derivable Σ (j_tm Γ S star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ t (mapT S X)) ->
  Forall (derivable Σ) (families_ok Γ [Fibration X v s G]) ->
  derivable Σ (j_tm Γ pullback_chi_right_projected_inverse_coordinate pullback_chi_right_projected_inverse_coordinate_type).
Proof.
  intros registry St Xt tt family.
  destruct (Tr.inverse_triangle_coordinate_data_typed v s S X t G first Σ Γ registry St Xt tt family)
    as (Wt & Dt & Rt_ & Ct & nt & ht & rt & pt & qt & zt & trt & bht & brt).
  pose proof (PullbackChiInverse.pullback_chi_inverse_typed v s S X t G Σ Γ registry St Xt tt family) as it.
  pose proof (PullbackChiLeftProjection.pullback_chi_left_projection_typed v s S X t G Σ Γ registry St Xt tt family) as lt.
  destruct (Logic.proj1 (maps_formation_iff Σ Γ [W] J)
    (Logic.proj2 (term_presupposition _ _ _ _ registry it))) as (_ & Jt & _).
  pose proof (pullback_chi_inverse_left_square_typed v s S X t G Σ Γ registry St Xt tt family) as sqt.
  pose proof (pullback_chi_inverse_projected_coordinate_typed v s S X t G first Σ Γ registry St Xt tt family) as cmp.
  destruct (pullback_chi_left_projection_frame_typed v s S X t G Σ Γ registry St Xt tt family)
    as (Ut & Et & Vt & ft & gt & et & cmt).
  destruct (lax_comma_generators_typed Σ Γ v s (Inv.V v s S X t G) (Inv.U S X t G) (Inv.f v s S X t G)
    registry Vt Ut ft) as (_ & a1t & a2t & a3t).
  pose proof (thenm_typed _ _ _ _ _ _ _ Jt Ut Et a2t et) as a2Et.
  set (L := Inv.L v s S X t G).
  set (m := pullback_chi_left_cone_arrow v s (Inv.U S X t G) (Inv.E G) (Inv.V v s S X t G)
    (Inv.f v s S X t G) (Inv.g v s S X t G) (Inv.e S X t G) (Inv.cmp v s S X t G)
    J (gen L 1) (gen L 2) (gen L 3)).
  assert (lt_row : derivable Σ (j_tm Γ l (mapT J D))) by exact lt.
  change (derivable Σ (j_tm Γ (lft (Inv.M v s S X t G)
    [m;thenm J (Inv.U S X t G) (Inv.E G) (gen L 2) (Inv.e S X t G);gen L 1;J] 0) (mapT J D))) in lt_row.
  apply term_derivation_iff in lt_row as (ps & rule & proofs).
  destruct (lift_rule_inputs _ _ _ _ _ _ _ rule proofs) as (_ & _ & _ & args).
  destruct (ChiForwardNaturality.read_left_cone Σ Γ v s (Inv.E G) (Inv.V v s S X t G) (Inv.g v s S X t G)
    J (gen L 1) (thenm J (Inv.U S X t G) (Inv.E G) (gen L 2) (Inv.e S X t G)) m args) as (_ & _ & _ & mt).
  destruct (fibration_comma_lift_typed Σ Γ v s (Inv.V v s S X t G) (Inv.E G) (Inv.g v s S X t G)
    J (gen L 1) (thenm J (Inv.U S X t G) (Inv.E G) (gen L 2) (Inv.e S X t G)) m
    registry Vt Et gt Jt a1t a2Et mt) as (_ & beta_lt1 & beta_lt2).
  assert (blt : derivable Σ (j_tm Γ beta_l (eqm J C (thenm J D C l q) y))).
  { unfold beta_l, q, C, y, Tr.piL, Tr.C, Tr.j, Point.coord, Point.beta.
    destruct first; [exact beta_lt1 | exact beta_lt2]. }
  destruct (Point.pullback_chi_inverse_point_total_endpoint_data_typed v s S X t G first Σ Γ registry St Xt tt family)
    as [_ bit].
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry blt)) as beta_l_type.
  apply typed_cell_endpoints in beta_l_type as [_ yt].
  pose proof (projected_inverse_coordinate_pasting_typed W J D R C i l chi p q n right y z sq tr beta_l beta_h beta_r beta_i
    (pullback_chi_inverse_projected_coordinate v s S X t G first) Σ Γ
    registry Wt Jt Dt Rt_ Ct it lt ht pt qt nt rt yt zt sqt trt blt bht brt bit cmp) as done.
  exact done.
Qed.
End Inverse.
