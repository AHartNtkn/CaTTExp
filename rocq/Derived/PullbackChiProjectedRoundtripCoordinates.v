(* The coordinates of the reassociated projected roundtrips are the original return paths. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CanonicalCylinderEndpointCancellation RoundtripReadback ContractionReflexivityTyping
  LastRelativeMapEquationSyntax Presupposition ProductProjectionTyping PullbackEndpointProjectionPasting
  ResidualFormation ResultTypeFormation.
From CaTTExp.Derived Require Import BaseRoundtripCoordinatePasting ChiBaseTriangleProjection ChiPostMapTriple
  PullbackChiForwardProjectedCoordinates PullbackChiForwardSquare PullbackChiRightProjectedInverseCoordinate
  PullbackChiRightProjectedRoundtrip RelativeMapPathEquations.
Module Inv := PullbackChiRightProjectedInverseCoordinate.
Module Rt := PullbackChiRightProjectedRoundtrip.
Module Fwd := PullbackChiForwardProjectedCoordinates.
Local Opaque thenm glue postc pre pull_sg Lsg Rsg.
Section Coordinates.
Context (v : sign) (s : side) (S X t : tm) (G : list tm) (first : bool).
Local Definition W := Inv.W v s S X t G.
Local Definition J := Inv.J v s S X t G.
Local Definition R := Inv.R v s S X t G.
Local Definition C := Inv.C v s S X t G first.
Local Definition p := Inv.p v s S X t G first.
Local Definition i := Inv.i v s S X t G.
Local Definition f := Rt.fwd v s S X t G.
Local Definition r := Inv.right v s S X t G.
Local Definition l := Inv.rp v s S X t G.
Local Definition z := Inv.z v s S X t G first.
Local Definition y := Inv.y v s S X t G first.
Local Definition beta_r := Inv.beta_r v s S X t G first.
Local Definition beta_l := Inv.beta_p v s S X t G first.
Local Definition beta_i := Inv.beta_i v s S X t G first.
Local Definition beta_f := Fwd.fx v s S X t G first.
Local Definition isq := Inv.route v s S X t G.
Local Definition fsq := pullback_chi_forward_square v s S X t G.
Local Definition i_coord := pullback_chi_right_projected_inverse_coordinate v s S X t G first.
Local Definition f_coord := pullback_chi_forward_projected_coordinate v s S X t G first.
Local Definition ip :=
  relative_final_path_comparison W J R C i p r l z y beta_r beta_l isq beta_i i_coord.
Local Definition fp :=
  relative_final_path_comparison J W R C f p l r y z beta_l beta_r fsq beta_f f_coord.

Definition pullback_chi_projected_roundtrip_coordinate (forward : bool) :=
  if forward then
    base_roundtrip_coordinate J W J R C f i l r l p y z y fsq isq beta_f beta_i beta_l beta_l beta_r fp ip
  else
    base_roundtrip_coordinate W J W R C i f r l r p z y z isq fsq beta_i beta_f beta_r beta_r beta_l ip fp.
Definition pullback_chi_projected_roundtrip_coordinate_type (forward : bool) :=
  if forward then
    base_roundtrip_coordinate_type J W J R C f i l r l p y z y fsq isq beta_f beta_i beta_l beta_l
  else
    base_roundtrip_coordinate_type W J W R C i f r l r p z y z isq fsq beta_i beta_f beta_r beta_r.

Local Lemma forward_coordinate_shape :
  pullback_chi_forward_projected_coordinate_type v s S X t G first =
  relative_map_equation_naturality_type J W R C f p l r y z beta_l beta_r fsq beta_f.
Proof.
  unfold C, p, z, y, beta_l, beta_r.
  unfold Inv.C, Inv.p, Inv.z, Inv.y, Inv.beta_p, Inv.beta_r, Inv.beta_l, Inv.beta_h.
  unfold beta_f, pullback_chi_forward_projected_coordinate_type, RelativeCoordinateSquare.relative_coordinate_square_type,
    map_path_projection_type, relative_map_equation_naturality_type, relative_map_equation_left.
  destruct first.
  - reflexivity.
  - reflexivity.
Qed.

Theorem pullback_chi_projected_roundtrip_coordinate_typed Σ Γ forward :
  definitions_ok Σ -> derivable Σ (j_tm Γ S star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ t (mapT S X)) ->
  Forall (derivable Σ) (families_ok Γ [Fibration X v s G]) ->
  derivable Σ (j_tm Γ (pullback_chi_projected_roundtrip_coordinate forward) (pullback_chi_projected_roundtrip_coordinate_type forward)).
Proof.
  intros registry St Xt tt family.
  pose proof (pullback_chi_right_projected_inverse_coordinate_typed v s S X t G first Σ Γ registry St Xt tt family) as ict.
  pose proof (pullback_chi_forward_projected_coordinate_typed v s S X t G first Σ Γ registry St Xt tt family) as fct.
  rewrite forward_coordinate_shape in fct.
  destruct (PullbackChiInverseTriangleCoordinates.inverse_triangle_coordinate_data_typed v s S X t G first Σ Γ registry St Xt tt family)
    as (Wt & _ & Rt_ & Ct & _ & _ & rt & pt & _ & zt & _ & _ & beta_rt).
  pose proof (PullbackChiInverse.pullback_chi_inverse_typed v s S X t G Σ Γ registry St Xt tt family) as it.
  pose proof (PullbackChiLeftProjection.pulled_chi_forward_typed Σ Γ v s S X t G registry St Xt tt family) as ft.
  destruct (Logic.proj1 (maps_formation_iff Σ Γ [W] J)
    (Logic.proj2 (term_presupposition _ _ _ _ registry it))) as (_ & Jt & _).
  pose proof (pullback_chi_forward_square_typed v s S X t G Σ Γ registry St Xt tt family) as fsqt.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry fsqt)) as fsq_type.
  apply typed_cell_endpoints in fsq_type as [_ lt].
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry fct)) as fct_type.
  destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ fct_type) as (_ & left_path & right_path & _).
  destruct (CanonicalCylinderEndpointCancellation.chain_inputs_typed Σ Γ J C
    (thenm J R C (thenm J W R f r) p) (thenm J R C l p) y
    (PullbackEndpointProjectionPasting.post_path J R C p (thenm J W R f r) l fsq) beta_l left_path) as [_ beta_lt].
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry beta_lt)) as beta_l_type.
  apply typed_cell_endpoints in beta_l_type as [_ yt].
  destruct (ChiPostMapTriple.triple_inputs Σ Γ false J C
    (thenm J R C (thenm J W R f r) p) (thenm J W C f (thenm W R C r p)) (thenm J W C f z) y
    _ _ beta_f right_path) as (_ & _ & _ & _ & _ & _ & beta_ft).
  destruct (Inv.Point.pullback_chi_inverse_point_total_endpoint_data_typed v s S X t G first Σ Γ registry St Xt tt family)
    as [_ beta_it].
  pose proof (pullback_chi_right_projected_roundtrip_typed v s S X t G Σ Γ registry St Xt tt family) as ret.
  destruct (CanonicalCylinderEndpointCancellation.chain_inputs_typed Σ Γ W R
    (thenm W W R (thenm W J W i f) r) (thenm W J R i l) r _ isq ret) as [_ isqt].
  pose proof (relative_final_path_comparison_typed Σ Γ W J R C i p r l z y beta_r beta_l isq beta_i i_coord
    registry Wt Jt Rt_ Ct it pt lt zt yt beta_lt beta_it ict) as ipt.
  pose proof (relative_final_path_comparison_typed Σ Γ J W R C f p l r y z beta_l beta_r fsq beta_f f_coord
    registry Jt Wt Rt_ Ct ft pt rt yt zt beta_rt beta_ft fct) as fpt.
  destruct forward.
  - exact (base_roundtrip_coordinate_typed Σ Γ J W J R C f i l r l p y z y fsq isq beta_f beta_i beta_l beta_l beta_r fp ip
      Jt Wt Jt Rt_ Ct ft it lt rt lt pt yt zt yt fsqt isqt beta_ft beta_it beta_lt beta_lt beta_rt fpt ipt).
  - exact (base_roundtrip_coordinate_typed Σ Γ W J W R C i f r l r p z y z isq fsq beta_i beta_f beta_r beta_r beta_l ip fp
      Wt Jt Wt Rt_ Ct it ft rt lt rt pt zt yt zt isqt fsqt beta_it beta_ft beta_rt beta_rt beta_lt ipt fpt).
Qed.
End Coordinates.
