(* Project the actual inverse square to its two canonical coordinate paths. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CanonicalCylinderEndpointCancellation ContractionReflexivityTyping
  CylinderEvaluationPostcomposition LastRelativeMapEquationSyntax Presupposition
  ProductProjectionTyping PullbackEndpointProjectionPasting ResidualFormation ResultTypeFormation.
From CaTTExp.Derived Require Import ChiLeftChangeCoordinates FibrationCommaTyping PullbackChiInverseArrow RelativeMapPathEquations
  PullbackChiInverseLeftProjection PullbackChiInversePointTotalEndpoint PullbackChiInverseTotal
  PullbackChiInverseTriangleCoordinates PullbackChiLeftProjection PullbackChiRightFields RelativeMapPathPasting.
Import ListNotations.
Module Inv := PullbackChiInverseLeftProjection.
Module Point := PullbackChiInversePointTotalEndpoint.
Local Opaque thenm postc glue pre pull_sg.
Section Coordinates.
Context (v : sign) (s : side) (S X t : tm) (G : list tm) (first : bool).
Local Definition W := Inv.W v s S X t G.
Local Definition L := gen (Inv.L v s S X t G) 0.
Local Definition B := Point.B v s S X t G.
Local Definition C := Point.C v s S X t G first.
Local Definition leg := Point.leg v s S X t G.
Local Definition pi := Point.pi v s S X t G first.
Local Definition k := Inv.inverse v s S X t G.
Local Definition x := thenm W L B k leg.
Local Definition y := Point.point v s S X t G.
Local Definition z := pullback_chi_inverse_left_readback v s S X t G.
Local Definition d := pullback_chi_inverse_total v s S X t G.
Local Definition endpoint := Point.coord S X t G first W (Inv.h v s S X t G) (Inv.z v s S X t G).
Local Definition nat := Inv.natural v s S X t G.
Local Definition change_arrow := Inv.change_arrow v s S X t G.
Local Definition back := pullback_chi_inverse_total_readback v s S X t G.
Local Definition beta_x :=
  relative_map_equation_right W L B C k pi leg endpoint
    (Point.coord S X t G first L (gen (Inv.L v s S X t G) 1) (gen (Inv.L v s S X t G) 2))
    (Point.beta v s S X t G first L (gen (Inv.L v s S X t G) 1)
      (gen (Inv.L v s S X t G) 2) (gen (Inv.L v s S X t G) 3))
    (Point.posted_beta v s S X t G first).
Local Definition beta_y := Point.beta v s S X t G first W (Inv.h v s S X t G)
  (Inv.z v s S X t G) (Inv.w v s S X t G).
Local Definition beta_z := cone_beta (Inv.M v s S X t G)
  [Inv.prescribed v s S X t G; Inv.yE v s S X t G; Inv.h v s S X t G; W] (if first then 1 else 2).
Local Definition beta_d := pullback_chi_inverse_triangle_coordinate v s S X t G first.
Local Definition c0 := Point.pullback_chi_inverse_point_total_endpoint v s S X t G first.
Local Definition c1 := Point.Change.pullback_chi_inverse_left_arrow_coordinate v s S X t G first.
Local Definition c2 := if first then pullback_chi_inverse_total_readback_first v s S X t G
  else pullback_chi_inverse_total_readback_second v s S X t G.
Local Definition prefix := pullback_chi_inverse_left_projection v s S X t G.
Local Definition prefix_coordinate :=
  map_path_projection_paste W B C pi x y z endpoint nat change_arrow beta_x beta_y beta_z c0 c1.

Definition pullback_chi_inverse_projected_coordinate :=
  map_path_projection_paste W B C pi x z d endpoint prefix back beta_x beta_z beta_d prefix_coordinate c2.
Definition pullback_chi_inverse_projected_coordinate_type :=
  map_path_projection_type W B C pi x d endpoint beta_x beta_d
    (pullback_chi_inverse_left_square v s S X t G).

Local Lemma final_edge_shape :
  (if first then pullback_chi_inverse_total_readback_first_type v s S X t G
    else pullback_chi_inverse_total_readback_second_type v s S X t G) =
  map_path_projection_type W B C pi z d endpoint beta_z beta_d back.
Proof.
  unfold W, B, C, pi, z, d, endpoint, beta_z, beta_d, back, Point.C, Point.pi, Point.coord.
  destruct first; reflexivity.
Qed.

Local Lemma middle_edge_shape :
  Point.Change.pullback_chi_inverse_left_arrow_coordinate_type v s S X t G first =
  map_path_projection_type W B C pi y z endpoint beta_y beta_z change_arrow.
Proof.
  unfold W, B, C, pi, y, z, endpoint, beta_y, beta_z, change_arrow, Point.C, Point.pi, Point.coord.
  destruct first; reflexivity.
Qed.

Local Lemma first_edge_shape :
  Point.pullback_chi_inverse_point_total_endpoint_type v s S X t G first =
  map_path_projection_type W B C pi x y endpoint beta_x beta_y nat.
Proof. reflexivity. Qed.
Theorem pullback_chi_inverse_projected_coordinate_typed Σ Γ :
  definitions_ok Σ -> derivable Σ (j_tm Γ S star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ t (mapT S X)) ->
  Forall (derivable Σ) (families_ok Γ [Fibration X v s G]) ->
  derivable Σ (j_tm Γ pullback_chi_inverse_projected_coordinate pullback_chi_inverse_projected_coordinate_type).
Proof.
  intros registry St Xt tt family.
  pose proof (Point.pullback_chi_inverse_point_total_endpoint_typed v s S X t G first Σ Γ registry St Xt tt family) as first_t.
  pose proof (Point.Change.pullback_chi_inverse_left_arrow_coordinate_typed v s S X t G first Σ Γ registry St Xt tt family) as middle_t.
  pose proof (pullback_chi_inverse_total_readback_typed v s S X t G Σ Γ registry St Xt tt family) as back_t.
  assert (last_t : derivable Σ (j_tm Γ c2 (map_path_projection_type W B C pi z d endpoint beta_z beta_d back))).
  { rewrite <- final_edge_shape; unfold c2; destruct first.
    - exact (pullback_chi_inverse_total_readback_first_typed v s S X t G Σ Γ registry St Xt tt family).
    - exact (pullback_chi_inverse_total_readback_second_typed v s S X t G Σ Γ registry St Xt tt family). }
  rewrite first_edge_shape in first_t.
  rewrite middle_edge_shape in middle_t.
  destruct (pullback_chi_left_projection_frame_typed v s S X t G Σ Γ registry St Xt tt family)
    as (_ & Et & Vt & _ & gt & _ & _).
  destruct (lax_comma_generators_typed Σ Γ v s (Inv.V v s S X t G) (Inv.E G) (Inv.g v s S X t G)
    registry Vt Et gt) as (Bt & p1t & p2t & _).
  assert (Ct : derivable Σ (j_tm Γ C star)) by (unfold C, Point.C; destruct first; assumption).
  assert (pit : derivable Σ (j_tm Γ pi (mapT B C))) by (unfold pi, C, Point.pi, Point.C; destruct first; assumption).
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry back_t)) as back_form.
  apply typed_cell_endpoints in back_form as [zt dt].
  destruct (Logic.proj1 (maps_formation_iff Σ Γ [W] B)
    (Logic.proj2 (term_presupposition _ _ _ _ registry zt))) as (_ & _ & Ws).
  pose proof (Forall_inv Ws) as Wt.
  pose proof (pullback_chi_inverse_left_projection_typed v s S X t G Σ Γ registry St Xt tt family) as prefix_t.
  change (derivable Σ (j_tm Γ prefix (eqm W B x z))) in prefix_t.
  change (derivable Σ (j_tm Γ (cylinder_endpoint_chain W B x y z nat change_arrow) (eqm W B x z))) in prefix_t.
  destruct (CanonicalCylinderEndpointCancellation.chain_inputs_typed Σ Γ W B x y z nat change_arrow prefix_t) as [nat_t change_t].
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry nat_t)) as nat_form.
  apply typed_cell_endpoints in nat_form as [xt yt].
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry first_t)) as first_form.
  destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ first_form) as (_ & first_route & beta_xt & _).
  destruct (CanonicalCylinderEndpointCancellation.chain_inputs_typed Σ Γ W C (thenm W B C x pi) (thenm W B C y pi) endpoint
    (PullbackEndpointProjectionPasting.post_path W B C pi x y nat) beta_y first_route) as [_ beta_yt].
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry middle_t)) as middle_form.
  destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ middle_form) as (_ & middle_route & _ & _).
  destruct (CanonicalCylinderEndpointCancellation.chain_inputs_typed Σ Γ W C (thenm W B C y pi) (thenm W B C z pi) endpoint
    (PullbackEndpointProjectionPasting.post_path W B C pi y z change_arrow) beta_z middle_route) as [_ beta_zt].
  pose proof (pullback_chi_inverse_triangle_coordinate_typed v s S X t G first Σ Γ registry St Xt tt family) as beta_dt.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry beta_yt)) as beta_y_form.
  apply typed_cell_endpoints in beta_y_form as [_ endpoint_t].
  pose proof (map_path_projection_paste_typed Σ Γ W B C pi x y z endpoint nat change_arrow beta_x beta_y beta_z c0 c1
    Wt Bt Ct pit xt yt zt endpoint_t nat_t change_t beta_xt beta_yt beta_zt first_t middle_t) as prefix_coordinate_t.
  exact (map_path_projection_paste_typed Σ Γ W B C pi x z d endpoint prefix back beta_x beta_z beta_d prefix_coordinate c2
    Wt Bt Ct pit xt zt dt endpoint_t prefix_t back_t beta_xt beta_zt beta_dt prefix_coordinate_t last_t).
Qed.
End Coordinates.
