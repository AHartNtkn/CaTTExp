(* Project the actual forward χ square to its canonical coordinates. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CanonicalCylinderEndpointCancellation ContractionReflexivityTyping
  LastRelativeMapEquationSyntax Presupposition ProductProjectionTyping PullbackEndpointProjectionPasting
  ResidualFormation ResultTypeFormation.
From CaTTExp.Derived Require Import ChiConeAction PullbackChiForwardArrowComparison ChiConeStructures ChiForwardNaturality ChiRightCarrierCoordinateSelector
  ChiRightCoordinate ChiRightProjectionCoordinateNaturality FibrationCommaTyping PullbackChiBaseSquares
  PullbackChiForwardProjectedCoordinateParts PullbackChiForwardSquare PullbackChiLeftProjection PullbackChiRightProjection
  RelativeCoordinateSquare.

Module Project := PullbackChiRightProjection.
Module Forward := PullbackChiForwardSquare.
Module Parts := PullbackChiForwardProjectedCoordinateParts.
Module Coord := ChiRightProjectionCoordinateNaturality.
Import ListNotations.

Local Opaque thenm postc glue pre pull_sg.
Section Coordinate.
Context (v : sign) (s : side) (S X t : tm) (G : list tm) (first : bool).
Local Definition E := Project.E G.
Local Definition V := Forward.V v s S X t G.
Local Definition p := Project.p G.
Local Definition u := Project.u v s S X t G.
Local Definition a := Project.a' v s S X t G.
Local Definition ell := Project.ell' v s S X t G.
Local Definition uE := Forward.u v s S X t G.
Local Definition aE := Forward.a v s S X t G.
Local Definition ellE := Forward.ell v s S X t G.
Local Definition src := Project.source_beta v s S X t G.
Local Definition dst := Project.target_beta v s S X t G.
Local Definition cmp := Project.comparison v s S X t G.
Local Definition U := Project.U S X t G.
Local Definition q := Project.q S X t G.
Local Definition W := Forward.W v s S X t G.
Local Definition R := Forward.R v s S X t G.
Local Definition RE := Forward.RE v s S X t G.
Local Definition LE := Forward.LE v s S X t G.
Local Definition H := gen R 0.
Local Definition J := gen LE 0.
Local Definition B := gen RE 0.
Local Definition C := Parts.Left.C v s S X t G first.
Local Definition f := PullbackChiBaseSquares.chi v s S X t G.
Local Definition g := Parts.Left.f v s S X t G.
Local Definition pi := Parts.Left.pi v s S X t G first.
Local Definition f1 := pullback_chi_right_projection v s S X t G.
Local Definition g1 := Parts.Left.fwd v s S X t G.
Local Definition m := Forward.left v s S X t G.
Local Definition n := Forward.right v s S X t G.
Local Definition z := Parts.Left.coord v s S X t G first.
Local Definition x := Coord.at_coordinate E S X p t first H (gen R 1) (gen R 2).
Local Definition y := Parts.Left.gen_coord v s S X t G first.
Local Definition fa := Forward.first v s S X t G.
Local Definition gb := Forward.last v s S X t G.
Local Definition eA :=
  Coord.beta v s E S X p t V u a ell uE aE ellE src dst cmp first W
    (Forward.h v s S X t G) (Forward.z v s S X t G) (Forward.ml v s S X t G) (Forward.kl v s S X t G) (Forward.rl v s S X t G).
Local Definition eB := Parts.Left.point_beta v s S X t G first.
Local Definition eF := Coord.beta v s E S X p t V u a ell uE aE ellE src dst cmp first H
  (gen R 1) (gen R 2) (gen R 3) (gen R 4) (gen R 5).
Local Definition eG := Parts.Left.generator_beta v s S X t G first.
Local Definition fx := Coord.original_coordinate v s E S X p t V u a ell first W
  (Forward.h v s S X t G) (Forward.z v s S X t G) (Forward.ml v s S X t G) (Forward.kl v s S X t G) (Forward.rl v s S X t G).
Local Definition gy := Parts.Left.canonical_edge v s S X t G first.
Local Definition change :=
  ChiRightCarrierProjections.ChiRightConeCarrierComparison.right_cone_carrier_comparison v s E X p V uE aE ellE W
    (Forward.h v s S X t G) (Forward.zE v s S X t G) (Parts.m v s S X t G) (Parts.k v s S X t G) (Parts.r v s S X t G)
    (Parts.m' v s S X t G) (Parts.k' v s S X t G) (Parts.r' v s S X t G) (Parts.mp v s S X t G) (Parts.kp v s S X t G) (Parts.rp v s S X t G).

Definition pullback_chi_forward_projected_coordinate :=
  relative_coordinate_square W H J B C f g pi f1 g1 m n z x y eA eB eF eG fa gb fx gy change
    (pullback_chi_forward_right_coordinate v s S X t G first)
    (Parts.Left.pullback_chi_forward_left_coordinate v s S X t G first)
    (pullback_chi_forward_middle_coordinate v s S X t G first).
Definition pullback_chi_forward_projected_coordinate_type :=
  relative_coordinate_square_type W H J B C f g pi f1 g1 m n z x y eF eG fa gb fx gy change.

Local Lemma left_shape :
  pullback_chi_forward_right_coordinate_type v s S X t G first =
  relative_map_equation_naturality_type W H B C f pi m f1 z x eA eF fa fx.
Proof. reflexivity. Qed.

Local Lemma right_shape :
  Parts.Left.pullback_chi_forward_left_coordinate_type v s S X t G first =
  relative_map_equation_naturality_type W J B C g pi n g1 z y eB eG gb gy.
Proof. reflexivity. Qed.

Theorem pullback_chi_forward_projected_coordinate_typed Σ Γ :
  definitions_ok Σ -> derivable Σ (j_tm Γ S star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ t (mapT S X)) ->
  Forall (derivable Σ) (families_ok Γ [Fibration X v s G]) ->
  derivable Σ (j_tm Γ pullback_chi_forward_projected_coordinate pullback_chi_forward_projected_coordinate_type).
Proof.
  intros registry St Xt tt family.
  pose proof (pullback_chi_forward_right_coordinate_typed v s S X t G first Σ Γ registry St Xt tt family) as lt.
  pose proof (Parts.Left.pullback_chi_forward_left_coordinate_typed v s S X t G first Σ Γ registry St Xt tt family) as rt.
  destruct (pullback_chi_forward_middle_coordinate_and_carrier_typed v s S X t G first Σ Γ registry St Xt tt family)
    as [change_t ct].
  rewrite left_shape in lt.
  rewrite right_shape in rt.
  pose proof (pullback_chi_forward_right_readback_typed v s S X t G Σ Γ registry St Xt tt family) as fa_t.
  pose proof (pullback_chi_forward_left_readback_typed v s S X t G Σ Γ registry St Xt tt family) as gb_t.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry fa_t)) as fa_type.
  apply typed_cell_endpoints in fa_type as [_ mt].
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry gb_t)) as gb_type.
  apply typed_cell_endpoints in gb_type as [_ nt].
  pose proof (pulled_chi_forward_typed Σ Γ v s S X t G registry St Xt tt family) as ft.
  pose proof (pullback_chi_left_projection_typed v s S X t G Σ Γ registry St Xt tt family) as gt.
  destruct (Logic.proj1 (maps_formation_iff Σ Γ [W] H)
    (Logic.proj2 (term_presupposition _ _ _ _ registry ft))) as (_ & Ht & Ws).
  pose proof (Forall_inv Ws) as Wt.
  destruct (Logic.proj1 (maps_formation_iff Σ Γ [W] J)
    (Logic.proj2 (term_presupposition _ _ _ _ registry gt))) as (_ & Jt & _).
  destruct (Logic.proj1 (maps_formation_iff Σ Γ [W] B)
    (Logic.proj2 (term_presupposition _ _ _ _ registry mt))) as (_ & Bt & _).
  destruct (Project.right_projection_frame_typed v s S X t G Σ Γ registry St Xt tt family)
    as (Et & _ & _ & pt & _ & Vt & _ & _ & _ & uEt & aEt & ellEt & _).
  destruct (chi_right_structure Σ Γ v s E X p V uE aE ellE registry Et Xt pt Vt uEt aEt ellEt) as [signed _].
  assert (Ct : derivable Σ (j_tm Γ C star)) by (unfold C, Parts.Left.C; destruct first; assumption).
  assert (pit : derivable Σ (j_tm Γ pi (mapT B C))).
  { unfold C, Parts.Left.C, pi, Parts.Left.pi. destruct first.
    - exact (right_coordinate_typed v s E X p V uE aE ellE Σ Γ signed).
    - exact (ChiRightCarrierCoordinateSelector.selected_projection_typed false v s E X p V
        uE aE ellE Σ Γ signed). }
  destruct (pullback_chi_right_projection_coordinates_typed v s S X t G Σ Γ registry St Xt tt family) as (_ & _ & _ & f1t).
  destruct (lax_comma_generators_typed Σ Γ v s V E aE registry Vt Et aEt) as (_ & p1t & p2t & p3t).
  pose proof (chi_cone_lift_typed Σ Γ v s E X p V uE aE ellE J (gen LE 1) (gen LE 2) (gen LE 3)
    registry Et Xt pt Vt uEt aEt ellEt Jt p1t p2t p3t) as g1t.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry lt)) as left_ty.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry rt)) as right_ty.
  destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ left_ty) as (_ & left_route & _ & _).
  destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ right_ty) as (_ & right_route & _ & _).
  destruct (CanonicalCylinderEndpointCancellation.chain_inputs_typed Σ Γ W C
    (thenm W B C (thenm W H B f f1) pi) (thenm W B C m pi) z (PullbackEndpointProjectionPasting.post_path W B C pi (thenm W H B f f1) m fa) eA left_route) as [_ eAt].
  destruct (CanonicalCylinderEndpointCancellation.chain_inputs_typed Σ Γ W C
    (thenm W B C (thenm W J B g g1) pi) (thenm W B C n pi) z (PullbackEndpointProjectionPasting.post_path W B C pi (thenm W J B g g1) n gb) eB right_route) as [_ eBt].
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry eAt)) as eA_type.
  apply typed_cell_endpoints in eA_type as [_ zt].
  assert (mid_t : derivable Σ (j_tm Γ (pullback_chi_forward_middle_coordinate v s S X t G first)
    (RelativeMapPathEquations.map_path_projection_type W B C pi m n z eA eB change))).
  { unfold C, pi, Parts.Left.C, Parts.Left.pi, z, Parts.Left.coord, eA, eB, Parts.Left.point_beta.
    destruct first; exact ct. }
  exact (relative_coordinate_square_typed W H J B C f g pi f1 g1 m n z x y eA eB eF eG fa gb fx gy change
    (pullback_chi_forward_right_coordinate v s S X t G first) (Parts.Left.pullback_chi_forward_left_coordinate v s S X t G first)
    (pullback_chi_forward_middle_coordinate v s S X t G first) Σ Γ registry Wt Ht Jt Bt Ct ft gt pit f1t g1t
    mt nt zt eAt eBt fa_t gb_t change_t lt rt mid_t).
Qed.
End Coordinate.
