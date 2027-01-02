(* Reassociate the exact χ-posted left return for its coordinate computation. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CanonicalCylinderEndpointCancellation CylinderEvaluationPostcomposition Presupposition PullbackConeComparison ProductProjectionTyping
  ProjectedReturnReassociation ResidualFormation RoundtripReadback ResultTypeFormation UnaryPathAlgebra.
From CaTTExp.Derived Require Import PullbackChiForwardSquare PullbackChiInverseTriangleCoordinates
  PullbackChiProjectedReturnPasting PullbackChiRightProjectedRoundtrip.
Module P := PullbackChiProjectedReturnPasting.
Module R := PullbackChiRightProjectedRoundtrip.

Local Opaque thenm pre postc glue.
Section Return.
Context (v : sign) (s : side) (S X t : tm) (G : list tm).
Local Definition A := P.A v s S X t G.
Local Definition B := P.B v s S X t G.
Local Definition C := P.C v s S X t G.
Local Definition D := P.D v s S X t G.
Local Definition f := P.fwd v s S X t G.
Local Definition g := P.inv v s S X t G.
Local Definition p := P.pi_L v s S X t G.
Local Definition q := P.pi_R v s S X t G.
Local Definition F := P.fwd_E v s S X t G.
Local Definition i := P.inverse_total v s S X t G.
Local Definition first := P.left_square v s S X t G.
Local Definition last := P.inverse_raw v s S X t G.
Local Definition tail := P.square v s S X t G.
Local Definition start := P.left_map v s S X t G.
Local Definition middle := P.f_q v s S X t G.
Local Definition finish := P.right_map v s S X t G.
Local Definition raw := P.raw_prefix v s S X t G.
Local Definition shaped := projected_return_reassociated A A B C D f g p q F i first last.
Local Definition comparison := projected_return_reassociation A A B C D f g p q F i first last.
Local Definition chain := cylinder_endpoint_chain A D.
Local Definition composite := thenm A B A f g.
Local Definition associated := thenm A A D composite finish.
Local Definition assoc := assoc3 A A C D composite p F.
Local Definition reverse_leg := thenm B A D g finish.
Local Definition before := thenm A B D f reverse_leg.
Local Definition lead := chain associated before middle
  (assoc3 A B A D f g finish) (wh A B D f reverse_leg q (R.first v s S X t G)).
Local Definition normalized_roundtrip := roundtrip_readback A B D f g finish q tail (R.first v s S X t G).
Definition pullback_chi_left_posted_return_reassociated := chain start associated finish assoc normalized_roundtrip.
Definition pullback_chi_left_posted_return_reassociation :=
  PullbackConeComparison.square_chain A D start finish
    (pullback_chi_projected_return_route v s S X t G) (chain start middle finish shaped tail)
    pullback_chi_left_posted_return_reassociated
    (unary_path_head_congruence A D start middle finish raw shaped tail comparison)
    (unary_path_associativity A D start associated middle finish assoc lead tail).

Theorem pullback_chi_left_posted_return_reassociation_typed Σ Γ :
  definitions_ok Σ -> derivable Σ (j_tm Γ S star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ t (mapT S X)) -> Forall (derivable Σ) (families_ok Γ [Fibration X v s G]) ->
  derivable Σ (j_tm Γ pullback_chi_left_posted_return_reassociation
    (eqq A D start finish (pullback_chi_projected_return_route v s S X t G)
      pullback_chi_left_posted_return_reassociated)).
Proof.
  intros registry St Xt tt family.
  pose proof (pullback_chi_projected_return_pasting_typed v s S X t G Σ Γ registry St Xt tt family) as whole.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry whole)) as whole_type.
  apply typed_cell_endpoints in whole_type as [_ raw_t].
  destruct (CanonicalCylinderEndpointCancellation.chain_inputs_typed _ _ _ _ _ _ _ _ _ raw_t) as [raw_path tail_t].
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry raw_path)) as raw_type.
  apply typed_cell_endpoints in raw_type as [start_t middle_t].
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry tail_t)) as tail_type.
  apply typed_cell_endpoints in tail_type as [_ finish_t].
  destruct (PullbackChiInverseTriangleCoordinates.inverse_triangle_coordinate_data_typed v s S X t G false
    Σ Γ registry St Xt tt family) as (Bt & Ct & Dt & _ & it & Ft & qt & _ & _ & _ & last_t & _).
  pose proof (PullbackChiLeftProjection.pulled_chi_forward_typed Σ Γ v s S X t G registry St Xt tt family) as ft.
  pose proof (PullbackChiInverse.pullback_chi_inverse_typed v s S X t G Σ Γ registry St Xt tt family) as gt.
  pose proof (PullbackChiLeftProjection.pullback_chi_left_projection_typed v s S X t G Σ Γ registry St Xt tt family) as pt.
  pose proof (PullbackChiInverseLeftProjection.pullback_chi_inverse_left_square_typed v s S X t G
    Σ Γ registry St Xt tt family) as first_t.
  destruct (Logic.proj1 (maps_formation_iff Σ Γ [A] B)
    (Logic.proj2 (term_presupposition _ _ _ _ registry ft))) as (_ & _ & As).
  pose proof (Forall_inv As) as At.
  pose proof (projected_return_reassociation_typed Σ Γ A A B C D f g p q F i first last
    At At Bt Ct Dt ft gt pt qt Ft it first_t last_t) as compare.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry compare)) as compare_type.
  apply typed_cell_endpoints in compare_type as [_ into_t].
  pose proof (unary_path_head_congruence_typed _ _ _ _ _ _ _ _ _ _ _
    At Dt start_t middle_t finish_t raw_path into_t tail_t compare) as head_t.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry head_t)) as head_type.
  apply typed_cell_endpoints in head_type as [_ reassociated_t].
  assert (shaped_t : derivable Σ (j_tm Γ (chain start associated middle assoc lead) (eqm A D start middle)))
    by exact into_t.
  destruct (CanonicalCylinderEndpointCancellation.chain_inputs_typed _ _ _ _ _ _ _ _ _ shaped_t)
    as [assoc_t lead_t].
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry lead_t)) as lead_type.
  apply typed_cell_endpoints in lead_type as [associated_t _].
  pose proof (unary_path_associativity_typed Σ Γ A D start associated middle finish assoc lead tail
    At Dt start_t associated_t middle_t finish_t assoc_t lead_t tail_t) as finish_compare.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry finish_compare)) as finish_compare_type.
  apply typed_cell_endpoints in finish_compare_type as [_ finish_path_t].
  exact (PullbackConeComparison.square_chain_typed _ _ _ _ _ _ _ _ _ _ _
    At Dt start_t finish_t raw_t reassociated_t finish_path_t head_t finish_compare).
Qed.
End Return.
