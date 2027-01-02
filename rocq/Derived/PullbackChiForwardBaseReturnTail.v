(* Identify the forward tail in the pasted base return. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CylinderEvaluationPostcomposition PathTailCancellationReadout Presupposition
  ProductProjectionTyping ResidualFormation ResultTypeFormation SelfPullSupportingCoherences UnaryArrowTransport.
From CaTTExp.Derived Require Import PullbackChiLeftProjection PullbackChiRightProjection PullbackChiForwardBaseReadout PullbackChiForwardBaseArrowReadout
  PullbackChiInverseBaseTriangle PullbackChiProjectedReturnPasting.
Import ListNotations.

Module R := PullbackChiForwardBaseReadout.
Module P := PullbackChiProjectedReturnPasting.
Module Q := PullbackChiInverseBaseTriangle.
Local Opaque thenm postc glue.
Section Tail.
Context (v : sign) (s : side) (S X t : tm) (G : list tm).
Local Definition A := P.A v s S X t G.
Local Definition B := P.B v s S X t G.
Local Definition H := P.D v s S X t G.
Local Definition D := Q.B v s S X t G.
Local Definition f := P.fwd v s S X t G.
Local Definition q := Q.forget v s S X t G.
Local Definition L := P.pi_R v s S X t G.
Local Definition a := R.img v s S X t G (R.raw v s S X t G).
Local Definition b := R.img v s S X t G (R.restricted v s S X t G).
Local Definition d := R.right_base v s S X t G.
Local Definition n := thenm A B D f (thenm B H D L q).
Local Definition prefix := reverse_map_equality A D a n (assoc3 A B H D f L q).
Local Definition original := R.post_path v s S X t G (R.raw v s S X t G) (R.restricted v s S X t G)
  (P.square v s S X t G).
Local Definition attached := pullback_chi_forward_restricted_base_path v s S X t G.
Local Definition forward := pullback_chi_forward_projected_base_arrow_path v s S X t G.
Definition pullback_chi_forward_base_return_tail :=
  path_tail_cancellation_readout A D n a b d prefix original forward attached
    (pullback_chi_forward_base_arrow_readout v s S X t G).

Theorem pullback_chi_forward_base_return_tail_typed Σ Γ :
  definitions_ok Σ -> derivable Σ (j_tm Γ S star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ t (mapT S X)) -> Forall (derivable Σ) (families_ok Γ [Fibration X v s G]) ->
  derivable Σ (j_tm Γ pullback_chi_forward_base_return_tail
    (path_tail_cancellation_readout_type A D n a b d prefix original forward attached)).
Proof.
  intros registry St Xt tt family.
  destruct (Q.base_triangle_data_typed v s S X t G Σ Γ registry St Xt tt family)
    as (_ & _ & _ & _ & _ & _ & _ & _ & _ & Ht & Dt & _ & _ & _ & qt & _).
  pose proof (pullback_chi_forward_base_arrow_readout_typed v s S X t G Σ Γ registry St Xt tt family) as readout.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry readout)) as readout_type.
  apply typed_cell_endpoints in readout_type as [source_t forward_t].
  destruct (R.chain_inputs _ _ _ _ _ _ _ _ _ source_t) as [original_t attached_t].
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry original_t)) as original_type.
  apply typed_cell_endpoints in original_type as [a_t bt].
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry forward_t)) as forward_type.
  apply typed_cell_endpoints in forward_type as [_ dt].
  pose proof (pulled_chi_forward_typed Σ Γ v s S X t G registry St Xt tt family) as ft.
  destruct (pullback_chi_right_projection_coordinates_typed v s S X t G Σ Γ registry St Xt tt family) as (_ & _ & _ & Lt).
  destruct (Logic.proj1 (maps_formation_iff Σ Γ [A] B)
    (Logic.proj2 (term_presupposition _ _ _ _ registry ft))) as (_ & Bt & As).
  pose proof (Forall_inv As) as At.
  pose proof (assoc3_typed _ _ _ _ _ _ _ _ _ At Bt Ht Dt ft Lt qt) as assoc.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry assoc)) as assoc_type.
  apply typed_cell_endpoints in assoc_type as [_ nt].
  pose proof (reverse_map_equality_typed _ _ _ _ _ _ _ At Dt a_t nt assoc) as prefix_t.
  exact (path_tail_cancellation_readout_typed Σ Γ A D n a b d prefix original forward attached _
    At Dt nt a_t bt dt prefix_t original_t forward_t attached_t readout).
Qed.
End Tail.
