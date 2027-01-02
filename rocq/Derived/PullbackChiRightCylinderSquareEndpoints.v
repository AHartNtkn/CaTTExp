(* Endpoint readouts of the two pullback-square edges in the right χ return. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ArrowIntervalFormation BinaryPullbackSquareEndpoint
  DirectedPullbackCylinder Presupposition PullbackFormation.
From CaTTExp.Derived Require Import PullbackChiLeftProjection PullbackChiRightArrowReturnProjections
  PullbackChiRightFields PullbackChiRightProjection.

Module Return := PullbackChiRightArrowReturnProjections.
Module Project := PullbackChiRightProjection.
Section Endpoints.
Context (v : sign) (s : side) (S X t : tm) (G : list tm).
Local Definition W := Return.W v s S X t G.
Local Definition U := Return.U S X t G.
Local Definition E := Return.E G.
Local Definition p := Return.p G.
Local Definition e := Return.p' S X t G true.
Local Definition q := Return.p' S X t G false.
Local Definition sq := Return.sq S X t G.
Local Definition cylinder (after : bool) :=
  if after then Return.after_cylinder v s S X t G else Return.before_cylinder v s S X t G.

Definition pullback_chi_right_cylinder_square_endpoint after which :=
  binary_pullback_square_endpoint s W I_ U E S X e q p t sq (cylinder after) (Iend which).
Definition pullback_chi_right_cylinder_square_endpoint_type after which :=
  binary_pullback_square_endpoint_type s W I_ U E S X e q p t sq (cylinder after) (Iend which).

Theorem pullback_chi_right_cylinder_square_endpoint_typed Σ Γ after which :
  definitions_ok Σ -> derivable Σ (j_tm Γ S star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ t (mapT S X)) ->
  Forall (derivable Σ) (families_ok Γ [Fibration X v s G]) ->
  derivable Σ (j_tm Γ (pullback_chi_right_cylinder_square_endpoint after which)
    (pullback_chi_right_cylinder_square_endpoint_type after which)).
Proof.
  intros registry St Xt tt family.
  destruct (Return.right_return_projections_typed v s S X t G true Σ Γ registry St Xt tt family)
    as (_ & _ & before_t & after_t).
  destruct (pullback_chi_right_fields_typed v s S X t G Σ Γ registry St Xt tt family) as (Wt & _).
  destruct (Project.right_projection_frame_typed v s S X t G Σ Γ registry St Xt tt family) as (Et & _ & _ & pt & _).
  destruct (PullbackChiLeftProjection.pullback_chi_left_projection_frame_typed v s S X t G Σ Γ registry St Xt tt family)
    as (Ut & _ & _ & _ & _ & et & _).
  destruct (pull_second_projection_and_cell_typed Σ Γ E S X p t registry Et St Xt pt tt) as [qt sqt].
  destruct (free_arrow_typed Σ Γ (term_context _ _ _ _ Wt)) as (It & ends & _).
  assert (cyl_t : derivable Σ (j_tm Γ (cylinder after) (maps (cylinder_inputs s W) U))).
  { destruct after; assumption. }

  assert (cyl_shape : cylinder_inputs s W = CylinderPostcomposition.shape s W I_) by now destruct s.
  rewrite cyl_shape in cyl_t.
  exact (binary_pullback_square_endpoint_typed s W I_ U E S X e q p t sq (cylinder after) (Iend which)
    Σ Γ registry Wt It Ut Et St Xt et qt pt tt sqt cyl_t (ends which)).
Qed.
End Endpoints.
