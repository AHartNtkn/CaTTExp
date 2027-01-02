(* Directed observations of the two twice-projected right χ cylinders. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import BinaryPullbackSquareEndpoint CylinderDoublePostcomposition
  DirectedPullbackCylinder PullbackFormation.
From CaTTExp.Derived Require Import PullbackChiLeftProjection PullbackChiRightArrowReturnProjections
  PullbackChiRightFields PullbackChiRightProjection.

Module Return := PullbackChiRightArrowReturnProjections.
Module Project := PullbackChiRightProjection.
Module Endpoints := BinaryPullbackSquareEndpoint.
Module DoublePost := CylinderDoublePostcomposition.
Local Lemma first_boundary_shape s W U E X m p q which :
  cylinder_double_post_boundary s W U E X m p q which =
    Endpoints.to_E s W I_ U E X p q m (Iend which).
Proof.
  destruct which; unfold cylinder_double_post_boundary, Endpoints.to_E, Endpoints.l, Endpoints.l', Endpoints.ep, Endpoints.at_, Endpoints.post, Endpoints.beta;
    cbv zeta;
    rewrite !CylinderEndpointProjection.selected_endpoint;
    try rewrite !CanonicalCylinderPostcomposition.interval_post_shape;
    reflexivity.
Qed.
Local Lemma second_boundary_shape s W U S X m p q which :
  cylinder_double_post_boundary s W U S X m p q which =
    Endpoints.to_S s W I_ U S X p q m (Iend which).
Proof.
  destruct which; unfold cylinder_double_post_boundary, Endpoints.to_S, Endpoints.r, Endpoints.r', Endpoints.qp, Endpoints.at_, Endpoints.post, Endpoints.beta;
    cbv zeta;
    rewrite !CylinderEndpointProjection.selected_endpoint;
    try rewrite !CanonicalCylinderPostcomposition.interval_post_shape;
    reflexivity.
Qed.
Section Square.
Context (v : sign) (s : side) (S X t : tm) (G : list tm).
Local Definition W := Return.W v s S X t G.
Local Definition U := Return.U S X t G.
Local Definition E := Return.E G.
Local Definition p := Return.p G.
Local Definition e := Return.p' S X t G true.
Local Definition q := Return.p' S X t G false.
Local Definition Y (total : bool) := if total then E else S.
Local Definition fst_map (total : bool) := if total then e else q.
Local Definition snd_map (total : bool) := if total then p else t.
Local Definition cylinder (after : bool) :=
  if after then Return.after_cylinder v s S X t G else Return.before_cylinder v s S X t G.

Definition pullback_chi_right_square_post_witness after total :=
  cylinder_double_post_witness s W U (Y total) X (cylinder after) (fst_map total) (snd_map total).
Definition pullback_chi_right_square_post_boundary after (total which : bool) :=
  if total then Endpoints.to_E s W I_ U E X e p (cylinder after) (Iend which)
  else Endpoints.to_S s W I_ U S X q t (cylinder after) (Iend which).
Definition pullback_chi_right_square_post_witness_type after total :=
  let n := DoublePost.n s W U (Y total) X (cylinder after) (fst_map total) (snd_map total) in
  let a := DoublePost.a_q s W U (Y total) X (cylinder after) (fst_map total) (snd_map total) in
  let b := DoublePost.b_q s W U (Y total) X (cylinder after) (fst_map total) (snd_map total) in
  eqT (cellT s W X a b)
    (UnaryCanonicalCylinder.unary_cylinder_move s W X n a b
      (pullback_chi_right_square_post_boundary after total false)
      (pullback_chi_right_square_post_boundary after total true))
    (DoublePost.w_q s W U (Y total) X (cylinder after) (fst_map total) (snd_map total)).
Local Lemma boundary_shape after total which :
  DoublePost.cylinder_double_post_boundary s W U (Y total) X (cylinder after) (fst_map total) (snd_map total) which =
    pullback_chi_right_square_post_boundary after total which.
Proof.
  unfold pullback_chi_right_square_post_boundary, Y, fst_map, snd_map.
  destruct total.
  - apply first_boundary_shape.
  - apply second_boundary_shape.
Qed.
Theorem pullback_chi_right_square_post_witness_typed Σ Γ after total :
  definitions_ok Σ -> derivable Σ (j_tm Γ S star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ t (mapT S X)) ->
  Forall (derivable Σ) (families_ok Γ [Fibration X v s G]) ->
  derivable Σ (j_tm Γ (pullback_chi_right_square_post_witness after total)
    (pullback_chi_right_square_post_witness_type after total)).
Proof.
  intros registry St Xt tt family.
  destruct (Return.right_return_projections_typed v s S X t G true Σ Γ registry St Xt tt family)
    as (_ & _ & before_t & after_t).
  destruct (pullback_chi_right_fields_typed v s S X t G Σ Γ registry St Xt tt family) as (Wt & _).
  destruct (Project.right_projection_frame_typed v s S X t G Σ Γ registry St Xt tt family) as (Et & _ & _ & pt & _).
  destruct (PullbackChiLeftProjection.pullback_chi_left_projection_frame_typed v s S X t G Σ Γ registry St Xt tt family)
    as (Ut & _ & _ & _ & _ & et & _).
  destruct (pull_second_projection_and_cell_typed Σ Γ E S X p t registry Et St Xt pt tt) as [qt _].
  assert (cyl_t : derivable Σ (j_tm Γ (cylinder after) (maps (cylinder_inputs s W) U))).
  { destruct after; assumption. }
  unfold pullback_chi_right_square_post_witness, pullback_chi_right_square_post_witness_type.
  rewrite <- !boundary_shape.
  assert (Yt : derivable Σ (j_tm Γ (Y total) star)) by (destruct total; assumption).
  assert (first_t : derivable Σ (j_tm Γ (fst_map total) (mapT U (Y total)))) by (destruct total; assumption).
  assert (second_t : derivable Σ (j_tm Γ (snd_map total) (mapT (Y total) X))) by (destruct total; assumption).
  exact (Logic.proj2 (Logic.proj2
    (DoublePost.cylinder_double_post_witness_typed s W U (Y total) X
      (cylinder after) (fst_map total) (snd_map total) Σ Γ registry Wt Ut Yt Xt cyl_t first_t second_t))).
Qed.
End Square.
