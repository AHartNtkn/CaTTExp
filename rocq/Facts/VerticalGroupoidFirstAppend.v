(* Place the first inverse field at the original projected carrier. *)
From Stdlib Require Import List Lia.
From CaTTExp.Kernel Require Import Judgments Notions.
From CaTTExp.Facts Require Import AppendedProjectedUnaryField OrdinaryProjectedCarrier
  RelativePlaceLookup RestrictedGroupoidObservation VerticalCellPlacement VerticalCellPullback
  VerticalGroupoidDatum UnaryEqualityOverFormation UnaryPostWhiskSyntax VerticalNativeInversePair GroupoidEvaluation.
Import ListNotations.

Definition append_vertical_groupoid_inverse es i B p g :=
  let A := fst (vertical_groupoid_datum g 0 (var i) B p) in
  let omega := fst (vertical_native_inverse_pair g (var i) B p) in
  append_projected_unary_field es A omega.

Theorem append_vertical_groupoid_inverse_formed Sigma Gamma es i B p g :
  definitions_ok Sigma -> g <= 1 ->
  first_signature_over Sigma Gamma es ->
  placed FirstOnly [] [] None (Sg First es) ->
  proj_of es i = Some (p,B) ->
  first_signature_over Sigma Gamma (append_vertical_groupoid_inverse es i B p g).
Proof.
  intros checked gap prior placed_prefix projection.
  set (F := sg_ctx es ++ Gamma).
  set (X := var i).
  set (W := vertical_cell_pullback g 0 X B p).
  set (q := vertical_cell_projection g 0 X B p).
  set (A := fst (vertical_groupoid_datum g 0 X B p)).
  set (omega := fst (vertical_native_inverse_pair g X B p)).
  destruct (ordinary_projected_carrier_typed Sigma Gamma es i p B checked prior projection)
    as [Xt [Bt pt]]. fold F X in Xt,Bt,pt.
  destruct (projected_unary_carrier_covariance es i B p placed_prefix projection) as [Xcov Bcov].
  pose proof (vertical_cell_pullback_covariant es g 0 X B p Xcov Bcov) as source.
  fold W in source.
  pose proof (vertical_cell_pullback_typed Sigma F g 0 X B p checked gap Xt Bt pt) as Wt.
  fold W in Wt.
  pose proof (vertical_groupoid_inverse_formed Sigma F g 0 X B p checked gap Xt Bt pt) as At.
  fold A in At.
  assert (ot : derivable Sigma (j_tm F omega (ty_of (unary_post_result_hom B p (view A))))).
  { pose proof (vertical_native_inverse_pair_typed Sigma F g X B p checked gap Xt Bt pt) as pair_t.
    destruct (vertical_native_inverse_pair g X B p) as [f r] eqn:pair.
    cbv zeta in pair_t. destruct pair_t as [ft _].
    unfold omega. cbn [fst].
    pose proof (VerticalNativeInversePair.vertical_native_post_shape g X B p gap) as raw.
    cbv zeta in raw.
    rewrite raw in ft.
    unfold UnaryArrowTransport.unary_arrow in ft.
    rewrite (Logic.proj1 (directed_cell_inverse_shape g _ _ _ _)) in ft.
    change (derivable Sigma (j_tm F f (ty_of (unary_post_result_hom B p
      (view (fst (restricted_groupoid_datum g 0 X W q))))))).
    rewrite VerticalNativeInversePair.rank0_posted_inverse_type by exact gap.
    exact ft. }
  assert (shape : A = cell Eq g (maps [W] X)
    (thenm W (cell_object g 1 X) X q (fst (ends g 1 X 0)))
    (thenm W (cell_object g 1 X) X q (snd (ends g 1 X 0)))).
  { apply VerticalNativeInversePair.restricted_rank0_inverse_type. exact gap. }
  unfold append_vertical_groupoid_inverse. cbv zeta. fold A omega.
  apply (append_projected_unary_field_formed Sigma Gamma es A W i B p omega);
    try assumption; try (rewrite shape; reflexivity).
  apply (unary_cell_over_formed Sigma F W X B A p omega); try assumption.
  - now rewrite shape.
  - rewrite shape. discriminate.
Qed.
