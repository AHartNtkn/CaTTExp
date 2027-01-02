(* Append both universal vertical inverse fields at an ordinary projected carrier. *)
From Stdlib Require Import List Lia.
From CaTTExp.Kernel Require Import Judgments Notions.
From CaTTExp.Facts Require Import AbsolutePositiveDelta AppendedProjectedUnaryField ConeSubstitution GroupoidEvaluation InverseResidualSubstitution
  OrdinaryProjectedCarrier PostcompositionSubstitution Presupposition RenamingSound RenamingSyntax
  RestrictedGroupoidObservation SourceSubstitution TypedRenaming UnaryArrowTransport
  UnaryEqualityOverFormation UnaryPostWhiskSyntax UnaryPostWhiskTemplate VerticalCellPlacement VerticalCellPullback
  VerticalGroupoidDatum VerticalGroupoidFirstAppend VerticalNativeInversePair
  VerticalSecondBaseWitness.
Import ListNotations.

Definition append_vertical_groupoid es i B p g :=
  let es' := append_vertical_groupoid_inverse es i B p g in
  let X' := var (2+i) in let B' := wk 2 B in let p' := wk 2 p in
  let '(f,r) := vertical_native_inverse_pair g (var i) B p in
  let A := snd (vertical_groupoid_datum g 0 X' B' p') (var 1) in
  let omega := vertical_second_base_witness g X' B' p' (var 1) (wk 2 f) (wk 2 r) (var 0) in
  append_projected_unary_field es' A omega.

Local Lemma vertical_post_substitution rho g X B p :
  g <= 1 ->
  sub_cel rho (vertical_native_post g X B p) =
  vertical_native_post g (sub rho X) (sub rho B) (sub rho p).
Proof.
  intro gap.
  pose proof (VerticalNativeInversePair.restricted_rank1_shape g X (vertical_cell_pullback g 0 X B p)
    (vertical_cell_projection g 0 X B p) gap) as src.
  cbv zeta in src.
  change (restricted_evaluation g 0 X (vertical_cell_pullback g 0 X B p)
    (vertical_cell_projection g 0 X B p)) with (vertical_pullback_cell g 0 X B p) in src.
  unfold vertical_native_post.
  rewrite src at 1.
  rewrite postc_substitution by discriminate.
  change (Cel (sub_hom rho _) (sub rho _)) with
    (sub_cel rho (Cel (view (unary_arrow g (vertical_cell_pullback g 0 X B p) X
      (thenm (vertical_cell_pullback g 0 X B p) (cell_object g 1 X) X
        (vertical_cell_projection g 0 X B p) (fst (ends g 1 X 0)))
      (thenm (vertical_cell_pullback g 0 X B p) (cell_object g 1 X) X
        (vertical_cell_projection g 0 X B p) (snd (ends g 1 X 0))))) (term (vertical_pullback_cell g 0 X B p)))).
  rewrite <- src. now rewrite vertical_pullback_cell_substitution.
Qed.

Local Lemma vertical_native_inverse_substitution rho g X B p f :
  g <= 1 ->
  let c := vertical_native_post g X B p in
  let d := vertical_native_post g (sub rho X) (sub rho B) (sub rho p) in
  sub_ty rho (inverse1 g c) = inverse1 g d /\
  sub_ty rho (inverse2 g c f) = inverse2 g d (sub rho f).
Proof.
  intros gap c d.
  assert (same : sub_cel rho c = d) by exact (vertical_post_substitution rho g X B p gap).
  rewrite <- same.
  pose proof (VerticalNativeInversePair.vertical_native_post_shape g X B p gap) as shape.
  cbv zeta in shape. fold c in shape.
  rewrite shape. unfold unary_arrow.
  apply directed_inverse_pair_substitution.
Qed.

Local Lemma vertical_first_shift a g X B p :
  g <= 1 ->
  wk_ty a (fst (vertical_groupoid_datum g 0 X B p)) =
  fst (vertical_groupoid_datum g 0 (wk a X) (wk a B) (wk a p)).
Proof.
  intro gap. unfold wk_ty. rewrite ren_ty_as_sub, !wk_as_sub.
  pose proof (vertical_groupoid_datum_substitution (fun j => var (a+j)) g 0 X B p (var 0) gap) as same.
  cbv zeta in same. exact (Logic.proj1 same).
Qed.

Local Lemma vertical_followed_agreement g X B p f :
  g <= 1 ->
  let A := fst (vertical_groupoid_datum g 0 X B p) in
  let posted := followed A B p in
  eqT (ty_of (hom_of posted)) (term posted) (wk 1 f) =
  VerticalSecondBaseWitness.vertical_posted_first_agreement_type g
    (wk 1 X) (wk 1 B) (wk 1 p) (var 0) (wk 1 f).
Proof.
  intros gap A posted. unfold posted,A,followed. rewrite vertical_first_shift by exact gap.
  set (Y := wk 1 X). set (C := wk 1 B). set (q := wk 1 p).
  set (W := vertical_cell_pullback g 0 Y C q).
  set (v := vertical_cell_projection g 0 Y C q).
  set (l := VerticalSecondBaseWitness.vertical_endpoint g Y C q true).
  set (r := VerticalSecondBaseWitness.vertical_endpoint g Y C q false).
  set (P := thenm W Y C l q). set (Q := thenm W Y C r q).
  set (H := Hom (Some ([W],Y)) g []).
  set (F := with_face H Eq l r).
  assert (source : fst (vertical_groupoid_datum g 0 Y C q) = cell Eq g (maps [W] Y) l r).
  { exact (VerticalNativeInversePair.restricted_rank0_inverse_type g Y W v gap). }
  rewrite source.
  change (eqT (ty_of (hom_of (postc (Cel F (var 0)) C q)))
    (term (postc (Cel F (var 0)) C q)) (wk 1 f) =
    cell Eq g (cell Eq g (maps [W] C) P Q) (term (postc (Cel F (var 0)) C q)) (wk 1 f)).
  set (posted_term := term (postc (Cel F (var 0)) C q)).
  rewrite unary_post_whisk_hom by (unfold F; discriminate). unfold F. rewrite unary_post_result_type_snoc.
  destruct g as [|[|g]]; [reflexivity|reflexivity|lia].
Qed.

Local Lemma vertical_agreement_substitution rho g X B p e f :
  sub_ty rho (VerticalSecondBaseWitness.vertical_posted_first_agreement_type g X B p e f) =
  VerticalSecondBaseWitness.vertical_posted_first_agreement_type g
    (sub rho X) (sub rho B) (sub rho p) (sub rho e) (sub rho f).
Proof.
  unfold VerticalSecondBaseWitness.vertical_posted_first_agreement_type.
  cbv zeta.
  unfold VerticalSecondBaseWitness.posted_inverse_term, VerticalSecondBaseWitness.vertical_endpoint.
  cbv zeta.
  set (W := vertical_cell_pullback g 0 X B p).
  set (U := cell_object g 1 X).
  set (q := vertical_cell_projection g 0 X B p).
  set (a := thenm W U X q (fst (ends g 1 X 0))).
  set (b := thenm W U X q (snd (ends g 1 X 0))).
  cbn [fst snd]. fold a b.
  assert (comp :
    sub rho (term (postc (Cel (with_face (Hom (Some ([W],X)) g []) Eq a b) e) B p)) =
    term (postc (Cel (with_face (Hom (Some ([sub rho W],sub rho X)) g []) Eq
      (sub rho a) (sub rho b)) (sub rho e)) (sub rho B) (sub rho p))).
  { exact (f_equal term (postc_substitution rho (with_face (Hom (Some ([W],X)) g []) Eq a b) e B p ltac:(discriminate))). }
  rewrite !InverseResidualSubstitution.subst_cell, InverseResidualSubstitution.subst_maps.
  rewrite comp. unfold a,b,W,U,q.
  cbn [sub_args map].
  rewrite !StructureSourceSubstitution.subst_thenm, !vertical_cell_pullback_substitution,
    !vertical_cell_projection_substitution.
  rewrite !AbsolutePositiveDelta.absolute_cell_object_substitution.
  pose proof (AbsolutePositiveDelta.absolute_ends_substitution rho g 1 X 0) as ends_eq.
  pose proof (f_equal fst ends_eq) as first.
  pose proof (f_equal snd ends_eq) as second.
  cbn [fst snd] in first,second.
  change (sub rho (fst (ends g 1 X 0)) = fst (ends g 1 (sub rho X) 0)) in first.
  change (sub rho (snd (ends g 1 X 0)) = snd (ends g 1 (sub rho X) 0)) in second.
  rewrite !first, !second.
  cbn [sub_args map].
  reflexivity.
Qed.

Local Lemma vertical_comparison_type g Y C s e :
  g <= 1 ->
  let V := vertical_cell_pullback g 0 Y C s in
  let v := vertical_cell_projection g 0 Y C s in
  snd (vertical_groupoid_datum g 0 Y C s) e = cell Eq g
    (unary_arrow g V Y
      (thenm V (cell_object g 1 Y) Y v (fst (ends g 1 Y 0)))
      (thenm V (cell_object g 1 Y) Y v (snd (ends g 1 Y 0))))
    (arrow_of (Hom (Some ([V],Y)) g [])
      (thenm V (cell_object g 1 Y) Y v (fst (ends g 1 Y 0)))
      (thenm V (cell_object g 1 Y) Y v (snd (ends g 1 Y 0))) e)
    (term (vertical_pullback_cell g 0 Y C s)).
Proof.
  intros gap V v.
  unfold vertical_groupoid_datum,restricted_groupoid_datum. cbn [snd].
  change (restricted_evaluation g 0 Y (vertical_cell_pullback g 0 Y C s)
    (vertical_cell_projection g 0 Y C s)) with (vertical_pullback_cell g 0 Y C s).
  pose proof (VerticalNativeInversePair.restricted_rank1_shape g Y V v gap) as raw.
  cbv zeta in raw.
  change (vertical_pullback_cell g 0 Y C s =
    Cel (view (cell To g (maps [V] Y)
      (thenm V (cell_object g 1 Y) Y v (fst (ends g 1 Y 0)))
      (thenm V (cell_object g 1 Y) Y v (snd (ends g 1 Y 0)))))
      (term (vertical_pullback_cell g 0 Y C s))) in raw.
  rewrite raw at 1.
  exact (Logic.proj2 (directed_cell_inverse_shape g (maps [V] Y)
    (thenm V (cell_object g 1 Y) Y v (fst (ends g 1 Y 0)))
    (thenm V (cell_object g 1 Y) Y v (snd (ends g 1 Y 0)))
    (term (vertical_pullback_cell g 0 Y C s))) e).
Qed.

Theorem append_vertical_groupoid_formed Sigma Gamma es i B p g :
  definitions_ok Sigma -> g <= 1 ->
  first_signature_over Sigma Gamma es ->
  placed FirstOnly [] [] None (Sg First es) ->
  proj_of es i = Some (p,B) ->
  first_signature_over Sigma Gamma (append_vertical_groupoid es i B p g).
Proof.
  intros checked gap prior placed_prefix projection.
  set (F := sg_ctx es ++ Gamma). set (X := var i).
  set (W := vertical_cell_pullback g 0 X B p).
  set (q := vertical_cell_projection g 0 X B p).
  set (A := fst (vertical_groupoid_datum g 0 X B p)).
  set (es' := append_vertical_groupoid_inverse es i B p g).
  set (D := sg_ctx es' ++ Gamma).
  set (Y := var (2+i)). set (C := wk 2 B). set (s := wk 2 p).
  set (V := vertical_cell_pullback g 0 Y C s). set (v := vertical_cell_projection g 0 Y C s).
  set (R := snd (vertical_groupoid_datum g 0 Y C s) (var 1)).
  pose proof (append_vertical_groupoid_inverse_formed Sigma Gamma es i B p g checked gap
    prior placed_prefix projection) as formed.
  fold es' in formed.
  destruct (ordinary_projected_carrier_typed Sigma Gamma es i p B checked prior projection)
    as [Xt [Bt pt]]. fold F X in Xt,Bt,pt.
  pose proof (vertical_native_inverse_pair_typed Sigma F g X B p checked gap Xt Bt pt) as base_pair.
  destruct (vertical_native_inverse_pair g X B p) as [f r] eqn:pair.
  cbv zeta in base_pair. destruct base_pair as [ft rt].
  assert (shape : A = cell Eq g (maps [W] X)
    (thenm W (cell_object g 1 X) X q (fst (ends g 1 X 0)))
    (thenm W (cell_object g 1 X) X q (snd (ends g 1 X 0)))).
  { exact (VerticalNativeInversePair.restricted_rank0_inverse_type g X W q gap). }
  assert (A_maps : of_maps A) by (rewrite shape; reflexivity).
  assert (carrier : base_type A = ([W],var i)) by (rewrite shape; reflexivity).
  destruct (projected_unary_carrier_covariance es i B p placed_prefix projection) as [Xcov Bcov].
  pose proof (vertical_cell_pullback_covariant es g 0 X B p Xcov Bcov) as Wcov. fold W in Wcov.
  assert (append_first : es' = append_projected_unary_field es A f).
  { unfold es',append_vertical_groupoid_inverse. fold X A. now rewrite pair. }
  assert (placed_first : placed FirstOnly [] [] None (Sg First es')).
  { rewrite append_first. exact (append_projected_unary_field_placed es A W i B p f
      placed_prefix projection Wcov A_maps carrier). }
  assert (projection_first : proj_of es' (2+i) = Some (s,C)).
  { rewrite append_first. exact (projection_under_appended_unary_field es A f i B p projection). }
  destruct (ordinary_projected_carrier_typed Sigma Gamma es' (2+i) s C checked formed projection_first)
    as [Yt [Ct st]]. fold D Y in Yt,Ct,st.
  destruct (projected_unary_carrier_covariance es' (2+i) C s placed_first projection_first)
    as [Ycov Ccov]. fold Y in Ycov.
  pose proof (vertical_cell_pullback_covariant es' g 0 Y C s Ycov Ccov) as Vcov. fold V in Vcov.
  pose proof (vertical_cell_pullback_typed Sigma D g 0 Y C s checked gap Yt Ct st) as Vt. fold V in Vt.
  assert (context : derivable Sigma (j_ctx D)).
  { unfold D. inversion formed as [entries dir premises]; subst. exact (Forall_inv premises). }
  set (O := VerticalSecondBaseWitness.vertical_posted_first_agreement_type g
    (wk 1 X) (wk 1 B) (wk 1 p) (var 0) (wk 1 f)).
  assert (D_shape : D = [O; A] ++ F).
  { unfold D. rewrite append_first.
    rewrite (append_projected_unary_field_context es A W i B p f A_maps carrier projection).
    unfold F,O. cbv zeta. exact (f_equal (fun t => t :: A :: sg_ctx es ++ Gamma)
      (vertical_followed_agreement g X B p f gap)). }
  assert (e_type : derivable Sigma (j_tm D (var 1) (fst (vertical_groupoid_datum g 0 Y C s)))).
  { pose proof (variable_derivable Sigma D 1 A context ltac:(rewrite D_shape; reflexivity)) as e.
    unfold A in e. rewrite vertical_first_shift in e by exact gap. exact e. }
  assert (o_type : derivable Sigma (j_tm D (var 0)
    (VerticalSecondBaseWitness.vertical_posted_first_agreement_type g Y C s (var 1) (wk 2 f)))).
  { pose proof (variable_derivable Sigma D 0 O context ltac:(rewrite D_shape; reflexivity)) as o.
    unfold O,wk_ty in o. rewrite ren_ty_as_sub, vertical_agreement_substitution in o.
    rewrite <- !wk_as_sub, !wk_add in o. exact o. }
  pose proof (weaken_typed_term_aligned Sigma F [O;A] f _ checked
    ltac:(rewrite <- D_shape; exact context) ft) as ft'.
  pose proof (weaken_typed_term_aligned Sigma F [O;A] r _ checked
    ltac:(rewrite <- D_shape; exact context) rt) as rt'.
  cbn [length] in ft',rt'. rewrite <- D_shape in ft',rt'.
  pose proof (vertical_native_inverse_substitution (fun j => var (2+j)) g X B p f gap) as shifted.
  cbv zeta in shifted. destruct shifted as [first second].
  unfold wk_ty in ft',rt'. rewrite ren_ty_as_sub, first in ft'.
  rewrite ren_ty_as_sub, second in rt'. rewrite <- !wk_as_sub in ft',rt'.
  rewrite <- (wk_as_sub 2 f) in rt'.
  pose proof (vertical_second_base_witness_typed Sigma D g Y C s (var 1) (wk 2 f) (wk 2 r) (var 0)
    checked gap Yt Ct st e_type ft' rt' o_type) as witness.
  fold R in witness.
  pose proof (vertical_groupoid_comparison_formed Sigma D g 0 Y C s (var 1)
    checked gap Yt Ct st e_type) as R_type.
  fold R in R_type.
  pose proof (vertical_comparison_type g Y C s (var 1) gap) as R_shape.
  cbv zeta in R_shape. fold R V v in R_shape.
  unfold append_vertical_groupoid. cbv zeta. fold es' X Y C s R. rewrite pair.
  apply (append_projected_unary_field_formed Sigma Gamma es' R V (2+i) C s);
    try assumption; try (rewrite R_shape; reflexivity).
  apply (unary_cell_over_formed Sigma D V Y C R s); try assumption.
  - rewrite R_shape. reflexivity.
  - rewrite R_shape. discriminate.
Qed.

Theorem append_vertical_groupoid_arguments_iff Sigma Gamma es i B p g args e o b t :
  g <= 1 ->
  proj_of es i = Some (p,B) ->
  let X := var i in
  let Y := var (2+i) in let C := wk 2 B in let s := wk 2 p in
  let rho := at_ args in let delta := at_ (o :: e :: args) in
  let X0 := rho i in let B0 := sub rho B in let p0 := sub rho p in
  let datum := vertical_groupoid_datum g 0 X0 B0 p0 in
  let '(f,r) := vertical_native_inverse_pair g X B p in
  let w := vertical_second_base_witness g Y C s (var 1) (wk 2 f) (wk 2 r) (var 0) in
  let c := postc (Cel (view (fst datum)) e) B0 p0 in
  let d := postc (Cel (view (snd datum e)) b) B0 p0 in
  derivable Sigma (j_args Gamma (t :: b :: o :: e :: args) (sg_ctx (append_vertical_groupoid es i B p g))) <->
  derivable Sigma (j_args Gamma args (sg_ctx es)) /\
  derivable Sigma (j_tm Gamma e (fst datum)) /\
  derivable Sigma (j_tm Gamma o (eqT (ty_of (hom_of c)) (term c) (sub rho f))) /\
  derivable Sigma (j_tm Gamma b (snd datum e)) /\
  derivable Sigma (j_tm Gamma t (eqT (ty_of (hom_of d)) (term d) (sub delta w))).
Proof.
  intros gap projection X Y C s rho delta X0 B0 p0 datum.
  destruct (vertical_native_inverse_pair g X B p) as [f r] eqn:pair.
  cbv zeta.
  set (es' := append_vertical_groupoid_inverse es i B p g).
  set (W := vertical_cell_pullback g 0 X B p).
  set (q := vertical_cell_projection g 0 X B p).
  set (V := vertical_cell_pullback g 0 Y C s).
  set (A := fst (vertical_groupoid_datum g 0 X B p)).
  set (R := snd (vertical_groupoid_datum g 0 Y C s) (var 1)).
  set (w := vertical_second_base_witness g Y C s (var 1) (wk 2 f) (wk 2 r) (var 0)).
  assert (append_first : es' = append_projected_unary_field es A f).
  { unfold es',append_vertical_groupoid_inverse. fold X A. now rewrite pair. }
  assert (projection_first : proj_of es' (2+i) = Some (s,C)).
  { rewrite append_first. exact (projection_under_appended_unary_field es A f i B p projection). }
  pose proof (VerticalNativeInversePair.restricted_rank0_inverse_type g X W q gap) as shape.
  change (fst (restricted_groupoid_datum g 0 X W q)) with A in shape.
  pose proof (vertical_comparison_type g Y C s (var 1) gap) as R_shape.
  cbv zeta in R_shape. fold R V in R_shape.
  assert (A_maps : of_maps A) by (rewrite shape; reflexivity).
  assert (A_base : base_type A = ([W],var i)) by (rewrite shape; reflexivity).
  assert (R_maps : of_maps R) by (rewrite R_shape; reflexivity).
  assert (R_base : base_type R = ([V],var (2+i))) by (rewrite R_shape; reflexivity).
  pose proof (append_projected_unary_field_arguments_iff Sigma Gamma es A W i B p
    f args e o projection A_maps A_base) as first.
  pose proof (append_projected_unary_field_arguments_iff Sigma Gamma es' R V (2+i) C s
    w (o :: e :: args) b t projection_first R_maps R_base) as second.
  cbv zeta in first,second. rewrite <- append_first in first.
  fold rho in first. fold delta in second.
  pose proof (vertical_groupoid_datum_substitution rho g 0 X B p (var 0) gap) as sub_first.
  pose proof (vertical_groupoid_datum_substitution delta g 0 Y C s (var 1) gap) as sub_second.
  cbv zeta in sub_first,sub_second.
  destruct sub_first as [sub_A _]. destruct sub_second as [_ sub_R].
  fold A in sub_A. fold R in sub_R.
  change (sub rho X) with X0 in sub_A. fold B0 p0 datum in sub_A.
  change (sub delta Y) with X0 in sub_R.
  change (sub delta (var 1)) with e in sub_R.
  assert (drop : forall z, sub delta (wk 2 z) = sub rho z).
  { intro z. rewrite wk_as_sub. apply sub_tm_comp. intros j; reflexivity. }
  unfold C,s in sub_R,second.
  rewrite !drop in sub_R,second. fold B0 p0 datum in sub_R,second.
  cbn zeta in sub_R.
  rewrite sub_A in first. rewrite sub_R in second.
  unfold append_vertical_groupoid. cbv zeta. fold es' X Y C s R. rewrite pair.
  fold w. rewrite second,first. tauto.
Qed.
