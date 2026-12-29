(* Substitution in all eight displayed typing premises of a fibration. *)
From Stdlib Require Import Lia.
From CaTTExp.Kernel Require Import Rules.
From CaTTExp.Facts Require Import ConeSubstitution FibrationComparisonSubstitution
  FibrationShapeSubstitution NamedTermSubstitution PlacesAmbientSyntax SourceSubstitution
  StructureSourceSubstitution.
Import ListNotations.

Local Lemma eqc_substitution f a b :
  sub_ty f (eqc a b) = eqc (sub_cel f a) (sub_cel f b).
Proof. unfold eqc, sub_cel. cbn [hom_of term]. apply subst_eq_. Qed.

Local Lemma lift_comparison_substitution f v s E X p T g h phi a o l c j :
  sub_ty f (lift_ty v s E X p T g h phi 3 a o l c j) =
  lift_ty v s (sub f E) (sub f X) (sub f p) (sub f T) (sub f g) (sub f h) (sub f phi)
    3 (sub f a) (sub f o) (sub f l) (sub f c) (sub f j).
Proof.
  unfold lift_ty. cbn beta iota zeta.
  set (ah := thenm T E X a p). set (gh := thenm T E X g p).
  set (ah' := thenm (sub f T) (sub f E) (sub f X) (sub f a) (sub f p)).
  set (o_ := Cel (view (cellT s T X ah h))
    (arrow_in (gap_at s) (last_gap (view (maps [T] X))) ah h o)).
  set (o' := Cel (view (cellT s (sub f T) (sub f X) ah' (sub f h)))
    (arrow_in (gap_at s) (last_gap (view (maps [sub f T] (sub f X)))) ah' (sub f h) (sub f o))).
  assert (endpoint : sub_cel f o_ = o').
  { unfold o_, o', ah, ah'. now destruct s. }
  assert (endpoint_dim : dim (hom_of o_) = 1) by reflexivity.
  destruct v.
  - rewrite eqc_substitution, seqc_one_substitution
      by (exact endpoint_dim || apply postc_celv_dimension).
    rewrite postc_celv_substitution, endpoint, celv_substitution.
    unfold gh. now rewrite StructureSourceSubstitution.subst_thenm.
  - rewrite eqc_substitution, seqc_one_substitution
      by (exact endpoint_dim || apply celv_dimension).
    rewrite postc_celv_substitution, endpoint, celv_substitution.
    unfold gh. now rewrite StructureSourceSubstitution.subst_thenm.
Qed.

Lemma lift_ty_substitution f v s E X p T g h phi i a o l c j :
  sub_ty f (lift_ty v s E X p T g h phi i a o l c j) =
  lift_ty v s (sub f E) (sub f X) (sub f p) (sub f T) (sub f g) (sub f h) (sub f phi)
    i (sub f a) (sub f o) (sub f l) (sub f c) (sub f j).
Proof.
  destruct i as [|[|[|[|[|i]]]]].
  - reflexivity.
  - cbn [lift_ty]. now rewrite subst_eqT, StructureSourceSubstitution.subst_thenm.
  - destruct v; reflexivity.
  - apply lift_comparison_substitution.
  - apply cart1_substitution.
  - apply cart2_substitution.
Qed.

Lemma fib_ty_substitution f v s X E p i a o l c j :
  sub_ty f (fib_ty v s X E p i a o l c j) =
  fib_ty v s (sub f X) (sub f E) (sub f p) i (sub f a) (sub f o) (sub f l) (sub f c) (sub f j).
Proof.
  destruct i as [|[|i]]; [reflexivity|reflexivity|].
  cbn [fib_ty]. rewrite lift_ty_substitution.
  unfold comma. cbn [sub tr_tm]. fold sub_sg.
  now rewrite !comma_sig_substitution.
Qed.

Lemma fib_ty_at_substitution f v s X G i :
  length G = fib_size ->
  sub_ty f (fib_ty_at v s X G i) = fib_ty_at v s (sub f X) (sub_args f G) i.
Proof.
  intros width. unfold fib_ty_at.
  rewrite fib_ty_substitution, !SourceSubstitution.subst_part_of by (unfold fib_size in width; lia).
  reflexivity.
Qed.

Theorem families_ok_substitution Ω Δ f fs :
  Forall (fun F => length (data F) = fib_size) fs ->
  map (substitute_local_judgment Δ f) (families_ok Ω fs) =
  map Some (families_ok Δ (map (substitute_fibration f) fs)).
Proof.
  intros widths. induction widths as [|F fs width tail IH]; [reflexivity|].
  change (map (substitute_local_judgment Δ f) (families_ok Ω [F] ++ families_ok Ω fs) =
    map Some (families_ok Δ [substitute_fibration f F] ++ families_ok Δ (map (substitute_fibration f) fs))).
  rewrite !map_app, IH. f_equal.
  unfold families_ok. cbn [flat_map]. rewrite !app_nil_r, !map_map.
  apply map_ext. intros i.
  cbn [substitute_local_judgment substitute_fibration base variance its_side data].
  rewrite fib_ty_at_substitution by exact width.
  rewrite SourceSubstitution.subst_part_of by (unfold fib_size in width; lia). reflexivity.
Qed.
