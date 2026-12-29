(* The boundary of a composite, with its prefixes and selected faces. *)
From CaTTExp.Kernel Require Import Rules.
From CaTTExp.Facts Require Import CompositeScope CompositeTemplate.
Import ListNotations.

Definition composite_join (after : bool) m H F :=
  let k := composite_face_kind H m in
  if after then (k, src H m, tgt F m) else (k, src F m, tgt H m).

Definition composite_boundary fuel after m H f :=
  replace_faces m H (composite_join after m H (hom_of f))
    (fun i s => term (cmp_face (cmp_ fuel) after m i (Cel (upto i H) s) f)).

Lemma composite_boundary_cmp fuel after m H t f :
  hom_of (cmp_ (S fuel) after m (Cel H t) f) = composite_boundary fuel after m H f.
Proof. reflexivity. Qed.

Local Lemma composite_firstn_seq n i : i <= n -> firstn i (seq 0 n) = seq 0 i.
Proof.
  intros bound. replace n with (i + (n-i)) at 1 by lia.
  rewrite seq_app, firstn_app, length_seq, Nat.sub_diag.
  cbn [firstn]. rewrite app_nil_r. apply firstn_all2. now rewrite length_seq.
Qed.

Lemma composite_nested_prefix H i j :
  j <= i -> upto j (upto i H) = upto j H.
Proof.
  intros bound. unfold upto; cbn [base_of gap_of faces].
  rewrite firstn_firstn. now rewrite Nat.min_l.
Qed.

Lemma composite_boundary_dimension fuel after m H f :
  dim (composite_boundary fuel after m H f) = dim H.
Proof. apply replace_faces_dimension. Qed.

Lemma composite_boundary_prefix fuel after m H f i :
  i <= dim H ->
  upto i (composite_boundary fuel after m H f) = composite_boundary fuel after m (upto i H) f.
Proof.
  intros bound.
  unfold upto at 1.
  unfold composite_boundary, replace_faces.
  rewrite upto_dimension, Nat.min_l by exact bound.
  cbn [base_of gap_of faces].
  rewrite firstn_map, combine_firstn, composite_firstn_seq by exact bound.
  f_equal. apply map_ext_in.
  intros [j [[k s] t]] present.
  apply in_combine_l, in_seq in present as [_ before].
  change ((if j <? m then (k,s,t) else if j =? m then composite_join after m H (hom_of f)
     else (k, term (cmp_face (cmp_ fuel) after m j (Cel (upto j H) s) f), term (cmp_face (cmp_ fuel) after m j (Cel (upto j H) t) f))) =
    (if j <? m then (k,s,t) else if j =? m then composite_join after m (upto i H) (hom_of f)
     else (k, term (cmp_face (cmp_ fuel) after m j (Cel (upto j (upto i H)) s) f),
       term (cmp_face (cmp_ fuel) after m j (Cel (upto j (upto i H)) t) f)))).
  rewrite composite_nested_prefix by lia.
  destruct (j <? m); [reflexivity|].
  destruct (j =? m) eqn:same; [|reflexivity].
  apply Nat.eqb_eq in same. subst j.
  unfold composite_join, composite_face_kind, src, tgt, upto.
  cbn [faces]. now rewrite !nth_firstn, (Logic.proj2 (Nat.ltb_lt m i) ltac:(lia)).
Qed.

Lemma composite_boundary_nth fuel after m H f i :
  i < dim H ->
  nth i (faces (composite_boundary fuel after m H f)) dface =
  let '((k,s),t) := nth i (faces H) dface in
  if i <? m then (k,s,t) else if i =? m then composite_join after m H (hom_of f)
  else (k, term (cmp_face (cmp_ fuel) after m i (Cel (upto i H) s) f),
    term (cmp_face (cmp_ fuel) after m i (Cel (upto i H) t) f)).
Proof.
  intros inside. unfold composite_boundary, replace_faces. cbn [faces].
  match goal with |- nth i (map ?g ?xs) dface = _ =>
    let lookup := fresh "lookup" in
    pose proof (map_nth g xs (0,dface) i) as lookup;
    rewrite <- (nth_indep (map g xs) dface (g (0,dface))) in lookup
      by (rewrite length_map, length_combine, length_seq, Nat.min_id; exact inside);
    rewrite lookup
  end.
  rewrite combine_nth, seq_nth by (try apply length_seq; exact inside).
  now destruct (nth i (faces H) dface) as [[k s] t].
Qed.

Lemma composite_boundary_before fuel after m H f :
  dim H <= m -> composite_boundary fuel after m H f = H.
Proof.
  intros bound. destruct H as [base g fs] eqn:shape.
  assert (same : faces (composite_boundary fuel after m (Hom base g fs) f) = fs).
  { apply nth_ext with (d := dface) (d' := dface).
    - apply composite_boundary_dimension.
    - intros i inside. change (i < dim (composite_boundary fuel after m (Hom base g fs) f)) in inside.
      rewrite composite_boundary_dimension in inside.
      rewrite composite_boundary_nth by exact inside.
      rewrite (Logic.proj2 (Nat.ltb_lt _ _) (Nat.lt_le_trans _ _ _ inside bound)).
      cbn [faces]. now destruct (nth i fs dface) as [[k s] t]. }
  change (composite_boundary fuel after m (Hom base g fs) f) with
    (Hom base g (faces (composite_boundary fuel after m (Hom base g fs) f))).
  now rewrite same.
Qed.

Local Lemma composite_firstn_step {X} (xs : list X) i d :
  i < length xs -> firstn (S i) xs = firstn i xs ++ [nth i xs d].
Proof.
  revert xs. induction i as [|i IH]; intros [|x xs] inside;
    cbn [firstn nth app length] in *; try lia; [reflexivity|].
  now rewrite IH by lia.
Qed.

Lemma composite_upto_step H i :
  i < dim H ->
  upto (S i) H = with_face (upto i H) (composite_face_kind H i) (src H i) (tgt H i).
Proof.
  intros inside. unfold upto, with_face, composite_face_kind, src, tgt.
  cbn [base_of gap_of faces].
  rewrite (composite_firstn_step _ _ dface) by exact inside.
  now destruct (nth i (faces H) dface) as [[k s] t].
Qed.

(* At the cut itself there are no higher faces to recompose. *)
Lemma composite_boundary_at_cut fuel after m H f :
  dim H = S m ->
  composite_boundary fuel after m H f =
  with_face (upto m H) (composite_face_kind H m)
    (if after then src H m else src (hom_of f) m)
    (if after then tgt (hom_of f) m else tgt H m).
Proof.
  intros depth. set (K := composite_boundary fuel after m H f).
  assert (size : dim K = S m) by (unfold K; now rewrite composite_boundary_dimension).
  assert (base : upto m K = upto m H).
  { unfold K. rewrite composite_boundary_prefix by lia.
    apply composite_boundary_before. rewrite upto_dimension. lia. }
  assert (shape : nth m (faces K) dface = composite_join after m H (hom_of f)).
  {
    unfold K. rewrite composite_boundary_nth by lia.
    destruct (nth m (faces H) dface) as [[k s] t].
    now rewrite Nat.ltb_irrefl, Nat.eqb_refl.
  }
  rewrite <- (composite_upto_all K) at 1. rewrite size, composite_upto_step by lia.
  rewrite base. unfold composite_face_kind, src, tgt. rewrite !shape.
  unfold composite_join, composite_face_kind, src, tgt. now destruct after.
Qed.

Lemma composite_boundary_directed_kind fuel after m H f i :
  all_to (ty_of H) -> i < dim H ->
  composite_face_kind (composite_boundary fuel after m H f) i = To.
Proof.
  intros directed inside. unfold composite_face_kind at 1.
  rewrite composite_boundary_nth by exact inside.
  pose proof (composite_directed_kind H i directed inside) as kind.
  destruct (nth i (faces H) dface) as [[k s] t]; cbn [fst] in kind; subst k.
  destruct (i <? m); [reflexivity|].
  destruct (i =? m) eqn:same; [|reflexivity]. apply Nat.eqb_eq in same. subst i.
  unfold composite_join, composite_face_kind.
  now rewrite (composite_directed_kind H m directed inside); destruct after.
Qed.

Local Lemma composite_replace_faces_ext m H low u v :
  (forall i s, i < dim H -> m < i -> u i s = v i s) ->
  replace_faces m H low u = replace_faces m H low v.
Proof.
  intros same. unfold replace_faces. f_equal. apply map_ext_in.
  intros [i [[k s] t]] present.
  apply in_combine_l, in_seq in present as [_ before].
  destruct (i <? m) eqn:earlier; [reflexivity|].
  destruct (i =? m) eqn:middle; [reflexivity|].
  apply Nat.ltb_ge in earlier. apply Nat.eqb_neq in middle.
  now rewrite !same by lia.
Qed.

(* A precomposition can descend to a face of dimension S m and then
   recurse with the partner as the main cell. Allow for the partner's extra depth. *)
Definition composite_fuel_bound (after : bool) m H F :=
  dim H + if after then 0 else dim F - S m.

Lemma composite_fuel_bound_matched after m H F :
  dim F <= S m -> composite_fuel_bound after m H F = dim H.
Proof. intros size. unfold composite_fuel_bound. destruct after; lia. Qed.

Lemma composite_fuel_stable n n' after m t f :
  composite_fuel_bound after m (hom_of t) (hom_of f) < n ->
  composite_fuel_bound after m (hom_of t) (hom_of f) < n' ->
  cmp_ n after m t f = cmp_ n' after m t f.
Proof.
  revert n' after t f. induction n as [|n IH];
    intros [|n'] after [H t] [F f] h h'; try lia.
  change (composite_fuel_bound after m H F < S n) in h.
  change (composite_fuel_bound after m H F < S n') in h'.
  assert (whole : forall K a,
    composite_fuel_bound after m K (hom_of a) < S n ->
    composite_fuel_bound after m K (hom_of a) < S n' ->
    composite_boundary n after m K a = composite_boundary n' after m K a).
  {
    intros K a valid valid'. unfold composite_boundary.
    apply composite_replace_faces_ext. intros i s inside above.
    unfold cmp_face. apply (f_equal term).
    destruct after.
    - apply IH; unfold composite_fuel_bound in valid, valid' |- *; cbn [hom_of];
        rewrite upto_dimension; lia.
    - destruct (i =? S m) eqn:first.
      + apply Nat.eqb_eq in first. apply IH;
          unfold composite_fuel_bound in valid, valid' |- *; cbn [hom_of]; lia.
      + apply IH; unfold composite_fuel_bound in valid, valid' |- *; cbn [hom_of];
          rewrite upto_dimension; lia.
  }
  change (Cel (hom_of (cmp_ (S n) after m (Cel H t) (Cel F f)))
    (term (cmp_ (S n) after m (Cel H t) (Cel F f))) =
    Cel (hom_of (cmp_ (S n') after m (Cel H t) (Cel F f)))
    (term (cmp_ (S n') after m (Cel H t) (Cel F f)))).
  apply (f_equal2 Cel).
  - rewrite !composite_boundary_cmp. now apply whole.
  - rewrite !composite_template_term. unfold composite_template_result.
    rewrite !composite_boundary_cmp. f_equal. f_equal. f_equal.
    assert (partner_size : dim (composite_partner after m H) <= S m).
    { unfold composite_partner. rewrite with_face_dimension, upto_dimension. lia. }
    apply whole;
      cbn [hom_of]; rewrite composite_fuel_bound_matched, generic_dimension by exact partner_size;
      unfold composite_fuel_bound in h, h'; lia.
Qed.
