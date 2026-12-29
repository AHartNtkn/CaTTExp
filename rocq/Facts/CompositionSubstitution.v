(* Ambient substitution of a composite and of its boundary. *)
From Stdlib Require Import Lia.
From CaTTExp.Facts Require Import CompositeScope ConeSubstitution NamedTermSubstitution.
From CaTTExp.Kernel Require Import Named.
Import ListNotations.

Lemma combine_map_right {A B C} (f : B -> C) (xs : list A) (ys : list B) :
  combine xs (map f ys) = map (fun '(x,y) => (x,f y)) (combine xs ys).
Proof. revert ys. induction xs; destruct ys; cbn; try reflexivity. now rewrite IHxs. Qed.

Lemma subst_hom_upto f i H : sub_hom f (upto i H) = upto i (sub_hom f H).
Proof.
  unfold sub_hom, upto. cbn [base_of gap_of faces]. now rewrite firstn_map.
Qed.

Local Lemma subst_face_source f H i :
  i < dim H -> src (sub_hom f H) i = sub f (src H i).
Proof.
  intros bound. unfold src.
  change (snd (fst (nth i (map (NamedTermSubstitution.subst_face f) (faces H)) dface)) =
    sub f (snd (fst (nth i (faces H) dface)))).
  rewrite NamedTermSubstitution.mapped_face by exact bound.
  now destruct (nth i (faces H) dface) as [[k t] u].
Qed.

Lemma selected_face_substitution f H b i :
  i < dim H -> sub_cel f (face b i H) = face b i (sub_hom f H).
Proof.
  intros valid. unfold face, sub_cel. cbn [hom_of term].
  rewrite subst_hom_upto.
  destruct b; [now rewrite NamedTermSubstitution.subst_face_target|now rewrite subst_face_source].
Qed.

Local Lemma replace_faces_substitution f m H low up up' :
  (forall i v, m < i -> i < dim H -> sub f (up i v) = up' i (sub f v)) ->
  sub_hom f (replace_faces m H low up) =
    replace_faces m (sub_hom f H) (NamedTermSubstitution.subst_face f low) up'.
Proof.
  intros boundary.
  unfold replace_faces at 1 2. rewrite subst_hom_dim. unfold sub_hom. cbn [base_of gap_of faces].
  f_equal.
  rewrite combine_map_right, !map_map. apply map_ext_in.
  intros [i [[k v] w]] present.
  apply in_combine_l, in_seq in present as [_ valid].
  destruct (i <? m) eqn:earlier; [reflexivity|].
  destruct (i =? m) eqn:current; [reflexivity|].
  apply Nat.ltb_ge in earlier. apply Nat.eqb_neq in current.
  cbn. now rewrite !boundary by lia.
Qed.

Theorem cmp_fuel_substitution f fuel after m c a :
  m < dim (hom_of c) -> m < dim (hom_of a) ->
  sub_cel f (cmp_ fuel after m c a) = cmp_ fuel after m (sub_cel f c) (sub_cel f a).
Proof.
  revert after c a. induction fuel as [|fuel IH]; [reflexivity|].
  intros after [H t] [A u] in_H in_A. cbn [hom_of] in in_H, in_A.
  set (ends := fun H F =>
    let k := fst (fst (nth m (faces H) dface)) in
    if after then (k,src H m,tgt F m) else (k,src F m,tgt H m)).
  set (whole := fun H a => replace_faces m H (ends H (hom_of a))
    (fun i s => term (cmp_face (cmp_ fuel) after m i (Cel (upto i H) s) a))).
  assert (hom_sub : sub_hom f (whole H (Cel A u)) =
    whole (sub_hom f H) (Cel (sub_hom f A) (sub f u))).
  {
    unfold whole. rewrite replace_faces_substitution with
      (up' := fun i s => term (cmp_face (cmp_ fuel) after m i (Cel (upto i (sub_hom f H)) s)
        (Cel (sub_hom f A) (sub f u)))).
    - f_equal. unfold ends. cbn [hom_of].
      rewrite NamedTermSubstitution.subst_face_kind.
      destruct after; cbn [NamedTermSubstitution.subst_face];
        now rewrite subst_face_source, NamedTermSubstitution.subst_face_target.
    - intros i v lower upper.
      assert (in_prefix : m < dim (upto i H)) by (rewrite upto_dimension; lia).
      rewrite <- subst_hom_upto. unfold cmp_face.
      destruct after; [|destruct (i =? S m)].
      + exact (f_equal term (IH true (Cel (upto i H) v) (Cel A u) in_prefix in_A)).
      + exact (f_equal term (IH true (Cel A u) (Cel (upto i H) v) in_A in_prefix)).
      + exact (f_equal term (IH false (Cel (upto i H) v) (Cel A u) in_prefix in_A)).
  }
  cbn [sub_cel cmp_ hom_of term]. fold ends whole.
  apply (f_equal2 Cel); [exact hom_sub|].
  rewrite !generic_substitution, !generic_ctx_substitution, !shape_size_substitution,
    !shape_args_substitution, NamedTermSubstitution.subst_face_kind.
  cbn [term]. rewrite subst_gencoh, subst_args_app.
  destruct after; cbn [sub_args map];
    now rewrite ?subst_face_source, ?NamedTermSubstitution.subst_face_target.
Qed.

Lemma cmp_substitution f m t u :
  m < dim (hom_of t) -> m < dim (hom_of u) ->
  sub_cel f (cmp m t u) = cmp m (sub_cel f t) (sub_cel f u).
Proof.
  intros in_t in_u. unfold cmp.
  change (S (dim (hom_of (sub_cel f t)))) with (S (dim (sub_hom f (hom_of t)))).
  now rewrite subst_hom_dim; apply cmp_fuel_substitution.
Qed.

Lemma pcmp_substitution f m t u :
  m < dim (hom_of t) -> m < dim (hom_of u) ->
  sub_cel f (pcmp m t u) = pcmp m (sub_cel f t) (sub_cel f u).
Proof.
  intros in_t in_u. unfold pcmp.
  change (dim (hom_of (sub_cel f u))) with (dim (sub_hom f (hom_of u))).
  rewrite subst_hom_dim.
  destruct (dim (hom_of u) =? S m); [now apply cmp_substitution|now apply cmp_fuel_substitution].
Qed.

Corollary subst_seqc_term f t u :
  dim (hom_of t) - 1 < dim (hom_of t) ->
  dim (hom_of t) - 1 < dim (hom_of u) ->
  sub f (term (seqc t u)) = term (seqc (sub_cel f t) (sub_cel f u)).
Proof.
  intros in_t in_u. unfold seqc.
  change (dim (hom_of (sub_cel f t))) with (dim (sub_hom f (hom_of t))).
  rewrite subst_hom_dim.
  exact (f_equal term (cmp_substitution f (dim (hom_of t)-1) t u in_t in_u)).
Qed.
