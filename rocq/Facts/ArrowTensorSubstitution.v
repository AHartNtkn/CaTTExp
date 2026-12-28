(* The tensor at an arrow slot and its endpoints commute with substitution. *)
From Stdlib Require Import Lia.
From CaTTExp.Facts Require Import CompositeScope CompositionSubstitution ConeSubstitution
  NamedTermSubstitution WhiskScope WhiskSubstitution.
From CaTTExp.Kernel Require Import Named.
Import ListNotations.

Definition sub_slot f I :=
  Slot (sub f (I_ob I)) (sub f (I_0 I)) (sub f (I_1 I)) (sub f (I_i I)) (I_at I).

Lemma subst_the_I f n : sub_slot f (the_I n) = the_I n.
Proof. reflexivity. Qed.

Lemma at_end_substitution f I b H t :
  base_of H <> None ->
  sub_cel f (at_end I b (Cel H t)) =
    at_end (sub_slot f I) b (Cel (sub_hom f H) (sub f t)).
Proof.
  intros based. unfold at_end. cbn [hom_of sub_slot I_at I_0 I_1].
  rewrite whisk_no_post_substitution by exact based.
  rewrite !sub_plugs_app, !sub_plugs_repeat_none, WhiskSubstitution.input_length_substitution.
  now destruct b.
Qed.

Local Lemma at_end_hom_independent I b H t :
  hom_of (at_end I b (Cel H t)) = end_hom I b H.
Proof.
  unfold end_hom, at_end, whisk. cbn [hom_of].
  change (hom_of (whisk_ (S (S (dim H)))
    (WhiskScope.one_plug (I_at I) (length (inputs H) - S (I_at I)) [] (if b then I_1 I else I_0 I))
      None (Cel H t)) = hom_of (whisk_ (S (S (dim H)))
    (WhiskScope.one_plug (I_at I) (length (inputs H) - S (I_at I)) [] (if b then I_1 I else I_0 I))
      None (Cel H (var 0)))).
  now rewrite !WhiskScope.whisk_one_step.
Qed.

Lemma end_hom_substitution f I b H :
  base_of H <> None -> sub_hom f (end_hom I b H) = end_hom (sub_slot f I) b (sub_hom f H).
Proof.
  intros based.
  pose proof (f_equal hom_of (at_end_substitution f I b H (var 0) based)) as same.
  change (sub_hom f (end_hom I b H) = hom_of
    (at_end (sub_slot f I) b (Cel (sub_hom f H) (sub f (var 0))))) in same.
  now rewrite at_end_hom_independent in same.
Qed.

Local Lemma selected_face_dim H j b :
  j <= dim H -> dim (hom_of (face b j H)) = j.
Proof. intros bound. cbn [face hom_of]. rewrite upto_dimension. lia. Qed.

Local Lemma tensor_fuel_dimension fuel :
  (forall I H p q, 2 * dim H < fuel ->
      dim (tens_ fuel I H p q) = S (dim H)) /\
  (forall I c, S (2 * dim (hom_of c)) < fuel ->
      dim (hom_of (tens_cel fuel I c)) = S (dim (hom_of c))).
Proof.
  induction fuel as [|fuel [IH_hom IH_cel]]; [split; intros; lia|].
  split.
  - intros I H p q enough. cbn [tens_].
    destruct (dim H) as [|d] eqn:depth; cbn beta iota zeta.
    + rewrite with_face_dimension.
      change (S (dim (end_hom I false H)) = S 0). now rewrite end_hom_dimension, depth.
    + assert (face_dim : dim (hom_of (face false d H)) = d) by (apply selected_face_dim; lia).
      destruct (Nat.even d); cbn beta iota zeta;
        rewrite with_face_dimension, cmp_dimension; f_equal;
        rewrite IH_cel by (rewrite face_dim; lia); now rewrite face_dim.
  - intros I [H t] enough. cbn [tens_cel hom_of].
    apply IH_hom. cbn [hom_of] in enough. lia.
Qed.

Theorem tensor_fuel_substitution f fuel :
  (forall I H p q, base_of H <> None -> 2 * dim H < fuel ->
    sub_hom f (tens_ fuel I H p q) =
      tens_ fuel (sub_slot f I) (sub_hom f H) (sub f p) (sub f q)) /\
  (forall I H t, base_of H <> None -> S (2 * dim H) < fuel ->
    sub_cel f (tens_cel fuel I (Cel H t)) =
      tens_cel fuel (sub_slot f I) (Cel (sub_hom f H) (sub f t))).
Proof.
  induction fuel as [|fuel [IH_hom IH_cel]]; [split; intros; lia|].
  split.
  - intros I H p q based enough.
    set (I' := sub_slot f I). set (H' := sub_hom f H).
    set (P := Cel (set_gap (I_at I) (end_hom I false H)) p).
    set (Q := Cel (set_gap (I_at I) (end_hom I true H)) q).
    assert (P_sub : sub_cel f P = Cel (set_gap (I_at I') (end_hom I' false H')) (sub f p)).
    { unfold sub_cel, P, I', H'. cbn [hom_of term I_at sub_slot].
      now rewrite subst_hom_set_gap, end_hom_substitution. }
    assert (Q_sub : sub_cel f Q = Cel (set_gap (I_at I') (end_hom I' true H')) (sub f q)).
    { unfold sub_cel, Q, I', H'. cbn [hom_of term I_at sub_slot].
      now rewrite subst_hom_set_gap, end_hom_substitution. }
    assert (P_dim : dim (hom_of P) = dim H) by (unfold P; apply end_hom_dimension).
    assert (Q_dim : dim (hom_of Q) = dim H) by (unfold Q; apply end_hom_dimension).
    cbn [tens_]. fold I' H' P Q.
    replace (dim H') with (dim H) by (unfold H'; now rewrite subst_hom_dim).
    destruct (dim H) as [|d] eqn:shape.
    + rewrite subst_hom_with_face. exact (f_equal (fun t => with_face (hom_of t) To (sub f p) (sub f q)) P_sub).
    + set (at_i := fun c => tens_cel fuel I c).
      set (at_i' := fun c => tens_cel fuel I' c).
      set (boundary := fun I H => fix go (l : bool) (j : nat) (c : cel) : cel :=
        match j with
        | 0 => c
        | S i => if l then cmp i (go false i c) (tens_cel fuel I (face true i H))
                 else pcmp i (tens_cel fuel I (face false i H)) (go true i c)
        end).
      assert (edge_sub : forall i b, i < dim H ->
        sub_cel f (at_i (face b i H)) = at_i' (face b i H') /\
        dim (hom_of (at_i (face b i H))) = S i).
      {
        intros i b inside.
        assert (face_dim : dim (hom_of (face b i H)) = i) by (apply selected_face_dim; lia).
        assert (fuel_bound : S (2 * dim (hom_of (face b i H))) < fuel) by (rewrite face_dim; lia).
        split.
        - unfold at_i, at_i', face.
          rewrite IH_cel by (unfold face in fuel_bound; assumption).
          pose proof (selected_face_substitution f H b i inside) as same.
          unfold face, sub_cel in same. cbn [hom_of term] in same.
          now rewrite same.
        - unfold at_i. rewrite (Logic.proj2 (tensor_fuel_dimension fuel) I _ fuel_bound).
          now rewrite face_dim.
      }
      assert (boundary_sub : forall j l c, j < dim H -> dim (hom_of c) = dim H ->
        sub_cel f (boundary I H l j c) = boundary I' H' l j (sub_cel f c) /\
        dim (hom_of (boundary I H l j c)) = dim H).
      {
        intros j. induction j as [|i IH]; intros l c within c_dim; [now split|].
        destruct l.
        - change (sub_cel f (cmp i (boundary I H false i c) (at_i (face true i H))) =
            cmp i (boundary I' H' false i (sub_cel f c)) (at_i' (face true i H')) /\
            dim (hom_of (cmp i (boundary I H false i c) (at_i (face true i H)))) = dim H).
          destruct (IH false c ltac:(lia) c_dim) as [tail_sub tail_dim].
          destruct (edge_sub i true ltac:(lia)) as [left_sub left_dim].
          split.
          + rewrite cmp_substitution by lia. now rewrite tail_sub, left_sub.
          + now rewrite cmp_dimension.
        - change (sub_cel f (pcmp i (at_i (face false i H)) (boundary I H true i c)) =
            pcmp i (at_i' (face false i H')) (boundary I' H' true i (sub_cel f c)) /\
            dim (hom_of (pcmp i (at_i (face false i H)) (boundary I H true i c))) = dim H).
          destruct (IH true c ltac:(lia) c_dim) as [tail_sub tail_dim].
          destruct (edge_sub i false ltac:(lia)) as [right_sub right_dim].
          split.
          + rewrite pcmp_substitution by lia. now rewrite tail_sub, right_sub.
          + unfold pcmp. rewrite tail_dim.
            assert (earlier : (dim H =? S i) = false) by (apply Nat.eqb_neq; lia).
            now rewrite earlier, cmp_fuel_dimension, tail_dim.
      }
      destruct (edge_sub d false ltac:(lia)) as [left_sub left_dim].
      destruct (edge_sub d true ltac:(lia)) as [right_sub right_dim].
      assert (combined : forall e e',
        dim (hom_of e) = dim H -> dim (hom_of e') = dim H ->
        let s := cmp d (at_i (face false d H)) (boundary I H true d e) in
        let t := cmp d (boundary I H false d e') (at_i (face true d H)) in
        let s' := cmp d (at_i' (face false d H')) (boundary I' H' true d (sub_cel f e)) in
        let t' := cmp d (boundary I' H' false d (sub_cel f e')) (at_i' (face true d H')) in
        sub_hom f (with_face (hom_of s) To (term s) (term t)) =
          with_face (hom_of s') To (term s') (term t')).
      {
        intros e e' e_dim e'_dim s t s' t'.
        destruct (boundary_sub d true e ltac:(lia) e_dim) as [prefix prefix_dim].
        destruct (boundary_sub d false e' ltac:(lia) e'_dim) as [suffix suffix_dim].
        assert (s_sub : sub_cel f s = s').
        { unfold s, s'. rewrite cmp_substitution by lia. now rewrite left_sub, prefix. }
        assert (t_sub : sub_cel f t = t').
        { unfold t, t'. rewrite cmp_substitution by lia. now rewrite suffix, right_sub. }
        rewrite subst_hom_with_face.
        exact (f_equal2 (fun u v => with_face (hom_of u) To (term u) (term v)) s_sub t_sub).
      }
      destruct (Nat.even d); cbn zeta.
      * pose proof (combined Q P ltac:(lia) ltac:(lia)) as result. cbn zeta in result.
        now rewrite P_sub, Q_sub in result.
      * pose proof (combined P Q ltac:(lia) ltac:(lia)) as result. cbn zeta in result.
        now rewrite P_sub, Q_sub in result.
  - intros I H t based enough.
    set (I' := sub_slot f I). set (H' := sub_hom f H).
    set (whole := fun I c => tens_ fuel I (hom_of c) (term (at_end I false c)) (term (at_end I true c))).
    assert (hom_sub : sub_hom f (whole I (Cel H t)) = whole I' (Cel H' (sub f t))).
    {
      unfold whole. cbn [hom_of].
      rewrite IH_hom by (assumption || lia).
      apply (f_equal2 (tens_ fuel I' H')).
      - exact (f_equal term (at_end_substitution f I false H t based)).
      - exact (f_equal term (at_end_substitution f I true H t based)).
    }
    cbn [sub_cel tens_cel hom_of term]. fold I' H' whole.
    apply (f_equal2 Cel); [exact hom_sub|].
    unfold I', H'. rewrite !generic_substitution, !shape_size_substitution,
      !generic_ctx_substitution, !shape_args_substitution.
    cbn [sub_slot I_at I_0 I_1 I_i].
    cbn [term]. rewrite subst_gencoh, subst_args_app. reflexivity.
Qed.

Lemma tens_substitution f I H p q :
  base_of H <> None ->
  sub_hom f (tens I H p q) = tens (sub_slot f I) (sub_hom f H) (sub f p) (sub f q).
Proof.
  intros based. unfold tens. rewrite subst_hom_dim.
  apply (Logic.proj1 (tensor_fuel_substitution f _)); [exact based|lia].
Qed.

Lemma at_arrow_substitution f I H t :
  base_of H <> None ->
  sub_cel f (at_arrow I (Cel H t)) =
    at_arrow (sub_slot f I) (Cel (sub_hom f H) (sub f t)).
Proof.
  intros based. unfold at_arrow. cbn [hom_of]. rewrite subst_hom_dim.
  apply (Logic.proj2 (tensor_fuel_substitution f _)); [exact based|lia].
Qed.
