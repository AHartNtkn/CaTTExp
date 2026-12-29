(* Substitution through the construction of the arrow term and its contraction data. *)
From Stdlib Require Import Lia.
From CaTTExp.Kernel Require Import Rules.
From CaTTExp.Facts Require Import ArrowMoveScope CompositeScope CompositionSubstitution
  ConeSubstitution NamedTermSubstitution SourceSubstitution StructureSourceSubstitution
  WhiskScope WhiskSubstitution.
Import ListNotations.

(* Tensor and endpoint comparisons. *)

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

(* The move between the endpoint comparisons. *)

Local Lemma view_weakened_move_base H :
  base_of H <> None -> base_of (view (wk_ty 2 (ty_of H))) <> None.
Proof.
  unfold wk_ty. rewrite ArrowMoveScope.view_ren_base, view_ty_of_base.
  now destruct (base_of H) as [[Xs Z]|].
Qed.

Local Lemma move_motive_substitution f n H x y :
  base_of H <> None ->
  sub_ty (up_sub 2 f) (ty_of (tens (the_I n) (view (wk_ty 2 (ty_of H))) x y)) =
  ty_of (tens (the_I n) (view (wk_ty 2 (ty_of (sub_hom f H))))
    (sub (up_sub 2 f) x) (sub (up_sub 2 f) y)).
Proof.
  intros based.
  rewrite <- ty_of_substitution, tens_substitution by now apply view_weakened_move_base.
  rewrite subst_the_I, <- view_substitution, subst_wk_ty, ty_of_substitution.
  reflexivity.
Qed.

Local Lemma con_eq_substitution f H H' left u C C' p p' y c :
  sub_hom f H = H' ->
  sub_ty (up_sub 2 f) (C (var 1)) = C' (var 1) ->
  sub f p = p' ->
  sub f (con_eq H left u C p y c) =
  con_eq H' left (sub f u) C' p' (sub f y) (sub f c).
Proof.
  intros <- motive <-.
  change (con (ePt left (gap_of H) (sub_ty f (ty_of H)) (sub f u))
    (sub_ty (up_sub 2 f) (C (var 1))) (sub f p) [sub f c; sub f y] =
    con_eq (sub_hom f H) left (sub f u) C' (sub f p) (sub f y) (sub f c)).
  now rewrite motive, <- ty_of_substitution.
Qed.

Lemma mv_substitution f n H a b a' b' m k l :
  base_of H <> None ->
  sub f (mv n H a b a' b' m k l) =
  mv n (sub_hom f H) (sub f a) (sub f b) (sub f a') (sub f b') (sub f m) (sub f k) (sub f l).
Proof.
  intros based.
  unfold mv.
  change (faces (sub_hom f H)) with (map (NamedTermSubstitution.subst_face f) (faces H)).
  destruct (faces H) as [|[[kind left] right] rest]; cbn [map NamedTermSubstitution.subst_face].
  - assert (endpoint :
      hom_of (at_end (the_I n) false (Cel (sub_hom f H) (var 0))) =
      sub_hom f (hom_of (at_end (the_I n) false (Cel H (var 0))))).
    { change (end_hom (the_I n) false (sub_hom f H) = sub_hom f (end_hom (the_I n) false H)).
      symmetry. now rewrite end_hom_substitution, subst_the_I. }
    rewrite !endpoint.
    rewrite !generic_substitution, !generic_ctx_substitution, !shape_size_substitution,
      !shape_args_substitution, WhiskSubstitution.input_length_substitution.
    rewrite subst_gencoh, subst_args_app. reflexivity.
  - assert (endpoint : forall side,
      sub_hom f (set_gap n (end_hom (the_I n) side H)) =
      set_gap n (end_hom (the_I n) side (sub_hom f H))).
    { intro side. now rewrite subst_hom_set_gap, end_hom_substitution, subst_the_I by exact based. }
    apply con_eq_substitution; [apply endpoint| |].
    + now rewrite move_motive_substitution, sub_wk_ambient by exact based.
    + apply con_eq_substitution; [apply endpoint| |reflexivity].
      now rewrite move_motive_substitution, sub_wk_ambient by exact based.
Qed.

(* The arrow term rule and its contraction data. *)

Definition sub_arrow_faces f (bs : list (tm * tm)) :=
  map (fun b => (sub f (fst b), sub f (snd b))) bs.

Lemma arr_hom_substitution f Xs Ys A bs :
  sub_hom f (arr_hom Xs Ys A bs) =
    arr_hom (sub_args f Xs) (sub_args f Ys) (sub f A) (sub_arrow_faces f bs).
Proof.
  assert (len : length (sub_args f Xs) = length Xs) by apply length_map.
  unfold arr_hom, sub_hom. cbn [base_of gap_of faces option_map].
  rewrite subst_args_app, len.
  f_equal.
  unfold sub_arrow_faces. rewrite !map_map. apply map_ext. now intros [t u].
Qed.

Local Lemma arr_end_substitution f n H b :
  base_of H <> None -> sub_hom f (arr_end n H b) = arr_end n (sub_hom f H) b.
Proof.
  intros based. unfold arr_end.
  now rewrite subst_hom_set_gap, end_hom_substitution, subst_the_I.
Qed.

Local Lemma at_end_term_substitution f n H b t :
  base_of H <> None ->
  sub f (term (at_end (the_I n) b (Cel H t))) =
    term (at_end (the_I n) b (Cel (sub_hom f H) (sub f t))).
Proof.
  intros based. pose proof (f_equal term (at_end_substitution f (the_I n) b H t based)) as same.
  now rewrite subst_the_I in same.
Qed.

Local Lemma at_arrow_term_substitution f n H t :
  base_of H <> None ->
  sub f (term (at_arrow (the_I n) (Cel H t))) =
    term (at_arrow (the_I n) (Cel (sub_hom f H) (sub f t))).
Proof.
  intros based. pose proof (f_equal term (at_arrow_substitution f (the_I n) H t based)) as same.
  now rewrite subst_the_I in same.
Qed.

Lemma arr_part_substitution f Xs Ys A bs p q r i c k0 k1 :
  sub_ty f (arr_part Xs Ys A bs p q r i c k0 k1) =
    arr_part (sub_args f Xs) (sub_args f Ys) (sub f A) (sub_arrow_faces f bs)
      (sub f p) (sub f q) (sub f r) i (sub f c) (sub f k0) (sub f k1).
Proof.
  unfold arr_part. cbn zeta.
  assert (len : length (sub_args f Xs) = length Xs) by apply length_map.
  rewrite len, <- arr_hom_substitution.
  set (H := arr_hom Xs Ys A bs).
  assert (based : base_of H <> None) by discriminate.
  destruct i as [|[|[|i]]].
  - symmetry. apply ty_of_substitution.
  - rewrite subst_eqT, <- ty_of_substitution, arr_end_substitution, at_end_term_substitution
      by exact based. reflexivity.
  - rewrite subst_eqT, <- ty_of_substitution, arr_end_substitution, at_end_term_substitution
      by exact based. reflexivity.
  - rewrite subst_eq_, tens_substitution, mv_substitution,
      !at_end_term_substitution, at_arrow_term_substitution by exact based.
    now rewrite subst_the_I.
Qed.

Local Lemma arrow_row_hom_types f n H p q :
  base_of H <> None ->
  sub_ty f (ty_of H) = ty_of (sub_hom f H) /\
  sub_ty f (ty_of (arr_end n H false)) = ty_of (arr_end n (sub_hom f H) false) /\
  sub_ty f (ty_of (arr_end n H true)) = ty_of (arr_end n (sub_hom f H) true) /\
  sub_ty f (ty_of (tens (the_I n) H p q)) =
    ty_of (tens (the_I n) (sub_hom f H) (sub f p) (sub f q)).
Proof.
  intros based. rewrite <- !ty_of_substitution.
  rewrite !arr_end_substitution, tens_substitution by exact based.
  now rewrite subst_the_I.
Qed.

Local Lemma arrow_premises_substitution Γ Δ f Xs Ys A bs p q r :
  let H := arr_hom Xs Ys A bs in let n := length Xs in
  let H' := arr_hom (sub_args f Xs) (sub_args f Ys) (sub f A) (sub_arrow_faces f bs) in
  let n' := length (sub_args f Xs) in
  map (substitute_local_judgment Δ f)
    [j_ty Γ (ty_of H); j_tm Γ p (ty_of (arr_end n H false));
     j_tm Γ q (ty_of (arr_end n H true)); j_tm Γ r (ty_of (tens (the_I n) H p q))] =
  map Some
    [j_ty Δ (ty_of H'); j_tm Δ (sub f p) (ty_of (arr_end n' H' false));
     j_tm Δ (sub f q) (ty_of (arr_end n' H' true));
     j_tm Δ (sub f r) (ty_of (tens (the_I n') H' (sub f p) (sub f q)))].
Proof.
  cbn zeta. cbn [map substitute_local_judgment].
  assert (len : length (sub_args f Xs) = length Xs) by apply length_map.
  rewrite len, <- arr_hom_substitution.
  destruct (arrow_row_hom_types f (length Xs) (arr_hom Xs Ys A bs) p q ltac:(discriminate))
    as (hom & source & target & tensor).
  now rewrite hom, source, target, tensor.
Qed.

Theorem arrow_row_substitution Σ Γ Δ f Xs Ys A bs p q r i :
  local_row_substitution Σ Γ Δ f (arr Xs Ys A bs p q r i).
Proof.
  unfold local_row_substitution.
  change (sub f (arr Xs Ys A bs p q r i)) with
    (arr (sub_args f Xs) (sub_args f Ys) (sub f A) (sub_arrow_faces f bs) (sub f p) (sub f q) (sub f r) i).
  intros ps C row. cbn [rule_tm] in row |- *.
  destruct (i <? 4); [|discriminate].
  injection row as <- <-. rewrite arr_part_substitution. eexists. split; [reflexivity|].
  exact (arrow_premises_substitution Γ Δ f Xs Ys A bs p q r).
Qed.

Local Lemma subst_arrow_weakened_faces f n bs :
  sub_arrow_faces (up_sub n f) (wkp n bs) = wkp n (sub_arrow_faces f bs).
Proof.
  unfold sub_arrow_faces, wkp. rewrite !map_map. apply map_ext.
  intros [t u]. cbn [fst snd]. now rewrite !sub_wk_ambient.
Qed.

Local Lemma subst_arrow_local_var f n i :
  i < n -> sub (up_sub n f) (var i) = var i.
Proof.
  intros bound. change (up_sub n f i = var i). unfold up_sub.
  now rewrite (Logic.proj2 (Nat.ltb_lt i n) bound).
Qed.

Local Lemma arrow_telescope_part_substitution f n Xs Ys A bs p q r :
  sub_ty (up_sub n f) (arr_part (wks n Xs) (wks n Ys) (wk n A) (wkp n bs)
    (wk n p) (wk n q) (wk n r) n (var (n - 1)) (var (n - 2)) (var (n - 3))) =
  arr_part (wks n (sub_args f Xs)) (wks n (sub_args f Ys)) (wk n (sub f A))
    (wkp n (sub_arrow_faces f bs)) (wk n (sub f p)) (wk n (sub f q)) (wk n (sub f r)) n
    (var (n - 1)) (var (n - 2)) (var (n - 3)).
Proof.
  rewrite arr_part_substitution, !sub_wk_ambient, subst_arrow_weakened_faces.
  unfold wks. rewrite !subst_wk_args.
  destruct n as [|[|[|n]]]; try reflexivity.
  all: now rewrite ?subst_arrow_local_var by lia.
Qed.

Theorem arrow_contraction_substitution Γ Δ f Xs Ys A bs p q r :
  local_contraction_substitution Γ Δ f (eArr Xs Ys A bs p q r).
Proof.
  unfold local_contraction_substitution.
  change (sub_tel f (eArr Xs Ys A bs p q r)) with
    (eArr (sub_args f Xs) (sub_args f Ys) (sub f A) (sub_arrow_faces f bs) (sub f p) (sub f q) (sub f r)).
  cbn [contracts_to option_map premises telescope point_].
  apply (f_equal (@Some _)). apply (f_equal2 (@Datatypes.pair _ _)); [apply (f_equal2 (@Datatypes.pair _ _))|].
  - exact (arrow_premises_substitution Γ Δ f Xs Ys A bs p q r).
  - cbn [sub_ctx map length]. now rewrite !arrow_telescope_part_substitution.
  - unfold sub_args at 1. rewrite map_map. apply map_ext. reflexivity.
Qed.
