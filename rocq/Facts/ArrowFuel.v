(* Fuel bounds for the named arrow constructions. *)
From Stdlib Require Import Lia.
From CaTTExp.Kernel Require Import Named.
From CaTTExp.Facts Require Import CompositeScope MorphismWhiskScope WhiskScope.
Import ListNotations.

Theorem tensor_fuel_stable fuel :
  (forall more I H p q, 2 * dim H < fuel -> 2 * dim H < more ->
    tens_ fuel I H p q = tens_ more I H p q) /\
  (forall more I c, S (2 * dim (hom_of c)) < fuel -> S (2 * dim (hom_of c)) < more ->
    tens_cel fuel I c = tens_cel more I c).
Proof.
  induction fuel as [|fuel [IH_hom IH_cel]]; [split; intros; lia|].
  split.
  - intros [|more] I H p q enough enough_more; [lia|].
    cbn [tens_]. destruct (dim H) as [|d] eqn:depth; [reflexivity|].
    assert (edge : forall i b, i < dim H ->
      tens_cel fuel I (face b i H) = tens_cel more I (face b i H)).
    { intros i b inside. apply IH_cel; cbn [face hom_of]; rewrite upto_dimension; lia. }
    set (boundary := fun count => fix go (l : bool) (j : nat) (c : cel) : cel :=
      match j with
      | 0 => c
      | S i => if l then cmp i (go false i c) (tens_cel count I (face true i H))
                    else pcmp i (tens_cel count I (face false i H)) (go true i c)
      end).
    assert (boundary_stable : forall j l c, j < dim H ->
      boundary fuel l j c = boundary more l j c).
    { induction j as [|i IH]; intros l c inside; [reflexivity|].
      destruct l; cbn [boundary]; now rewrite IH, edge by lia. }
    fold boundary. destruct (Nat.even d); cbn zeta;
      now rewrite !boundary_stable, !edge by lia.
  - intros [|more] I c enough enough_more; [lia|].
    cbn [tens_cel].
    rewrite (IH_hom more I) by lia.
    rewrite (IH_hom more (Slot _ _ _ _ _)) by (cbn [hom_of]; rewrite ?generic_dimension; lia).
    reflexivity.
Qed.

Lemma arrow_selected_face_dim H j b :
  j <= dim H -> dim (hom_of (face b j H)) = j.
Proof. intros bound. cbn [face hom_of]. rewrite upto_dimension. lia. Qed.

Lemma tensor_fuel_dimension fuel :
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
    + assert (face_dim : dim (hom_of (face false d H)) = d) by (apply arrow_selected_face_dim; lia).
      destruct (Nat.even d); cbn beta iota zeta;
        rewrite with_face_dimension, cmp_dimension; f_equal;
        rewrite IH_cel by (rewrite face_dim; lia); now rewrite face_dim.
  - intros I [H t] enough. cbn [tens_cel hom_of].
    apply IH_hom. cbn [hom_of] in enough. lia.
Qed.

Lemma tens_dimension I H p q : dim (tens I H p q) = S (dim H).
Proof. unfold tens. apply (Logic.proj1 (tensor_fuel_dimension _)); lia. Qed.

Lemma at_arrow_hom I c :
  hom_of (at_arrow I c) =
    tens I (hom_of c) (term (at_end I false c)) (term (at_end I true c)).
Proof.
  unfold at_arrow, tens.
  replace (3 * S (dim (hom_of c))) with (S (2 + 3 * dim (hom_of c))) at 1 by lia.
  cbn [tens_cel hom_of]. apply (Logic.proj1 (tensor_fuel_stable _)); lia.
Qed.

Lemma at_arrow_dimension I c :
  dim (hom_of (at_arrow I c)) = S (dim (hom_of c)).
Proof. rewrite at_arrow_hom. apply tens_dimension. Qed.

Lemma tens_cel_face fuel I H b i :
  i < dim H -> 2 * dim H <= fuel ->
  tens_cel fuel I (face b i H) = at_arrow I (face b i H).
Proof.
  intros inside enough. unfold at_arrow.
  apply (Logic.proj2 (tensor_fuel_stable fuel)); cbn [face hom_of];
    rewrite upto_dimension; lia.
Qed.

Local Lemma whisk_hom_ext ps q H up up' :
  (forall i s, i < dim H -> up i s = up' i s) ->
  whisk_hom up ps q H = whisk_hom up' ps q H.
Proof.
  intros same. unfold whisk_hom. f_equal.
  apply map_ext_in. intros [i [[k s] t]] present.
  apply in_combine_l, in_seq in present as [_ inside].
  now rewrite !same by lia.
Qed.

Lemma whisk_no_post_fuel_stable fuel more ps H t :
  dim H < fuel -> dim H < more ->
  whisk_ fuel ps None (Cel H t) = whisk_ more ps None (Cel H t).
Proof.
  revert more ps H t.
  induction fuel as [|fuel IH]; [intros; lia|].
  intros [|more] ps H t enough enough_more; [lia|].
  destruct (trivial ps None) eqn:trivial_case.
  { cbn [whisk_]. now rewrite trivial_case. }
  destruct (plug_obs (S (length (inputs H))) ps) as [[D1 qs] o1] eqn:objects.
  destruct (plug_maps o1 0 qs) as [[D3 rs] o3] eqn:maps.
  rewrite !(MorphismWhiskScope.no_post_whisk_step _ H t ps D1 qs o1 D3 rs o3 trivial_case objects maps).
  set (G := numbered_hom H o3).
  assert (prefix : forall K qs i s, dim K = dim H -> i < dim K ->
    term (whisk_ fuel qs None (Cel (upto i K) s)) =
      term (whisk_ more qs None (Cel (upto i K) s))).
  { intros K plugs i s same inside. f_equal. apply IH; rewrite upto_dimension; lia. }
  apply (f_equal2 Cel).
  - apply whisk_hom_ext. exact (fun i s => prefix H ps i s eq_refl).
  - f_equal. f_equal. apply whisk_hom_ext. exact (fun i s => prefix G rs i s (numbered_dimension H o3)).
Qed.

Local Definition endpoint_plugs I (b : bool) H :=
  one_plug (I_at I) (length (inputs H) - S (I_at I)) [] (if b then I_1 I else I_0 I).

Local Lemma at_end_hom_whisk I b H t :
  hom_of (at_end I b (Cel H t)) =
    whisk_hom (fun i s => term (at_end I b (Cel (upto i H) s)))
      (endpoint_plugs I b H) None H.
Proof.
  change (hom_of (whisk_ (S (S (dim H))) (endpoint_plugs I b H) None (Cel H t)) =
    whisk_hom (fun i s => term (at_end I b (Cel (upto i H) s))) (endpoint_plugs I b H) None H).
  unfold endpoint_plugs at 1. rewrite whisk_one_step. cbn [hom_of]. fold (endpoint_plugs I b H).
  apply whisk_hom_ext. intros i s inside.
  change (term (whisk_ (S (dim H)) (endpoint_plugs I b H) None (Cel (upto i H) s)) =
    term (whisk_ (S (S (dim (upto i H)))) (endpoint_plugs I b H) None (Cel (upto i H) s))).
  f_equal. apply whisk_no_post_fuel_stable; rewrite upto_dimension; lia.
Qed.

Lemma at_end_hom_independent I b H t :
  hom_of (at_end I b (Cel H t)) = end_hom I b H.
Proof. unfold end_hom. now rewrite !at_end_hom_whisk. Qed.

Local Lemma end_hom_whisk I b H :
  end_hom I b H =
    whisk_hom (fun i s => term (at_end I b (Cel (upto i H) s)))
      (endpoint_plugs I b H) None H.
Proof. unfold end_hom. apply at_end_hom_whisk. Qed.

Lemma end_hom_face_term I b side H i :
  i < dim H -> term (face side i (end_hom I b H)) = term (at_end I b (face side i H)).
Proof.
  intros inside. unfold face, src, tgt. cbn [term]. rewrite end_hom_whisk. cbn [whisk_hom faces].
  set (up := fun j k => term (at_end I b (Cel (upto j H) k))).
  set (lift_face := fun (p : nat * (kind * tm * tm)) => let '(j,(k,s,t)) := p in (k, up j s, up j t)).
  change ((if side then snd (nth i (map lift_face (combine (seq 0 (dim H)) (faces H))) dface)
    else snd (fst (nth i (map lift_face (combine (seq 0 (dim H)) (faces H))) dface))) =
    term (at_end I b (Cel (upto i H)
      (if side then snd (nth i (faces H) dface) else snd (fst (nth i (faces H) dface)))))).
  replace (nth i (map lift_face (combine (seq 0 (dim H)) (faces H))) dface)
    with (lift_face (i, nth i (faces H) dface)).
  - destruct (nth i (faces H) dface) as [[k s] t]. now destruct side.
  - rewrite (@nth_indep _ (map lift_face (combine (seq 0 (dim H)) (faces H)))
      i dface (lift_face (0,dface))) by
      (rewrite length_map, length_combine, length_seq; unfold dim in *; lia).
    rewrite map_nth, combine_nth by (rewrite length_seq; reflexivity).
    now rewrite seq_nth by exact inside.
Qed.

Local Lemma firstn_indexed {A} (xs : list A) i start :
  i <= length xs ->
  firstn i (combine (seq start (length xs)) xs) =
    combine (seq start i) (firstn i xs).
Proof.
  revert xs start. induction i as [|i IH]; intros [|x xs] start enough;
    cbn [firstn seq combine length] in *; try reflexivity; try lia.
  f_equal. apply IH. lia.
Qed.

(* A bare map has no gap. Align the gaps before comparing the homs. *)
Lemma end_hom_upto I b H i g :
  i <= dim H ->
  set_gap g (upto i (end_hom I b H)) = set_gap g (end_hom I b (upto i H)).
Proof.
  intros inside. rewrite !end_hom_whisk.
  unfold set_gap, whisk_hom. cbn [upto base_of faces]. f_equal.
  rewrite firstn_map. unfold dim at 1. rewrite firstn_indexed by exact inside.
  rewrite (upto_dimension i H), Nat.min_l by exact inside.
  apply map_ext_in. intros [j [[k s] t]] present.
  apply in_combine_l, in_seq in present as [_ bound].
  assert (same : upto j (upto i H) = upto j H).
  { unfold upto. cbn [base_of gap_of faces]. now rewrite firstn_firstn, Nat.min_l by lia. }
  now rewrite same.
Qed.
