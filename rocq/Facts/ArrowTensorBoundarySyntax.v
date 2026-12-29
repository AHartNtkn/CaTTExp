(* The alternating whiskerings and globular boundary of the arrow tensor. *)
From Stdlib Require Import Arith.Wf_nat Lia.
From CaTTExp.Kernel Require Import Rules.
From CaTTExp.Facts Require Import ArrowFuel CompositeBoundarySyntax
  CompositeScope CompositeTemplate WhiskScope.
Import ListNotations.

Definition arrow_tensor_endpoint_side (after : bool) r := Bool.eqb after (Nat.even r).

Definition arrow_tensor_endpoint I H (side : bool) t :=
  Cel (set_gap (I_at I) (end_hom I side H)) t.

Definition arrow_tensor_join (after : bool) m t f :=
  if after then cmp m t f else pcmp m f t.

Fixpoint arrow_tensor_pad I H (after : bool) r c : cel :=
  match r with
  | 0 => c
  | S m => arrow_tensor_join after m (arrow_tensor_pad I H (negb after) m c)
      (at_arrow I (face after m H))
  end.

Definition arrow_tensor_boundary I H p q r : cel * cel :=
  let endpoint after :=
    let side := arrow_tensor_endpoint_side after r in
    arrow_tensor_endpoint I H side (if side then q else p) in
  (cmp r (at_arrow I (face false r H)) (arrow_tensor_pad I H true r (endpoint true)),
   cmp r (arrow_tensor_pad I H false r (endpoint false)) (at_arrow I (face true r H))).

Definition arrow_tensor_face_term (target : bool) H i := if target then tgt H i else src H i.

Definition arrow_tensor_lower_row I H i : kind * tm * tm :=
  (To, src (hom_of (at_arrow I (face false i H))) i,
       tgt (hom_of (at_arrow I (face true i H))) i).

Definition arrow_tensor_sphere I H r :=
  Hom (base_of (end_hom I false H)) (I_at I) (map (arrow_tensor_lower_row I H) (seq 0 r)).

Lemma arrow_tensor_endpoint_side_next after r :
  arrow_tensor_endpoint_side after (S r) = arrow_tensor_endpoint_side (negb after) r.
Proof. unfold arrow_tensor_endpoint_side. rewrite Nat.even_succ, <- Nat.negb_even.
  destruct after, (Nat.even r); reflexivity.
Qed.

Lemma arrow_tensor_tens_zero I H p q :
  dim H = 0 -> tens I H p q = with_face (hom_of (arrow_tensor_endpoint I H false p)) To p q.
Proof. intro dim_H. unfold tens. rewrite dim_H. cbn [Nat.mul Nat.add tens_]. now rewrite dim_H. Qed.

Lemma arrow_tensor_tens_step I H p q r :
  dim H = S r ->
  let '(s,t) := arrow_tensor_boundary I H p q r in
  tens I H p q = with_face (hom_of s) To (term s) (term t).
Proof.
  intros dim_H. unfold tens.
  replace (3 * S (dim H)) with (S (2 + 3 * dim H)) by lia.
  cbn [tens_]. rewrite dim_H.
  set (n := 2 + 3 * S r).
  set (go := fix go (side : bool) (i : nat) (c : cel) :=
    match i with
    | 0 => c
    | S j => if side then cmp j (go false j c) (tens_cel n I (face true j H))
      else pcmp j (tens_cel n I (face false j H)) (go true j c)
    end).
  assert (arrow : forall i side, i <= r -> tens_cel n I (face side i H) = at_arrow I (face side i H)).
  { intros i side inside. apply tens_cel_face; [lia|]. unfold n. lia. }
  assert (pad : forall i side c, i <= r -> go side i c = arrow_tensor_pad I H side i c).
  { induction i as [|i IH]; intros side c inside; [reflexivity|].
    destruct side; cbn [go arrow_tensor_pad arrow_tensor_join negb];
      now rewrite IH, arrow by lia. }
  unfold arrow_tensor_boundary, arrow_tensor_endpoint_side, arrow_tensor_endpoint.
  destruct (Nat.even r); cbn [Bool.eqb]; fold go;
    now rewrite !pad, !arrow by lia.
Qed.

Definition arrow_tensor_tens_dimension := tens_dimension.
Definition arrow_tensor_at_arrow_dimension := at_arrow_dimension.

Lemma arrow_tensor_join_properties after m t f :
  m < dim (hom_of t) -> dim (hom_of f) = S m ->
  let H := hom_of (arrow_tensor_join after m t f) in
  dim H = dim (hom_of t) /\
  (after = true \/ S m < dim (hom_of t) ->
    base_of H = base_of (hom_of t) /\ gap_of H = gap_of (hom_of t)).
Proof.
  intros high low. cbn zeta. destruct t as [H t].
  change (m < dim H) in high.
  unfold arrow_tensor_join, cmp, pcmp. cbn [hom_of].
  destruct after; [|destruct (dim H =? S m) eqn:top].
  - rewrite composite_boundary_cmp, composite_boundary_dimension.
    split; [reflexivity|]. intros _. now split.
  - rewrite cmp_dimension, low. apply Nat.eqb_eq in top.
    split; [congruence|]. intros [same|longer]; [discriminate|lia].
  - rewrite composite_boundary_cmp, composite_boundary_dimension.
    split; [reflexivity|]. intros _. now split.
Qed.

Lemma arrow_tensor_pad_dimension I H after r c :
  r <= dim (hom_of c) -> r <= dim H ->
  dim (hom_of (arrow_tensor_pad I H after r c)) = dim (hom_of c).
Proof.
  revert after. induction r as [|r IH]; intros after enough available; [reflexivity|].
  cbn [arrow_tensor_pad].
  assert (high : r < dim (hom_of (arrow_tensor_pad I H (negb after) r c)))
    by (rewrite IH by lia; lia).
  assert (low : dim (hom_of (at_arrow I (face after r H))) = S r).
  { rewrite arrow_tensor_at_arrow_dimension. cbn [face hom_of]. rewrite upto_dimension. lia. }
  rewrite (Logic.proj1 (arrow_tensor_join_properties after r _ _ high low)).
  apply IH; lia.
Qed.

Lemma arrow_tensor_pad_shape I H after r c :
  r < dim (hom_of c) -> r <= dim H ->
  base_of (hom_of (arrow_tensor_pad I H after r c)) = base_of (hom_of c) /\
  gap_of (hom_of (arrow_tensor_pad I H after r c)) = gap_of (hom_of c).
Proof.
  revert after. induction r as [|r IH]; intros after enough available; [now split|].
  cbn [arrow_tensor_pad].
  assert (depth : dim (hom_of (arrow_tensor_pad I H (negb after) r c)) = dim (hom_of c))
    by (apply arrow_tensor_pad_dimension; lia).
  assert (low : dim (hom_of (at_arrow I (face after r H))) = S r).
  { rewrite arrow_tensor_at_arrow_dimension. cbn [face hom_of]. rewrite upto_dimension. lia. }
  assert (high : r < dim (hom_of (arrow_tensor_pad I H (negb after) r c))) by lia.
  assert (strict : S r < dim (hom_of (arrow_tensor_pad I H (negb after) r c))) by lia.
  destruct (Logic.proj2 (arrow_tensor_join_properties after r _ _ high low) (or_intror strict)) as [base gap].
  rewrite base, gap. apply IH; lia.
Qed.

Lemma arrow_tensor_nested_face H b i j :
  j < i -> face b j (upto i H) = face b j H.
Proof.
  intro below. unfold face, src, tgt. rewrite composite_nested_prefix by lia.
  cbn [upto faces]. now rewrite !nth_firstn, (Logic.proj2 (Nat.ltb_lt j i) below).
Qed.

Lemma arrow_tensor_endpoint_dimension I H b t :
  dim (hom_of (arrow_tensor_endpoint I H b t)) = dim H.
Proof. unfold arrow_tensor_endpoint. change (dim (end_hom I b H) = dim H). apply end_hom_dimension. Qed.

Lemma arrow_tensor_endpoint_face I H b i side t :
  i < dim H ->
  face b i (hom_of (arrow_tensor_endpoint I H side t)) =
  arrow_tensor_endpoint I (upto i H) side (term (at_end I side (face b i H))).
Proof.
  intros below. unfold arrow_tensor_endpoint at 1.
  change (Cel (set_gap (I_at I) (upto i (end_hom I side H)))
    (term (face b i (end_hom I side H))) =
    arrow_tensor_endpoint I (upto i H) side (term (at_end I side (face b i H)))).
  rewrite end_hom_upto, end_hom_face_term by lia. reflexivity.
Qed.

Lemma arrow_tensor_join_hom after m H t f :
  after = true \/ S m < dim H ->
  hom_of (arrow_tensor_join after m (Cel H t) f) = composite_boundary (dim H) after m H f.
Proof.
  intro enough. unfold arrow_tensor_join.
  destruct after; [reflexivity|].
  unfold pcmp. cbn [hom_of]. rewrite (Logic.proj2 (Nat.eqb_neq (dim H) (S m))) by intuition lia.
  reflexivity.
Qed.

Local Lemma tensor_join_face_raw after m H t f b i :
  m < i -> i < dim H ->
  face b i (hom_of (arrow_tensor_join after m (Cel H t) f)) =
  Cel (composite_boundary (dim H) after m (upto i H) f)
    (term (cmp_face (cmp_ (dim H)) after m i (face b i H) f)).
Proof.
  intros earlier inside.
  rewrite arrow_tensor_join_hom by (right; lia).
  unfold face at 1. rewrite composite_boundary_prefix by lia. f_equal.
  unfold src, tgt. rewrite composite_boundary_nth by lia.
  rewrite (Logic.proj2 (Nat.ltb_ge i m)), (Logic.proj2 (Nat.eqb_neq i m)) by lia.
  unfold face, src, tgt. destruct (nth i (faces H) dface) as [[k x] y].
  now destruct b.
Qed.

Lemma arrow_tensor_join_face_term after m H t f b i :
  m < i -> i < dim H -> dim (hom_of f) = S m ->
  term (face b i (hom_of (arrow_tensor_join after m (Cel H t) f))) =
  term (arrow_tensor_join after m (face b i H) f).
Proof.
  intros earlier inside low.
  rewrite tensor_join_face_raw by lia. cbn [term].
  assert (dim_face : dim (hom_of (face b i H)) = i)
    by (cbn [face hom_of]; rewrite upto_dimension; lia).
  unfold cmp_face, arrow_tensor_join, cmp.
  destruct after.
  - rewrite dim_face. apply (f_equal term), composite_fuel_stable;
      unfold composite_fuel_bound; rewrite dim_face; lia.
  - unfold pcmp. rewrite dim_face.
    destruct (i =? S m) eqn:same.
    + unfold cmp. apply (f_equal term), composite_fuel_stable;
        unfold composite_fuel_bound; rewrite low; lia.
    + apply (f_equal term), composite_fuel_stable;
        rewrite composite_fuel_bound_matched by lia; rewrite dim_face; lia.
Qed.

Lemma arrow_tensor_join_face after m H t f b i :
  S m < i -> i < dim H -> dim (hom_of f) = S m ->
  face b i (hom_of (arrow_tensor_join after m (Cel H t) f)) =
  arrow_tensor_join after m (face b i H) f.
Proof.
  intros earlier inside low.
  assert (dim_face : dim (hom_of (face b i H)) = i)
    by (cbn [face hom_of]; rewrite upto_dimension; lia).
  rewrite tensor_join_face_raw by lia.
  unfold cmp_face. destruct after.
  - change (Cel (hom_of (cmp_ (S (dim H)) true m (face b i H) f))
      (term (cmp_ (dim H) true m (face b i H) f)) = cmp m (face b i H) f).
    unfold cmp. rewrite dim_face.
    rewrite (composite_fuel_stable (S (dim H)) (S i)), (composite_fuel_stable (dim H) (S i));
      try now (unfold composite_fuel_bound; rewrite dim_face; lia).
    now destruct (cmp_ (S i) true m (face b i H) f).
  - unfold arrow_tensor_join, pcmp. rewrite dim_face, (Logic.proj2 (Nat.eqb_neq i (S m))) by lia.
    change (Cel (hom_of (cmp_ (S (dim H)) false m (face b i H) f))
      (term (cmp_ (dim H) false m (face b i H) f)) = cmp_ (S i) false m (face b i H) f).
    rewrite (composite_fuel_stable (S (dim H)) (S i)), (composite_fuel_stable (dim H) (S i));
      try now (rewrite composite_fuel_bound_matched by lia; rewrite dim_face; lia).
    now destruct (cmp_ (S i) false m (face b i H) f).
Qed.

Lemma arrow_tensor_pad_face I H after r c b i :
  r < i -> i < dim H -> dim (hom_of c) = dim H ->
  face b i (hom_of (arrow_tensor_pad I H after r c)) =
  arrow_tensor_pad I (upto i H) after r (face b i (hom_of c)).
Proof.
  revert after. induction r as [|r IH]; intros after earlier inside depth; [reflexivity|].
  cbn [arrow_tensor_pad].
  destruct (arrow_tensor_pad I H (negb after) r c) as [K u] eqn:body.
  assert (dim_K : dim K = dim H).
  { pose proof (arrow_tensor_pad_dimension I H (negb after) r c ltac:(lia) ltac:(lia)) as size.
    now rewrite body, depth in size. }
  rewrite arrow_tensor_join_face by (try lia; rewrite arrow_tensor_at_arrow_dimension; cbn [face hom_of]; rewrite upto_dimension; lia).
  rewrite <- (IH (negb after) ltac:(lia) inside depth), body.
  now rewrite arrow_tensor_nested_face by lia.
Qed.

Lemma arrow_tensor_pad_face_term I H after r c b i :
  r <= i -> i < dim H -> dim (hom_of c) = dim H ->
  term (face b i (hom_of (arrow_tensor_pad I H after r c))) =
  term (arrow_tensor_pad I (upto i H) after r (face b i (hom_of c))).
Proof.
  intros earlier inside depth. destruct r as [|r]; [reflexivity|].
  cbn [arrow_tensor_pad].
  destruct (arrow_tensor_pad I H (negb after) r c) as [K u] eqn:body.
  assert (dim_K : dim K = dim H).
  { pose proof (arrow_tensor_pad_dimension I H (negb after) r c ltac:(lia) ltac:(lia)) as size.
    now rewrite body, depth in size. }
  rewrite arrow_tensor_join_face_term by
    (try lia; rewrite arrow_tensor_at_arrow_dimension; cbn [face hom_of]; rewrite upto_dimension; lia).
  rewrite <- (arrow_tensor_pad_face I H (negb after) r c b i ltac:(lia) inside depth), body.
  now rewrite arrow_tensor_nested_face by lia.
Qed.

Local Lemma tensor_last_term H k x y b i :
  dim H = i -> term (face b i (with_face H k x y)) = if b then y else x.
Proof.
  intros <-. unfold face, src, tgt, with_face, dim. cbn [faces term].
  rewrite app_nth2 by lia. rewrite Nat.sub_diag. now destruct b.
Qed.


Lemma arrow_tensor_top_face_as_pad I H b i after :
  i < dim H ->
  let K := upto i H in let c := face b i H in let side := arrow_tensor_endpoint_side after i in
  term (face after i (hom_of (at_arrow I c))) =
  term (arrow_tensor_pad I K after i
    (arrow_tensor_endpoint I K side (term (at_end I side c)))).
Proof.
  intros inside. cbn zeta. rewrite at_arrow_hom. cbn [hom_of].
  set (K := upto i H). set (c := face b i H).
  assert (size : dim K = i) by (unfold K; rewrite upto_dimension; lia).
  set (p := term (at_end I false c)). set (q := term (at_end I true c)).
  change (term (face after i (tens I K p q)) = term (arrow_tensor_pad I K after i
    (arrow_tensor_endpoint I K (arrow_tensor_endpoint_side after i)
      (term (at_end I (arrow_tensor_endpoint_side after i) c))))).
  destruct i as [|i].
  - rewrite arrow_tensor_tens_zero by exact size.
    rewrite tensor_last_term by now rewrite arrow_tensor_endpoint_dimension.
    now destruct after.
  - rewrite (arrow_tensor_tens_step I K p q i) by exact size.
    set (B := arrow_tensor_boundary I K p q i).
    change (term (face after (S i) (with_face (hom_of (fst B)) To (term (fst B)) (term (snd B)))) =
      term (arrow_tensor_pad I K after (S i) (arrow_tensor_endpoint I K
        (arrow_tensor_endpoint_side after (S i)) (term (at_end I (arrow_tensor_endpoint_side after (S i)) c))))).
    assert (base_size : dim (hom_of (fst B)) = S i).
    { unfold B, arrow_tensor_boundary. cbn [fst]. rewrite cmp_dimension, arrow_tensor_at_arrow_dimension.
      cbn [face hom_of]. rewrite upto_dimension. lia. }
    rewrite tensor_last_term by exact base_size.
    rewrite arrow_tensor_endpoint_side_next. destruct after;
      unfold B, arrow_tensor_boundary; cbn [fst snd negb arrow_tensor_pad arrow_tensor_join].
    + now destruct (arrow_tensor_endpoint_side false i).
    + unfold pcmp.
      rewrite arrow_tensor_pad_dimension, arrow_tensor_endpoint_dimension, size
        by (try rewrite arrow_tensor_endpoint_dimension; lia).
      rewrite Nat.eqb_refl. now destruct (arrow_tensor_endpoint_side true i).
Qed.

Lemma arrow_tensor_pad_top_face I H after i t b :
  i < dim H ->
  let z := arrow_tensor_endpoint_side after i in
  let K := hom_of (arrow_tensor_pad I H after i (arrow_tensor_endpoint I H z t)) in
  arrow_tensor_face_term b K i =
    arrow_tensor_face_term after (hom_of (at_arrow I (face b i H))) i.
Proof.
  intros inside. cbn zeta.
  change (term (face b i (hom_of (arrow_tensor_pad I H after i
    (arrow_tensor_endpoint I H (arrow_tensor_endpoint_side after i) t)))) =
    term (face after i (hom_of (at_arrow I (face b i H))))).
  rewrite arrow_tensor_pad_face_term by (try rewrite arrow_tensor_endpoint_dimension; lia).
  rewrite arrow_tensor_endpoint_face by lia. symmetry. now apply arrow_tensor_top_face_as_pad.
Qed.

Lemma arrow_tensor_pad_step_join I H after m t :
  m < dim H ->
  let z := arrow_tensor_endpoint_side after (S m) in
  arrow_tensor_face_term after (hom_of (arrow_tensor_pad I H (negb after) m
    (arrow_tensor_endpoint I H z t))) m =
  arrow_tensor_face_term (negb after) (hom_of (at_arrow I (face after m H))) m.
Proof.
  intros inside. cbn zeta. rewrite arrow_tensor_endpoint_side_next.
  now apply arrow_tensor_pad_top_face.
Qed.
