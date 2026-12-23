(* The algebra of values of notes/drafts/surface-normal-form-converse.md §1.

   A cell of dimension n is a value of NormalForm.v together with its boundary, which is
   written out: a source and a target in every dimension below n. It is [good] when every
   value has the dimension of its place, and an identity has the cell it is the identity of
   as source and target. Composites and identities are computed face by face, so no typing
   of formal words is needed.

   Proved: composites and identities of good cells are good ([join_good], [unit_good]), and
   they satisfy (A), (U), the whisker laws for identities, and (D₀) ([join_assoc],
   [join_unit_left], [join_unit_right], [join_whisker_right], [join_whisker_left],
   [join_distribute_left], [join_distribute_right]). *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Import Surface.NormalForm.
Import ListNotations.

Section Values.
Context {Atom : Type}.
Local Abbreviation value := (@value Atom).
(* The boundary, from dimension 0 up, and the cell *)
Definition sphere : Type := list (value * value).
Definition cell : Type := sphere * value.
Definition cdim (c : cell) := length (fst c).
Definition side (l : bool) (x : value * value) := if l then snd x else fst x.
(* The face of dimension j. From the dimension of c on, it is c. *)
Definition at_ (c : cell) l j : value := match nth_error (fst c) j with Some x => side l x | None => snd c end.
Definition build n (f : bool -> nat -> value) : cell := (map (fun j => (f false j, f true j)) (List.seq 0 n), f false n).

Lemma build_dim n f : cdim (build n f) = n.
Proof. unfold cdim, build. cbn [fst]. now rewrite length_map, length_seq. Qed.
Lemma at_build n f l j : at_ (build n f) l j = if j <? n then f l j else f false n.
Proof.
  unfold at_, build. cbn [fst snd]. rewrite nth_error_map. destruct (Nat.ltb_spec j n) as [lt|ge].
  - rewrite (nth_error_nth' _ 0) by now rewrite length_seq. rewrite seq_nth by exact lt. now destruct l.
  - now rewrite (proj2 (nth_error_None _ _)) by now rewrite length_seq.
Qed.
Lemma at_top c l j : cdim c <= j -> at_ c l j = snd c.
Proof. intros le. unfold at_. now rewrite (proj2 (nth_error_None _ _) le). Qed.
Lemma cell_ext c d : cdim c = cdim d -> (forall l j, j <= cdim c -> at_ c l j = at_ d l j) -> c = d.
Proof.
  destruct c as [p v], d as [q w]. unfold cdim. cbn [fst]. intros len same.
  assert (v = w) as <-.
  { specialize (same false (length p) (le_n _)). rewrite !at_top in same by (unfold cdim; cbn; lia). exact same. }
  f_equal. apply nth_error_ext. intros j. destruct (Nat.lt_ge_cases j (length p)) as [lt|ge].
  - pose proof (same false j ltac:(lia)) as a. pose proof (same true j ltac:(lia)) as b. unfold at_ in a, b. cbn [fst] in a, b.
    destruct (nth_error p j) as [[x y]|] eqn:e; [|apply nth_error_None in e; lia].
    destruct (nth_error q j) as [[x' y']|] eqn:e'; [|apply nth_error_None in e'; lia]. cbn in a, b. now subst.
  - now rewrite !(proj2 (nth_error_None _ _)) by lia.
Qed.

(* ** Good cells *)
Definition good (c : cell) : Prop :=
  (forall l j, j <= cdim c -> vdim (at_ c l j) = j) /\
  (forall l j w, S j <= cdim c -> at_ c l (S j) = Unit w -> forall l', at_ c l' j = w).
Lemma good_dim c l j : good c -> vdim (at_ c l j) = Nat.min j (cdim c).
Proof.
  intros [d _]. destruct (Nat.le_gt_cases j (cdim c)); [rewrite d by lia; lia|].
  rewrite at_top, <- (at_top c l (cdim c)), d by lia. lia.
Qed.
(* An identity on the target of a lower dimension can be removed on the right, and one on the source on the left *)
Lemma cancel_right c l l' j k : good c -> k < j -> j <= cdim c -> cmp (at_ c l j) (Unit (at_ c l' k)) = at_ c l j.
Proof.
  intros g. revert l. induction j as [|j IH]; intros l lt le; [lia|]. pose proof (good_dim c l (S j) g) as dj. pose proof (good_dim c l' k g) as dk.
  destruct (at_ c l (S j)) as [x|p s|w] eqn:e; cbn [vdim] in dj.
  - lia.
  - apply cmp_word_small. cbn [vdim]. lia.
  - pose proof (proj2 g l j w ltac:(lia) e) as below. destruct (Nat.eq_dec k j) as [->|ne].
    + rewrite (below l'). apply cmp_left_small. lia.
    + rewrite cmp_left_big by (cbn [vdim]; lia). f_equal. rewrite <- (below l). apply IH; lia.
Qed.
Lemma cancel_left c l l' j k : good c -> k < j -> j <= cdim c -> cmp (Unit (at_ c l' k)) (at_ c l j) = at_ c l j.
Proof. intros g lt le. apply cmp_left_small. cbn [vdim]. rewrite !good_dim by exact g. lia. Qed.

(* ** Identities and composites *)
Definition unit (c : cell) : cell := (fst c ++ [(snd c, snd c)], Unit (snd c)).
Lemma unit_dim c : cdim (unit c) = S (cdim c).
Proof. unfold cdim, unit. cbn [fst]. rewrite length_app. cbn. lia. Qed.
Lemma at_unit c l j : at_ (unit c) l j = if j <=? cdim c then at_ c l j else Unit (snd c).
Proof.
  unfold at_, unit. cbn [fst snd]. destruct (Nat.leb_spec j (cdim c)) as [le|gt]; unfold cdim in *.
  - destruct (Nat.eq_dec j (length (fst c))) as [->|ne].
    + rewrite nth_error_app2, Nat.sub_diag by lia. cbn. rewrite (proj2 (nth_error_None _ _)) by lia. now destruct l.
    + rewrite nth_error_app1 by lia. destruct (nth_error (fst c) j) eqn:h; [reflexivity|]. apply nth_error_None in h. lia.
  - now rewrite (proj2 (nth_error_None _ _)) by (rewrite length_app; cbn; lia).
Qed.
Lemma unit_good c : good c -> good (unit c).
Proof.
  intros g. split.
  - intros l j. rewrite unit_dim, at_unit. intros le. destruct (Nat.leb_spec j (cdim c)); [now apply g|]. cbn [vdim].
    rewrite <- (at_top c l (cdim c)), good_dim by auto. lia.
  - intros l j w. rewrite unit_dim, at_unit. intros le e l'. rewrite at_unit, (proj2 (Nat.leb_le j (cdim c))) by lia.
    destruct (Nat.leb_spec (S j) (cdim c)); [now apply (proj2 g l)|]. injection e as <-. apply at_top. lia.
Qed.
Definition join k (c d : cell) : cell := build (Nat.max (cdim c) (cdim d)) (fun l j =>
  if j <? k then at_ c l j else if j =? k then (if l then at_ d true k else at_ c false k) else cmp (at_ c l j) (at_ d l j)).
Definition meet k (c d : cell) : Prop := (forall l j, j < k -> at_ c l j = at_ d l j) /\ at_ c true k = at_ d false k.
Definition composable k (c d : cell) : Prop := k < cdim c /\ k < cdim d /\ (cdim c = S k \/ cdim d = S k).
Lemma join_dim k c d : cdim (join k c d) = Nat.max (cdim c) (cdim d). Proof. apply build_dim. Qed.
Lemma at_join k c d l j : composable k c d ->
  at_ (join k c d) l j = if j <? k then at_ c l j else if j =? k then (if l then at_ d true k else at_ c false k) else cmp (at_ c l j) (at_ d l j).
Proof.
  intros (a & b & _). unfold join. rewrite at_build. destruct (Nat.ltb_spec j (Nat.max (cdim c) (cdim d))) as [lt|ge]; [reflexivity|].
  rewrite !(proj2 (Nat.ltb_ge _ k)), !(proj2 (Nat.eqb_neq _ k)) by lia. now rewrite !(at_top c), !(at_top d) by lia.
Qed.
Lemma join_top k c d : composable k c d -> snd (join k c d) = cmp (snd c) (snd d).
Proof.
  intros (a & b & e). unfold join, build. cbn [snd]. rewrite !(proj2 (Nat.ltb_ge _ k)), !(proj2 (Nat.eqb_neq _ k)) by lia. now rewrite !at_top by lia.
Qed.
Local Ltac places := repeat match goal with
  | |- context [?i <? ?j] => destruct (Nat.ltb_spec i j); try lia
  | |- context [?i =? ?j] => destruct (Nat.eqb_spec i j); try lia
  | |- context [?i <=? ?j] => destruct (Nat.leb_spec i j); try lia end.

Lemma join_good k c d : good c -> good d -> composable k c d -> meet k c d -> good (join k c d).
Proof.
  intros gc gd on [low same]. pose proof on as (a & b & e). split.
  - intros l j. rewrite join_dim, at_join by exact on. intros le. places.
    + rewrite good_dim by exact gc. lia.
    + destruct l; rewrite good_dim by assumption; lia.
    + rewrite vdim_cmp; rewrite ?good_dim by assumption; lia.
  - intros l j w. rewrite join_dim, at_join by exact on. intros le. destruct (Nat.ltb_spec (S j) k) as [lt|ge].
    { intros u l'. rewrite at_join by exact on. places. apply (proj2 gc l); [lia|exact u]. }
    destruct (Nat.eqb_spec (S j) k) as [eq|ne].
    { intros u l'. rewrite at_join by exact on. places. destruct l; [rewrite low by lia; apply (proj2 gd true)|apply (proj2 gc false)]; try lia; now rewrite eq. }
    intros u l'. rewrite at_join by exact on.
    pose proof (good_dim c l (S j) gc) as dc. pose proof (good_dim d l (S j) gd) as dd.
    (* The faces of an identity among the factors *)
    assert (uc : forall v, at_ c l (S j) = Unit v -> S j <= cdim c -> forall l', at_ c l' j = v) by (intros v h le'; now apply (proj2 gc l)).
    assert (ud : forall v, at_ d l (S j) = Unit v -> S j <= cdim d -> forall l', at_ d l' j = v) by (intros v h le'; now apply (proj2 gd l)).
    destruct (Nat.eq_dec j k) as [->|above].
    { (* both factors have dimension k + 1 here *)
      places. destruct (at_ c l (S k)) as [x|p s|v] eqn:ec; cbn [vdim] in dc; [lia| |].
      - destruct (at_ d l (S k)) as [y|q t|v'] eqn:ed; cbn [vdim] in dd; [lia| |].
        + destruct (cmp_words p s q t) as (n0 & u0 & h0). rewrite h0 in u. discriminate.
        + rewrite cmp_word_small in u by (cbn [vdim]; lia). discriminate.
      - rewrite cmp_left_small in u by (cbn [vdim] in *; lia). pose proof (uc v eq_refl ltac:(lia)) as fc. pose proof (ud w u ltac:(lia)) as fd.
        destruct l'; [apply fd|]. rewrite (fc false), <- (fc true), same. apply fd. }
    places. destruct (Nat.le_gt_cases (S j) (cdim c)) as [lc|sc].
    + destruct (Nat.le_gt_cases (S j) (cdim d)) as [ld|sd]; [lia|].
      (* d is the lower factor *)
      assert (dk : cdim d = S k) by lia. rewrite (at_top d l') by lia. rewrite (at_top d l) in u by lia. rewrite (at_top d l), <- (at_top d l (cdim d)), good_dim in dd by (auto; lia).
      assert (vd : vdim (snd d) = S k) by (rewrite <- (at_top d l (cdim d)), good_dim by auto; lia).
      destruct (at_ c l (S j)) as [x|p s|v] eqn:ec; cbn [vdim] in dc; [lia| |].
      * destruct (snd d) as [y|q t|v'] eqn:ed; cbn [vdim] in vd; [lia| |].
        -- destruct (cmp_words p s q t) as (n0 & u0 & h0). rewrite h0 in u. discriminate.
        -- rewrite cmp_word_small in u by (cbn [vdim]; lia). discriminate.
      * rewrite cmp_left_big in u by lia. injection u as <-. now rewrite (uc v eq_refl lc).
    + destruct (Nat.le_gt_cases (S j) (cdim d)) as [ld|sd]; [|lia].
      assert (ck : cdim c = S k) by lia. rewrite (at_top c l') by lia. rewrite (at_top c l) in u by lia.
      assert (vc : vdim (snd c) = S k) by (rewrite <- (at_top c l (cdim c)), good_dim by auto; lia).
      destruct (at_ d l (S j)) as [x|p s|v] eqn:ed; cbn [vdim] in dd; [lia| |].
      * destruct (snd c) as [y|q t|v'] eqn:ec; cbn [vdim] in vc; [lia| |].
        -- destruct (cmp_words q t p s) as (n0 & u0 & h0). rewrite h0 in u. discriminate.
        -- rewrite cmp_left_small in u by (cbn [vdim]; lia). discriminate.
      * rewrite cmp_right_big in u by lia. injection u as <-. now rewrite (ud v eq_refl ld).
Qed.

(* ** The laws *)
Local Ltac on := unfold composable in *; rewrite ?join_dim, ?unit_dim in *; lia.
Lemma join_assoc k c d e : good c -> good d -> good e -> composable k c d -> composable k d e -> composable k (join k c d) e -> composable k c (join k d e) ->
  join k (join k c d) e = join k c (join k d e).
Proof.
  intros gc gd ge cd de cde cde'. apply cell_ext; [rewrite !join_dim; lia|]. intros l j le. rewrite !at_join by assumption. places.
  - reflexivity.
  - destruct l; reflexivity.
  - apply (cmp_assoc (S k)). rewrite !good_dim by assumption. unfold along. on.
Qed.
Lemma face_dim_exact (c e : cell) l k : e = (firstn k (fst c), at_ c l k) -> k <= cdim c -> cdim e = k /\ (forall l' j, j < k -> at_ e l' j = at_ c l' j) /\ snd e = at_ c l k.
Proof.
  intros -> le. unfold cdim in *. cbn [fst snd]. rewrite length_firstn. repeat split; [lia|]. intros l' j lt. unfold at_ at 1. cbn [fst].
  rewrite nth_error_firstn. rewrite (proj2 (Nat.ltb_lt _ _) lt). unfold at_. destruct (nth_error (fst c) j) eqn:h; [reflexivity|]. apply nth_error_None in h. lia.
Qed.
(* The face of dimension k, as a cell *)
Definition face l k (c : cell) : cell := (firstn k (fst c), at_ c l k).
Lemma face_dim l k c : k <= cdim c -> cdim (face l k c) = k.
Proof. intros le. exact (proj1 (face_dim_exact c _ l k eq_refl le)). Qed.
Lemma at_face l k c l' j : k <= cdim c -> at_ (face l k c) l' j = if j <? k then at_ c l' j else at_ c l k.
Proof.
  intros le. destruct (face_dim_exact c _ l k eq_refl le) as (d & low & top). places; [now apply low|]. rewrite at_top by (unfold face; lia). reflexivity.
Qed.
Lemma face_good l k c : k <= cdim c -> good c -> good (face l k c).
Proof.
  intros le g. split.
  - intros l' j. rewrite face_dim, at_face by exact le. intros small. places; rewrite good_dim by exact g; lia.
  - intros l' j w. rewrite face_dim, at_face by exact le. intros small e l''. rewrite at_face by exact le. rewrite (proj2 (Nat.ltb_lt j k)) by lia.
    destruct (Nat.ltb_spec (S j) k).
    + apply (proj2 g l'); [lia|exact e].
    + apply (proj2 g l); [lia|]. now replace (S j) with k by lia.
Qed.
Lemma join_unit_left k c : good c -> k < cdim c -> join k (unit (face false k c)) c = c.
Proof.
  intros g lt. pose proof (face_dim false k c ltac:(lia)) as df. apply cell_ext; [rewrite join_dim, unit_dim; lia|].
  intros l j le. rewrite join_dim, unit_dim, df in le. rewrite at_join, !at_unit, !at_face, df by (try lia; on). places.
  - reflexivity.
  - subst j. now destruct l.
  - now apply cancel_left; [|lia|lia].
Qed.
Lemma join_unit_right k c : good c -> k < cdim c -> join k c (unit (face true k c)) = c.
Proof.
  intros g lt. pose proof (face_dim true k c ltac:(lia)) as df. apply cell_ext; [rewrite join_dim, unit_dim; lia|].
  intros l j le. rewrite join_dim, unit_dim, df in le. rewrite at_join, !at_unit, !at_face, df by (try lia; on). places.
  - reflexivity.
  - subst j. now destruct l.
  - now apply cancel_right; [|lia|lia].
Qed.
Lemma join_whisker_right k c d : good c -> good d -> composable k c d -> composable k (unit c) d -> cdim d <= cdim c -> join k (unit c) d = unit (join k c d).
Proof.
  intros gc gd cd cd' le. apply cell_ext; [rewrite join_dim, !unit_dim, join_dim; lia|]. intros l j small. rewrite join_dim, unit_dim in small.
  rewrite at_unit, !at_join, !at_unit, join_dim, join_top by assumption. pose proof cd as (a & b & _). places; try reflexivity.
  rewrite (at_top d) by lia. apply cmp_left_big. rewrite <- (at_top c l (cdim c)), <- (at_top d l (cdim d)), !good_dim by auto. lia.
Qed.
Lemma join_whisker_left k c d : good c -> good d -> composable k c d -> composable k c (unit d) -> cdim c <= cdim d -> join k c (unit d) = unit (join k c d).
Proof.
  intros gc gd cd cd' le. apply cell_ext; [rewrite join_dim, !unit_dim, join_dim; lia|]. intros l j small. rewrite join_dim, unit_dim in small.
  rewrite at_unit, !at_join, !at_unit, join_dim, join_top by assumption. pose proof cd as (a & b & _). places; try reflexivity.
  rewrite (at_top c) by lia. apply cmp_right_big; rewrite <- ?(at_top c l (cdim c)), <- ?(at_top d l (cdim d)), !good_dim by auto; lia.
Qed.
Lemma join_distribute_left k f a b : 0 < k -> cdim f = 1 -> good f -> good a -> good b -> composable k a b -> join 0 f (join k a b) = join k (join 0 f a) (join 0 f b).
Proof.
  intros pos df gf ga gb ab. pose proof ab as (x & y & z). apply cell_ext; [rewrite !join_dim; lia|]. intros l j le.
  rewrite !at_join by on. places; try reflexivity.
  - subst j. now destruct l.
  - rewrite (at_top f l), <- (at_top f l 1) by lia. apply cmp_distribute_left; rewrite !good_dim by assumption; lia.
Qed.
Lemma join_distribute_right k f a b : 0 < k -> cdim f = 1 -> good f -> good a -> good b -> composable k a b -> join 0 (join k a b) f = join k (join 0 a f) (join 0 b f).
Proof.
  intros pos df gf ga gb ab. pose proof ab as (x & y & z). apply cell_ext; [rewrite !join_dim; lia|]. intros l j le.
  rewrite !at_join by on. places; try reflexivity.
  - subst j. now destruct l.
  - rewrite (at_top f l), <- (at_top f l 1) by lia. apply cmp_distribute_right; rewrite !good_dim by assumption; lia.
Qed.
End Values.
