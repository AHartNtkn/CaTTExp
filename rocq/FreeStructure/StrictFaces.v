From Stdlib Require Import Arith.PeanoNat Lists.List Lia.
From CaTTExp.FreeStructure Require Import Syntax Weakening GraySupport StrictCell StrictComplex
  GraySupportFacts StrictSupports StrictInterpret StrictTypedMap.
Import ListNotations.

Section Faces.
Context {K : Type} (G : Ctx K).

Lemma entries_lookup (D : Ctx K) v A : In (v, A) (entries D) <-> lookup D v = Some A.
Proof.
  induction D as [|D IH B]; [split; [contradiction|discriminate]|].
  cbn [entries lookup]. rewrite in_app_iff, IH. cbn [In].
  destruct (Nat.eqb v (len D)) eqn:index.
  - apply Nat.eqb_eq in index as ->. split.
    + intros [found|[same|impossible]]; [|congruence|contradiction].
      pose proof (lookup_bound D _ _ found). lia.
    + intros [= ->]. now right; left.
  - apply Nat.eqb_neq in index. split; [|now left].
    intros [found|[same|impossible]]; [exact found|congruence|contradiction].
Qed.

Lemma objects_lookup v : In v (objects G) <-> lookup G v = Some star.
Proof.
  unfold objects. rewrite in_map_iff.
  split.
  - intros ([i A] & <- & present). simpl.
    apply filter_In in present as [found object]. destruct A; [|discriminate].
    now apply entries_lookup.
  - intros found. exists (v, star). split; [reflexivity|].
    apply filter_In. split; [now apply entries_lookup|reflexivity].
Qed.

Lemma position_exists v xs : In v xs -> exists n, position v xs = Some n.
Proof.
  induction xs as [|x xs IH]; [contradiction|].
  cbn [position In]. destruct (Nat.eqb v x) eqn:equal; [intros; now exists 0|].
  apply Nat.eqb_neq in equal. intros [same|present]; [congruence|].
  destruct (IH present) as [n ->]. now exists (S n).
Qed.

Lemma cell_entry c : In c (cells G) ->
  exists A, lookup G (level c) = Some A /\
    hom_dim c = dim K A - 1 /\ (cell_src c, cell_tgt c) = cell_boundary A.
Proof.
  unfold cells. intros present. apply in_flat_map in present as ([v A] & entry & found).
  unfold entry_cell in found.
  destruct (endpoints A) as [[s [b| | |]]|]; try contradiction.
  destruct (position b (objects G)) as [k|]; try contradiction.
  destruct (cell_boundary A) as [l u] eqn:bounds.
  destruct found as [<-|none]; [|contradiction].
  exists A. cbn. split; [now apply entries_lookup|]. now split.
Qed.

Lemma find_cell v A x y :
  pasting_invariant G -> lookup G v = Some A ->
  endpoints A = Some (var x, var y) ->
  exists c, find (fun c => Nat.eqb (level c) v) (cells G) = Some c.
Proof.
  intros inv found ends.
  destruct (pasting_object_endpoints G inv v A x y found ends) as [_ target].
  destruct (position_exists y (objects G) (proj2 (objects_lookup y) target)) as [k position_y].
  destruct (cell_boundary A) as [l u] eqn:bounds.
  pose (c := {| level := v; hom_index := k; hom_dim := dim K A - 1; cell_src := l; cell_tgt := u |}).
  assert (present : In c (cells G)).
  { unfold cells. apply in_flat_map. exists (v, A). split.
    - now apply entries_lookup.
    - unfold entry_cell. now rewrite ends, position_y, bounds; left. }
  destruct (find (fun c => Nat.eqb (level c) v) (cells G)) as [b|] eqn:entry.
  - now exists b.
  - pose proof (find_none _ _ entry c present) as no. cbn in no. now rewrite Nat.eqb_refl in no.
Qed.

Lemma pasting_variable_ends :
  pasting_invariant G -> forall v A t u, lookup G v = Some (arr A t u) ->
  exists x y, endpoints (arr A t u) = Some (var x, var y).
Proof.
  intros inv v A. revert v.
  induction A as [|A IH a b]; intros v t u found.
  - destruct (inv v _ found) as (l & r & -> & -> & _ & _). now exists l, r.
  - destruct (inv v _ found) as (l & r & -> & -> & found_l & _).
    exact (IH l a b found_l).
Qed.

Lemma entry_faces_exact v rest :
  pasting_invariant G ->
  map (fun a => a :: rest) (entry_faces (cells G) v) =
    coordinate_face G false v rest ++ coordinate_face G true v rest.
Proof.
  intros inv.
  destruct (find (fun c => Nat.eqb (level c) v) (cells G)) as [c|] eqn:found.
  - pose proof (find_some _ _ found) as [present level_v]. apply Nat.eqb_eq in level_v.
    destruct (cell_entry c present) as (A & lookup_c & grade & faces).
    unfold entry_faces. rewrite found. rewrite level_v in lookup_c. unfold coordinate_face. rewrite lookup_c.
    destruct A as [|A t u]; [now rewrite grade|].
    destruct A as [|A a b]; [now rewrite grade|].
    destruct (inv v _ lookup_c) as (l & u' & -> & -> & _ & _).
    cbn [cell_boundary] in faces. injection faces as -> ->.
    rewrite grade. cbn [dim]. replace (S (S (dim K A)) - 1) with (S (dim K A)) by lia.
    reflexivity.
  - unfold entry_faces. rewrite found. unfold coordinate_face.
    destruct (lookup G v) as [[|A t u]|] eqn:lookup_v; try reflexivity.
    destruct A as [|A a b]; [reflexivity|].
    destruct (pasting_variable_ends inv v (arr A a b) t u lookup_v) as (x & y & ends).
    destruct (find_cell v _ x y inv lookup_v ends) as [c entry]. congruence.
Qed.

Theorem tuple_faces_exact :
  pasting_invariant G ->
  forall w a, In a (tuple_faces (cells G) w) <->
    In a (tensor_boundary G false w) \/ In a (tensor_boundary G true w).
Proof.
  intros inv w; induction w as [|v w IH]; intros a; [simpl; tauto|].
  cbn [tuple_faces tensor_boundary].
  rewrite (entry_faces_exact v w inv).
  rewrite !in_app_iff. split.
  - intros [[head|head]|tail]; [tauto|tauto|].
    apply in_map_iff in tail as (b & <- & tail).
    apply IH in tail.
    destruct (flip (hom_degree G v) true) eqn:flip_true;
      assert (flip_false := flip_not (hom_degree G v) true);
      rewrite flip_true in flip_false; cbn in flip_false;
      try rewrite flip_true; rewrite flip_false;
      destruct tail as [tail|tail];
      solve [left; right; now apply in_map | right; right; now apply in_map].
  - intros [[head|tail]|[head|tail]]; try tauto;
      right; apply in_map_iff in tail as (b & <- & step); apply in_map, IH;
      destruct (flip (hom_degree G v) _) in step; tauto.
Qed.

Lemma coordinate_face_same_interval (inv : pasting_invariant G) sign v w a x y :
  composable G x y (v :: w) -> In a (coordinate_face G sign v w) ->
  composable G x y a /\ degree G (v :: w) = S (degree G a).
Proof.
  intros (z & from_to & rest) face.
  unfold coordinate_face in face.
  destruct (lookup G v) as [[|A t u]|] eqn:lookup_v; try contradiction.
  destruct A as [|A p q]; [contradiction|].
  destruct (inv v _ lookup_v) as (l & u' & -> & -> & src & dst).
  destruct face as [<-|impossible]; [|contradiction].
  assert (face_lookup : lookup G (if sign then u' else l) = Some (arr A p q)).
  { now destruct sign. }
  split.
  - exists z. split; [|exact rest].
    unfold variable_endpoints in *. now rewrite lookup_v in from_to; rewrite face_lookup.
  - cbn [degree]. unfold hom_degree. rewrite lookup_v, face_lookup. cbn [dim]. lia.
Qed.

Theorem tensor_boundary_graded (inv : pasting_invariant G) sign w a x y :
  composable G x y w -> In a (tensor_boundary G sign w) ->
  composable G x y a /\ degree G w = S (degree G a).
Proof.
  revert sign a x y.
  induction w as [|v w IH]; intros sign a x y comp face; [contradiction|].
  cbn [tensor_boundary] in face. apply in_app_iff in face as [head|tail].
  - exact (coordinate_face_same_interval inv sign v w a x y comp head).
  - destruct comp as (z & from_to & rest).
    apply in_map_iff in tail as (b & <- & tail).
    destruct (IH _ _ _ _ rest tail) as [composes grade].
    split; [exists z; now split|]. cbn [degree]. lia.
Qed.

Theorem tensor_face_exists (inv : pasting_invariant G) sign w x y :
  composable G x y w -> 0 < degree G w -> exists a, In a (tensor_boundary G sign w).
Proof.
  revert sign x y.
  induction w as [|v w IH]; intros sign x y comp grade; [cbn [degree] in grade; lia|].
  destruct comp as (mid & endpoints_v & comp).
  cbn [degree] in grade. cbn [tensor_boundary].
  destruct (hom_degree G v) as [|n] eqn:head_grade.
  - destruct (IH (flip 0 sign) mid y comp) as [a face]; [lia|].
    exists (v :: a). apply in_or_app. right. now apply in_map.
  - destruct (endpoints_lookup G v x mid endpoints_v) as (A & t & u & lookup_v & _).
    unfold hom_degree in head_grade. rewrite lookup_v in head_grade.
    destruct A as [|A a b]; [discriminate|].
    destruct (inv v _ lookup_v) as (l & u' & -> & -> & _ & _).
    exists ((if sign then u' else l) :: w).
    apply in_or_app. left. unfold coordinate_face. rewrite lookup_v. now left.
Qed.

End Faces.

Section ClosedSupport.
Context {K : Type} (G : Ctx K) (inv : pasting_invariant G) (x y : nat).

Definition bounded_support n X :=
  forall w, In w X -> composable G x y w /\ degree G w <= n.

Lemma face_step_bound n X :
  bounded_support n X ->
  forall a, In a (flat_map (tuple_faces (cells G)) X) ->
    composable G x y a /\ degree G a < n.
Proof.
  intros bound a added. apply in_flat_map in added as (w & member & face).
  destruct (bound w member) as [comp grade].
  apply (tuple_faces_exact G inv) in face.
  destruct face as [face|face];
    eapply (tensor_boundary_graded G inv _ w a x y comp) in face;
    destruct face as [composes degree_step]; split; auto; lia.
Qed.

Lemma face_closure_grade fuel n X :
  bounded_support n X ->
  bounded_support n (close_faces fuel (cells G) X) /\
  (forall w, degree G w = n ->
    In w (close_faces fuel (cells G) X) <-> In w X).
Proof.
  revert X. induction fuel as [|fuel IH]; intros X valid; [now split|].
  cbn [close_faces].
  assert (next : bounded_support n (dedup (X ++ flat_map (tuple_faces (cells G)) X))).
  { intros w. rewrite dedup_in, in_app_iff. intros [found|added]; [now apply valid|].
    destruct (face_step_bound n X valid w added) as [comp grade]. split; [exact comp|lia]. }
  destruct (IH _ next) as [closed top]. split; [exact closed|].
  intros w level. rewrite top by exact level. rewrite dedup_in, in_app_iff.
  split; [|now left]. intros [found|added]; [exact found|].
  pose proof (proj2 (face_step_bound n X valid w added)). lia.
Qed.

Lemma flatten_bounded n X :
  is_cell (tensor_complex G x y) n X -> bounded_support n (flatten X).
Proof.
  revert X. induction n as [|n IH]; intros [c|s u c] cell; try contradiction.
  - intros w found.
    pose proof (is_cell_top _ _ _ cell) as all.
    apply Forall_forall with (x:=w) in all; [|exact found].
    destruct all as [comp grade]. split; [exact comp|lia].
  - destruct cell as (src & dst & _ & _ & top).
    intros w. cbn [flatten]. rewrite !in_app_iff.
    intros [in_s|[in_u|in_c]].
    + destruct (IH s src w in_s); split; [assumption|lia].
    + destruct (IH u dst w in_u); split; [assumption|lia].
    + apply Forall_forall with (x:=w) in top; [|exact in_c].
      destruct top as [comp grade]. split; [exact comp|lia].
Qed.

Theorem top_of_closed_support n X :
  is_cell (tensor_complex G x y) n X ->
  forall w, In w (top X) <-> degree G w = n /\ In w (down G (flatten X)).
Proof.
  intros cell w.
  pose proof (flatten_bounded n X cell) as bound.
  assert (valid : bounded_support n (dedup (flatten X))).
  { intros a. rewrite dedup_in. apply bound. }
  unfold down.
  pose proof (proj2 (face_closure_grade (tensor_dim (homs G)) n _ valid)) as top_grade.
  split.
  - intros found. pose proof (is_cell_top _ _ _ cell) as all.
    apply Forall_forall with (x:=w) in all; [|exact found].
    destruct all as [_ grade]. split; [exact grade|].
    rewrite top_grade by exact grade. rewrite dedup_in.
    destruct X; cbn [top flatten] in *; [exact found|].
    rewrite !in_app_iff. tauto.
  - intros [grade found]. rewrite top_grade, dedup_in in found by exact grade.
    destruct n, X; try contradiction; [exact found|].
    cbn [top flatten] in *. rewrite !in_app_iff in found.
    destruct cell as (src & dst & _).
    destruct found as [in_s|[in_u|in_c]]; [| |exact in_c].
    + pose proof (proj2 (flatten_bounded _ _ src w in_s)). lia.
    + pose proof (proj2 (flatten_bounded _ _ dst w in_u)). lia.
Qed.

End ClosedSupport.
