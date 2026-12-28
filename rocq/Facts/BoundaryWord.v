(* The signed changes in the order of the kernel input word. *)
From CaTTExp.Kernel Require Import Coherence.
From CaTTExp.Facts Require Import BoundarySlots.
From CaTTExp.FreeStructure Require Import PlanarPieces.
Import ListNotations.

Definition vertex_word T := word_vertices (input_word T).

Lemma vertex_word_node P g Y Ts :
  vertex_word (Vertex P g Y Ts) =
    flat_map vertex_word (firstn g Ts) ++ Vertex P g Y Ts :: flat_map vertex_word (skipn g Ts).
Proof.
  unfold vertex_word at 1. cbn [input_word].
  rewrite firstn_map, skipn_map. unfold word_vertices at 1. rewrite flat_map_app.
  cbn [flat_map app].
  rewrite !flat_map_concat, !map_map, <- !flat_map_concat_map.
  reflexivity.
Qed.

Definition vertex_word_weight (D : look) (label : nat -> nat) vs :=
  fold_right (fun V n => levels (D (label (root V))) + n) 0 vs.

Lemma vertex_word_weight_app D label a b :
  vertex_word_weight D label (a ++ b) =
    vertex_word_weight D label a + vertex_word_weight D label b.
Proof. unfold vertex_word_weight. induction a; cbn [app fold_right]; lia. Qed.

Lemma vertex_word_weight_perm D label a b :
  Permutation a b -> vertex_word_weight D label a = vertex_word_weight D label b.
Proof.
  unfold vertex_word_weight.
  induction 1; cbn [fold_right]; lia.
Qed.

(* A change records its sign, the root naming its vertex, and the new label. *)
Definition signed_change := (bool * nat * nat)%type.

Fixpoint word_changes (D : look) (label : nat -> nat) (negative : bool)
    (vs : list tree) : list signed_change :=
  match vs with
  | [] => []
  | V :: rest =>
      let c := label (root V) in
      map (fun '(sign, next) => (xorb sign negative, root V, next)) (name_boundary D c)
      ++ word_changes D label (xorb negative (Nat.odd (levels (D c)))) rest
  end.

Definition shift_change (negative : bool) (change : signed_change) : signed_change :=
  let '(sign, V, next) := change in (xorb sign negative, V, next).

Lemma word_changes_app D label negative a b :
  word_changes D label negative (a ++ b) =
    word_changes D label negative a ++
    word_changes D label (xorb negative (Nat.odd (vertex_word_weight D label a))) b.
Proof.
  revert negative. induction a as [|V a IH]; intro negative.
  - cbn [app word_changes vertex_word_weight fold_right Nat.odd]. now rewrite xorb_false_r.
  - cbn [app word_changes vertex_word_weight fold_right].
    rewrite IH, Nat.odd_add, <- xorb_assoc_reverse, <- app_assoc. reflexivity.
Qed.

Lemma word_changes_shift D label negative outer vs :
  word_changes D label (xorb negative outer) vs =
    map (shift_change outer) (word_changes D label negative vs).
Proof.
  revert negative. induction vs as [|V vs IH]; intro negative; cbn [word_changes map]; [reflexivity|].
  rewrite map_app, map_map. f_equal.
  - apply map_ext. intros [sign next]. cbn [shift_change]. now rewrite xorb_assoc_reverse.
  - rewrite <- IH. destruct negative, outer, (Nat.odd (levels (D (label (root V))))); reflexivity.
Qed.

Definition forest_word := flat_map vertex_word.

Lemma forest_word_slots D label negative Ts :
  word_changes D label negative (forest_word Ts) =
  flat_map (fun '(prefix,U,suffix) =>
    word_changes D label
      (xorb negative (Nat.odd (vertex_word_weight D label (forest_word prefix))))
      (vertex_word U)) (list_slots Ts).
Proof.
  revert negative. induction Ts as [|T Ts IH]; intros negative; [reflexivity|].
  unfold forest_word at 1. cbn [flat_map list_slots].
  rewrite word_changes_app, IH, flat_map_mapped.
  replace (Nat.odd (vertex_word_weight D label [])) with false by reflexivity.
  cbn [forest_word flat_map].
  rewrite xorb_false_r. f_equal. apply flat_map_ext. intros [[prefix U] suffix].
  change (forest_word (T :: prefix)) with (vertex_word T ++ forest_word prefix).
  rewrite vertex_word_weight_app, Nat.odd_add.
  now rewrite xorb_assoc_reverse.
Qed.

Definition label_change (label : nat -> nat) at_root next (Y : nat) :=
  if Y =? at_root then next else label Y.

Lemma word_changes_roots D label negative vs s Y next :
  In (s,Y,next) (word_changes D label negative vs) -> In Y (map root vs).
Proof.
  revert negative. induction vs as [|V vs IH]; intros negative; cbn [word_changes map In].
  - contradiction.
  - intros occurs. apply in_app_or in occurs as [head|tail].
    + apply in_map_iff in head as ((k,c) & same & _). now injection same as _ <- _; left.
    + right. eapply IH; exact tail.
Qed.

Lemma word_changes_filter {A} D label negative (vertex : A -> tree) keep entries :
  (forall entry, In entry entries -> keep entry = false ->
    levels (D (label (root (vertex entry)))) = 0) ->
  word_changes D label negative (map vertex entries) =
    word_changes D label negative (map vertex (filter keep entries)).
Proof.
  revert negative. induction entries as [|entry entries IH]; intros negative zeros; [reflexivity|].
  cbn [map filter].
  assert (tail_zeros : forall e, In e entries -> keep e = false ->
    levels (D (label (root (vertex e)))) = 0).
  { intros e inside. apply zeros. now right. }
  destruct (keep entry) eqn:kept.
  - cbn [map word_changes]. now rewrite IH.
  - pose proof (zeros entry (or_introl eq_refl) kept) as degree_zero.
    cbn [word_changes].
    assert (empty : name_boundary D (label (root (vertex entry))) = []).
    { unfold name_boundary. destruct (D (label (root (vertex entry)))); [reflexivity|reflexivity|discriminate]. }
    rewrite empty, degree_zero. cbn [map app Nat.odd]. rewrite xorb_false_r.
    now apply IH.
Qed.

Definition word_node_changes D label Y negative : list signed_change :=
  map (fun '(s,next) => (xorb s negative, Y, next)) (name_boundary D (label Y)).

Definition word_slot_changes D label Y h (slot : list tree * tree * list tree) : list signed_change :=
  let '(prefix,U,_) := slot in
  let p := vertex_word_weight D label (forest_word prefix) in
  let q := Nat.odd (if length prefix <? h then p else p + levels (D (label Y))) in
  word_changes D label q (vertex_word U).

Lemma word_node_slots D label P h Y Ts :
  h <= length Ts ->
  Permutation (word_changes D label false (vertex_word (Vertex P h Y Ts)))
    (word_node_changes D label Y
      (Nat.odd (vertex_word_weight D label (forest_word (firstn h Ts)))) ++
     flat_map (word_slot_changes D label Y h) (list_slots Ts)).
Proof.
  intros valid.
  set (before := firstn h Ts). set (after := skipn h Ts).
  assert (joined : before ++ after = Ts) by apply firstn_skipn.
  assert (length_before : length before = h) by (unfold before; rewrite length_firstn; lia).
  set (weight := vertex_word_weight D label (forest_word before)).
  set (p := Nat.odd weight). set (q := Nat.odd (levels (D (label Y)))).
  assert (prefix_changes :
    flat_map (fun slot => word_slot_changes D label Y h (let '(pre,U,post) := slot in (pre,U,post ++ after)))
      (list_slots before) = word_changes D label false (forest_word before)).
  { rewrite forest_word_slots. apply flat_map_congr, Forall_forall.
    intros [[pre U] post] occurs. cbn [word_slot_changes].
    apply list_slot_shape in occurs.
    assert (earlier : (length pre <? h) = true).
    { apply Nat.ltb_lt. rewrite occurs, length_app in length_before. cbn [length] in length_before. lia. }
    now rewrite earlier, xorb_false_l. }
  assert (suffix_changes :
    flat_map (fun slot => word_slot_changes D label Y h (let '(pre,U,post) := slot in (before ++ pre,U,post)))
      (list_slots after) = word_changes D label (xorb p q) (forest_word after)).
  { rewrite forest_word_slots. apply flat_map_ext. intros [[pre U] post].
    cbn [word_slot_changes]. rewrite length_app, length_before.
    assert (later : (h + length pre <? h) = false) by (apply Nat.ltb_ge; lia).
    rewrite later. unfold forest_word at 1. rewrite flat_map_app, !vertex_word_weight_app.
    fold forest_word weight. rewrite !Nat.odd_add. fold p q.
    destruct p, q, (Nat.odd (vertex_word_weight D label (forest_word pre))); reflexivity. }
  rewrite vertex_word_node. fold before after. fold forest_word.
  rewrite word_changes_app. cbn [word_changes root].
  fold weight p q word_node_changes. rewrite xorb_false_l.
  replace (list_slots Ts) with (list_slots (before ++ after)) by now rewrite joined.
  rewrite list_slots_app, flat_map_app, !flat_map_mapped, prefix_changes, suffix_changes.
  apply Permutation_app_swap_app.
Qed.
