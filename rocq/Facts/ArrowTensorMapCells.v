(* A degree-one generator obtained by plugging a nullary arrow into a map.
   The position of the inner vertex is the gap of the resulting cell. *)
From Stdlib Require Import Lia.
From CaTTExp.Kernel Require Import Coherence.
From CaTTExp.Facts Require Import NullaryWhiskCoherence.
Import ListNotations.

Section ArrowSlot.
Context (D : look) (names : list nat) (X Z : nat) (left right : list nat).
Let outer_type := maps (map var (left ++ X :: right)) (var Z).
Let inner_type := maps [] (var X).
Let node i := nullary_whisk_generator i left right 3.

Context (outer : D 3 = outer_type)
  (arrow : D 0 = cell To 0 inner_type (var 2) (var 1))
  (finish : D 1 = inner_type) (start : D 2 = inner_type)
  (objects : forall i, 4 <= i -> D i = star)
  (external : Forall (fun i => In i names /\ D i = star) (left ++ right))
  (different : X <> Z) (away : ~ In X (left ++ right) /\ ~ In Z (left ++ right))
  (outer_name : In 3 names) (arrow_name : In 0 names)
  (slot_name : In X names) (target_name : In Z names).

Local Lemma slot_base c roots Y :
  base_of (view (D c)) = Some (map var roots, var Y) ->
  (c < 3 /\ roots = [] /\ Y = X) \/ (c = 3 /\ roots = left ++ X :: right /\ Y = Z).
Proof.
  assert (var_injective : forall (xs ys : list nat), map var xs = map var ys -> xs = ys).
  { intros xs. induction xs as [|x xs IH]; intros [|y ys] same; try discriminate; auto.
    injection same as -> tail. now rewrite (IH _ tail). }
  intros base. destruct c as [|[|[|[|c]]]].
  - rewrite arrow in base. cbn [view base_of inner_type] in base. injection base as sources <-.
    left. repeat split; [lia|]. now apply var_injective.
  - rewrite finish in base. cbn [view base_of inner_type] in base. injection base as sources <-.
    left. repeat split; [lia|]. now apply var_injective.
  - rewrite start in base. cbn [view base_of inner_type] in base. injection base as sources <-.
    left. repeat split; [lia|]. now apply var_injective.
  - rewrite outer in base. cbn [view base_of outer_type] in base. injection base as sources <-.
    right. repeat split. now apply var_injective.
  - rewrite objects in base by lia. discriminate.
Qed.

Local Lemma slot_no_external_vertex roots :
  incl roots (left ++ right) ->
  forall Y, In Y roots -> forall c Ys, base_of (view (D c)) <> Some (map var Ys, var Y).
Proof.
  intros incl Y inside c Ys base. destruct (slot_base _ _ _ base) as [(_ & _ & ->)|(_ & _ & ->)];
    destruct away as [outside_X outside_Z]; eauto.
Qed.

Local Lemma slot_inner_cases G ins :
  piece D names G ins X ->
  (G = GE X /\ ins = [X]) \/ exists i, i < 3 /\ G = GN i [] /\ ins = [].
Proof.
  inversion 1 as [Y present typed|c roots Y Gs leaves present output base directed children]; subst.
  - now left.
  - destruct (slot_base _ _ _ base) as [(bound & -> & _)|(_ & _ & same)]; [|contradiction].
    inversion children; subst. right. exists c. auto.
Qed.

Local Lemma slot_generator_form G :
  piece D names G (left ++ right) Z ->
  exists i, i < 3 /\ G = node i.
Proof.
  intros built.
  inversion built as [Y present typed|c roots Y Gs leaves present output base directed children]; subst.
  - destruct away as [_ outside]. exfalso. apply outside.
    match goal with same : [_] = _ |- _ => rewrite <- same end. now left.
  - destruct (slot_base _ _ _ base) as [(_ & _ & same)|(-> & -> & _)]; [intuition congruence|].
    destruct (NullaryWhiskCoherence.forest_split _ _ _ _ _ _ _ children)
      as (La & middle & Ra & La_inputs & inputs & Ra_inputs & -> & same & left_typed & plug_typed & right_typed).
    apply NullaryWhiskCoherence.edge_forest_only in left_typed as [-> ->];
      [|apply slot_no_external_vertex; intros name here; apply in_or_app; now left].
    apply NullaryWhiskCoherence.edge_forest_only in right_typed as [-> ->];
      [|apply slot_no_external_vertex; intros name here; apply in_or_app; now right].
    destruct (slot_inner_cases _ _ plug_typed) as [[-> ->]|(i & bound & -> & ->)].
    + destruct away as [outside _]. exfalso. apply outside. rewrite same. apply in_or_app. now right; left.
    + exists i. split; [exact bound|reflexivity].
Qed.

Local Lemma slot_degrees i :
  degree D (node i) = levels (D i).
Proof.
  unfold node, nullary_whisk_generator.
  change (levels (D 3) + sum (degree D) (map GE left ++ GN i [] :: map GE right) = levels (D i)).
  rewrite outer. cbn [outer_type levels].
  unfold sum at 1. rewrite fold_right_app. cbn [fold_right degree Nat.add].
  change (fold_right (fun G k => degree D G + k)
    ((levels (D i) + 0) + sum (degree D) (map GE right)) (map GE left) = levels (D i)).
  rewrite (NullaryWhiskCoherence.sum_map_edges (degree D) 0 right) by reflexivity.
  assert (edges : forall roots k, fold_right (fun G count => degree D G + count) k (map GE roots) = k).
  { induction roots; intros k; cbn [map fold_right degree Nat.add]; auto. }
  rewrite edges. lia.
Qed.

Local Lemma slot_only_generator G :
  piece D names G (left ++ right) Z -> degree D G = 1 -> G = node 0.
Proof.
  intros built grade. destruct (slot_generator_form _ built) as (i & bound & ->).
  rewrite slot_degrees in grade. destruct i as [|[|[|i]]]; [reflexivity| | |lia].
  - rewrite finish in grade. discriminate.
  - rewrite start in grade. discriminate.
Qed.

Local Lemma slot_generator_piece : piece D names (node 0) (left ++ right) Z.
Proof.
  apply Forall_app in external as [typed_left typed_right].
  unfold node, nullary_whisk_generator.
  eapply piece_vertex with (Xs := left ++ X :: right).
  - exact outer_name.
  - exact target_name.
  - now rewrite outer.
  - now rewrite outer.
  - change (pieces D names (map GE left ++ GN 0 [] :: map GE right)
      (left ++ ([] ++ right)) (left ++ X :: right)).
    apply NullaryWhiskCoherence.forest_join; [now apply NullaryWhiskCoherence.edge_forest_exists|].
    constructor; [eapply piece_vertex with (Xs := [])|now apply NullaryWhiskCoherence.edge_forest_exists].
    + exact arrow_name.
    + exact slot_name.
    + now rewrite arrow.
    + rewrite arrow. cbn [all_to inner_type]. auto.
    + constructor.
Qed.

Local Lemma slot_stands : stands D (length left) 0 (node 0).
Proof.
  unfold node, nullary_whisk_generator. cbn [stands].
  rewrite outer. cbn [outer_type levels]. split; [now left|].
  lazymatch goal with |- ?walk 0 _ => set (go := walk) end.
  assert (right_stands : forall roots i, go i (map GE roots)).
  { induction roots as [|root roots IH]; intros i; [reflexivity|].
    change (True /\ go (i+1) (map GE roots)). auto. }
  assert (walk_slot : forall roots i, i + length roots = length left ->
    go i (map GE roots ++ GN 0 [] :: map GE right)).
  { induction roots as [|root roots IH]; intros i at_slot.
    - change (stands D (length left) i (GN 0 []) /\ go (i+0) (map GE right)).
      cbn [stands]. rewrite arrow. cbn [levels inner_type view gap_of firstn sum fold_right].
      split; [split; [right; cbn [length] in at_slot; lia|exact I]|apply right_stands].
    - change (True /\ go (i+1) (map GE roots ++ GN 0 [] :: map GE right)).
      split; [exact I|apply IH]. cbn [length] in at_slot. lia. }
  now apply walk_slot.
Qed.

Local Lemma slot_boundary :
  boundary D (node 0) = [(false, node 1); (true, node 2)].
Proof.
  unfold node at 1. unfold nullary_whisk_generator at 1.
  cbn [boundary]. rewrite outer. cbn [outer_type view faces rev app gap_of dim length].
  lazymatch goal with |- ?walk 0 [] 0 _ = _ => set (go := walk) end.
  assert (right_empty : forall i before p roots, go i before p (map GE roots) = []).
  { intros i before p roots. induction roots as [|root roots IH] in i, before, p |- *; [reflexivity|].
    change (go (S i) (before ++ [GE root]) (p+0) (map GE roots) = []). apply IH. }
  assert (plug_boundary : boundary D (GN 0 []) = [(false,GN 1 []); (true,GN 2 [])]).
  { cbn [boundary]. rewrite arrow. reflexivity. }
  assert (walk_before : forall roots i before,
    go i before 0 (map GE roots ++ GN 0 [] :: map GE right) =
    [(false, GN 3 (before ++ map GE roots ++ GN 1 [] :: map GE right));
     (true, GN 3 (before ++ map GE roots ++ GN 2 [] :: map GE right))]).
  { induction roots as [|root roots IH]; intros i before.
    - cbn [map app]. cbn beta iota zeta delta [go].
      rewrite plug_boundary. cbn [map xorb Nat.odd app].
      fold go. now rewrite right_empty.
    - cbn [map app]. cbn beta iota zeta delta [go].
      cbn [boundary degree map app Nat.add]. fold go.
      rewrite IH; repeat rewrite <- app_assoc; reflexivity. }
  apply walk_before.
Qed.

Theorem arrow_slot_exactly_one :
  exactly_one (is_cell D names (length left) (left ++ right) Z 1 [node 2] [node 1]) [node 0].
Proof.
  apply NullaryWhiskCoherence.singleton_cell_unique.
  - eapply Forall_impl; [|exact external]. intros i [inside _]. exact inside.
  - exact target_name.
  - exact slot_generator_piece.
  - rewrite slot_degrees, arrow. reflexivity.
  - exact slot_stands.
  - exact slot_only_generator.
  - unfold part. cbn [flat_map]. now rewrite slot_boundary.
  - unfold part. cbn [flat_map]. now rewrite slot_boundary.
  - unfold node, nullary_whisk_generator. intro same. injection same as same.
    apply app_inv_head in same. discriminate.
Qed.
End ArrowSlot.
