(* The top generator of a directed globe with a nullary arrow in its gap. *)
From Stdlib Require Import Lia.
From CaTTExp.Kernel Require Import Coherence.
From CaTTExp.Facts Require Import BoundaryFaces GeneratorChecks NullaryWhiskCoherence.
Import ListNotations.

Definition arrow_tensor_generator (left right : list nat) (outer inner : nat) :=
  nullary_whisk_generator inner left right outer.

Local Lemma packet_count D s G F z :
  Forall (fun H => H = G) z ->
  count_occ gcell_eq_dec (part D s z) F =
  length z * count_occ gcell_eq_dec (part D s [G]) F.
Proof.
  induction 1 as [|H z -> _ IH]; [reflexivity|].
  rewrite part_cons, count_occ_app, IH. reflexivity.
Qed.

Local Lemma unique_from_packet D names g inputs Z n a b G F :
  (forall H, piece D names H inputs Z -> degree D H = n -> H = G) ->
  count_occ gcell_eq_dec (part D false [G]) F = 1 ->
  count_occ gcell_eq_dec (part D true [G]) F = 0 ->
  is_cell D names g inputs Z n a b [G] ->
  exactly_one (is_cell D names g inputs Z n a b) [G].
Proof.
  intros only positive negative formed. split; [exact formed|].
  intros z (_ & _ & valid & balance).
  assert (copies : Forall (fun H => H = G) z).
  { eapply Forall_impl; [|exact valid]. intros H [built [graded _]]. now apply only. }
  destruct formed as (_ & _ & _ & balance_one).
  pose proof (Logic.proj1 (Permutation_count_occ gcell_eq_dec _ _) balance F) as count_many.
  pose proof (Logic.proj1 (Permutation_count_occ gcell_eq_dec _ _) balance_one F) as count_one.
  rewrite !count_occ_app, positive, negative in count_one.
  rewrite !count_occ_app, (packet_count D false G F z copies),
    (packet_count D true G F z copies), positive, negative in count_many.
  assert (size : length z = 1) by lia.
  destruct z as [|H [|K z]]; cbn [length] in *; try lia.
  inversion copies; subst. reflexivity.
Qed.

Section Shape.
Context (D : look) (names : list nat) (X Z : nat) (left right : list nat).
Let outer_inputs := left ++ X :: right.
Let outer_base := Some (map var outer_inputs, var Z).
Let inner_base := Some (@nil tm, var X).

Context (outputs_differ : X <> Z)
  (slot_external : ~ In X (left ++ right))
  (output_external : ~ In Z (left ++ right))
  (only_vertices : forall c roots Y,
    base_of (view (D c)) = Some (map var roots, var Y) ->
    (roots = outer_inputs /\ Y = Z) \/ (roots = [] /\ Y = X)).

Local Lemma no_external_vertex roots :
  List.incl roots (left ++ right) ->
  forall Y, In Y roots -> forall c Ys, base_of (view (D c)) <> Some (map var Ys, var Y).
Proof.
  intros included Y inside c Ys base.
  destruct (only_vertices _ _ _ base) as [(_ & ->)|(_ & ->)].
  - apply output_external. now apply included.
  - apply slot_external. now apply included.
Qed.

Local Lemma inner_forms G ins :
  piece D names G ins X ->
  (G = GE X /\ ins = [X]) \/
  exists i, base_of (view (D i)) = inner_base /\ G = GN i [] /\ ins = [].
Proof.
  inversion 1 as [Y present typed|c roots Y Gs leaves present output base directed children]; subst.
  - now left.
  - destruct (only_vertices _ _ _ base) as [(_ & same)|(-> & _)]; [contradiction|].
    inversion children; subst. right. exists c. auto.
Qed.

Local Lemma tensor_generator_form G :
  piece D names G (left ++ right) Z ->
  exists o i, base_of (view (D o)) = outer_base /\ base_of (view (D i)) = inner_base /\
    G = arrow_tensor_generator left right o i.
Proof.
  inversion 1 as [Y present typed|c roots Y Gs leaves present output base directed children]; subst.
  - exfalso. apply output_external.
    match goal with same : [_] = _ |- _ => rewrite <- same end. now left.
  - destruct (only_vertices _ _ _ base) as [(-> & _)|(_ & same)]; [|congruence].
    destruct (NullaryWhiskCoherence.forest_split _ _ _ _ _ _ _ children)
      as (La & middle & Ra & La_inputs & inputs & Ra_inputs & -> & same & left_typed & plug_typed & right_typed).
    apply NullaryWhiskCoherence.edge_forest_only in left_typed as [-> ->];
      [|apply no_external_vertex; intros name here; apply in_or_app; now left].
    apply NullaryWhiskCoherence.edge_forest_only in right_typed as [-> ->];
      [|apply no_external_vertex; intros name here; apply in_or_app; now right].
    destruct (inner_forms _ _ plug_typed) as [[-> ->]|(i & inner & -> & ->)].
    + exfalso. apply slot_external. rewrite same. apply in_or_app. now right; left.
    + now exists c, i.
Qed.

Local Lemma tensor_generator_degree o i :
  degree D (arrow_tensor_generator left right o i) = levels (D o) + levels (D i).
Proof using D left right.
  clear outputs_differ slot_external output_external only_vertices.
  unfold arrow_tensor_generator, nullary_whisk_generator.
  change (levels (D o) + sum (degree D) (map GE left ++ GN i [] :: map GE right) = levels (D o) + levels (D i)).
  unfold sum. rewrite fold_right_app.
  assert (edges : forall roots k, fold_right (fun G count => degree D G + count) k (map GE roots) = k).
  { induction roots; intro k; cbn [map fold_right degree Nat.add]; auto. }
  rewrite !edges. cbn [fold_right degree]. rewrite edges. lia.
Qed.

Theorem arrow_tensor_top_generator_unique j top arrow :
  (forall c, base_of (view (D c)) = outer_base ->
    levels (D c) <= j /\ (levels (D c) = j -> c = top)) ->
  (forall c, base_of (view (D c)) = inner_base ->
    levels (D c) <= 1 /\ (levels (D c) = 1 -> c = arrow)) ->
  forall G, piece D names G (left ++ right) Z -> degree D G = S j ->
  G = arrow_tensor_generator left right top arrow.
Proof.
  intros outer inner G piece grade.
  destruct (tensor_generator_form G piece) as (o & i & base_o & base_i & ->).
  destruct (outer o base_o) as [bound_o highest_o].
  destruct (inner i base_i) as [bound_i highest_i].
  rewrite tensor_generator_degree in grade.
  now rewrite (highest_o ltac:(lia)), (highest_i ltac:(lia)).
Qed.
End Shape.

Section Boundary.
Context (D : look) (left right : list nat) (X j top arrow a b r s : nat) (B : ty).
Let inner := maps [] (var X).
Let node := arrow_tensor_generator left right.
Context (top_type : D top = cell To (length left) B (var a) (var b))
  (arrow_type : D arrow = cell To 0 inner (var r) (var s))
  (top_degree : levels (D top) = j).

Local Lemma tensor_top_stands : stands D (length left) 0 (node top arrow).
Proof using top_type arrow_type.
  clear top_degree.
  unfold node, arrow_tensor_generator, nullary_whisk_generator. cbn [stands].
  rewrite top_type. cbn [view gap_of]. split.
  - right. rewrite NullaryWhiskCoherence.nullary_whisk_prefix.
    rewrite (NullaryWhiskCoherence.sum_map_edges leaves 1 left) by reflexivity. lia.
  - lazymatch goal with |- ?walk 0 _ => set (go := walk) end.
    assert (right_stands : forall roots i, go i (map GE roots)).
    { induction roots as [|root roots IH]; intro i; [reflexivity|].
      change (True /\ go (i+1) (map GE roots)). auto. }
    assert (walk_slot : forall roots i, i + length roots = length left ->
      go i (map GE roots ++ GN arrow [] :: map GE right)).
    { induction roots as [|root roots IH]; intros i at_slot.
      - change (stands D (length left) i (GN arrow []) /\ go (i+0) (map GE right)).
        cbn [stands]. rewrite arrow_type. cbn [levels inner view gap_of firstn sum fold_right].
        split; [split; [right; cbn [length] in at_slot; lia|exact I]|apply right_stands].
      - change (True /\ go (i+1) (map GE roots ++ GN arrow [] :: map GE right)).
        split; [exact I|apply IH]. cbn [length] in at_slot. lia. }
    now apply walk_slot.
Qed.

Theorem arrow_tensor_top_boundary :
  boundary D (node top arrow) =
    [(false, node b arrow); (true, node a arrow);
      (Nat.odd j, node top s); (negb (Nat.odd j), node top r)].
Proof.
  unfold node, arrow_tensor_generator, nullary_whisk_generator at 1.
  cbn [boundary]. rewrite top_type. cbn [view faces gap_of].
  rewrite rev_app_distr. cbn [rev app].
  rewrite NullaryWhiskCoherence.nullary_whisk_prefix.
  rewrite (NullaryWhiskCoherence.sum_map_edges (degree D) 0 left) by reflexivity.
  rewrite Nat.mul_0_r. cbn [Nat.odd negb].
  assert (dim_top : dim (view (cell To (length left) B (var a) (var b))) = j).
  { now rewrite <- top_type, view_dimension. }
  cbn [view] in dim_top.
  rewrite dim_top.
  lazymatch goal with |- _ :: _ :: ?walk 0 [] 0 _ = _ => set (go := walk) end.
  assert (right_empty : forall i before p roots, go i before p (map GE roots) = []).
  { intros i before p roots. induction roots as [|root roots IH] in i, before, p |- *; [reflexivity|].
    change (go (S i) (before ++ [GE root]) (p+0) (map GE roots) = []). apply IH. }
  assert (plug_boundary : boundary D (GN arrow []) = [(false,GN s []); (true,GN r [])]).
  { cbn [boundary]. rewrite arrow_type. reflexivity. }
  assert (walk_before : forall roots i before, i + length roots = length left ->
    go i before 0 (map GE roots ++ GN arrow [] :: map GE right) =
    [(Nat.odd j, GN top (before ++ map GE roots ++ GN s [] :: map GE right));
     (negb (Nat.odd j), GN top (before ++ map GE roots ++ GN r [] :: map GE right))]).
  { induction roots as [|root roots IH]; intros i before position.
    - cbn [length] in position. replace i with (length left) by lia.
      cbn [map app]. cbn beta iota zeta delta [go].
      rewrite plug_boundary, Nat.ltb_irrefl. cbn [map xorb app Nat.add].
      fold go. now rewrite right_empty.
    - cbn [map app]. cbn beta iota zeta delta [go].
      cbn [boundary degree map app Nat.add]. fold go.
      rewrite IH by (cbn [length] in position; lia).
      now rewrite <- !app_assoc. }
  rewrite walk_before by lia. reflexivity.
Qed.

Theorem arrow_tensor_top_packets :
  part D false [node top arrow] = [node b arrow; node top (if Nat.odd j then r else s)] /\
  part D true [node top arrow] = [node a arrow; node top (if Nat.odd j then s else r)].
Proof.
  unfold part. cbn [flat_map]. rewrite arrow_tensor_top_boundary.
  destruct (Nat.odd j); now split.
Qed.
End Boundary.

Section ExactlyOne.
Context (D : look) (names : list nat) (left right : list nat)
  (X Z j top arrow a b r s : nat) (B : ty).
Let node := arrow_tensor_generator left right.
Let outer_base := Some (map var (left ++ X :: right), var Z).
Let inner_base := Some (@nil tm, var X).
Let negative := [node a arrow; node top (if Nat.odd j then s else r)].
Let positive := [node b arrow; node top (if Nat.odd j then r else s)].

Context (outputs_differ : X <> Z)
  (slot_external : ~ In X (left ++ right))
  (output_external : ~ In Z (left ++ right))
  (only_vertices : forall c roots Y,
    base_of (view (D c)) = Some (map var roots, var Y) ->
    (roots = left ++ X :: right /\ Y = Z) \/ (roots = [] /\ Y = X))
  (outer_max : forall c, base_of (view (D c)) = outer_base ->
    levels (D c) <= j /\ (levels (D c) = j -> c = top))
  (inner_max : forall c, base_of (view (D c)) = inner_base ->
    levels (D c) <= 1 /\ (levels (D c) = 1 -> c = arrow)).
Context (top_base : base_of (view (D top)) = outer_base)
  (top_directed : all_to (D top))
  (top_type : D top = cell To (length left) B (var a) (var b))
  (top_degree : levels (D top) = j)
  (outer_target : D b = B) (outer_faces_distinct : a <> b)
  (arrow_type : D arrow = cell To 0 (maps [] (var X)) (var r) (var s)).
Context (external : Forall (fun i => In i names /\ D i = star) (left ++ right))
  (outer_name : In top names) (arrow_name : In arrow names)
  (slot_name : In X names) (target_name : In Z names).

Local Lemma tensor_top_piece : piece D names (node top arrow) (left ++ right) Z.
Proof.
  apply Forall_app in external as [typed_left typed_right].
  unfold node, arrow_tensor_generator, nullary_whisk_generator.
  eapply piece_vertex with (Xs := left ++ X :: right).
  - exact outer_name.
  - exact target_name.
  - exact top_base.
  - exact top_directed.
  - change (pieces D names (map GE left ++ GN arrow [] :: map GE right)
      (left ++ ([] ++ right)) (left ++ X :: right)).
    apply NullaryWhiskCoherence.forest_join; [now apply NullaryWhiskCoherence.edge_forest_exists|].
    constructor; [eapply piece_vertex with (Xs := [])|now apply NullaryWhiskCoherence.edge_forest_exists].
    + exact arrow_name.
    + exact slot_name.
    + now rewrite arrow_type.
    + rewrite arrow_type. cbn [all_to]. auto.
    + constructor.
Qed.

Local Lemma tensor_top_uncancelled :
  count_occ gcell_eq_dec positive (node b arrow) = 1 /\
  count_occ gcell_eq_dec negative (node b arrow) = 0.
Proof.
  assert (different : top <> b).
  { intro same. rewrite same, outer_target in top_type.
    pose proof (f_equal levels top_type) as impossible. cbn [levels] in impossible. lia. }
  assert (root_label : forall o i o' i', node o i = node o' i' -> o = o').
  { unfold node, arrow_tensor_generator, nullary_whisk_generator. congruence. }
  unfold positive, negative. split.
  - rewrite count_occ_cons_eq by reflexivity.
    rewrite count_occ_cons_neq by (intro same; apply different; now apply (root_label _ _ _ _ same)).
    reflexivity.
  - rewrite !count_occ_cons_neq; [reflexivity| |].
    all: intro same; apply root_label in same; congruence.
Qed.

Theorem arrow_tensor_top_exactly_one_iff source target :
  exactly_one (is_cell D names (length left) (left ++ right) Z (S j) source target) [node top arrow]
    <-> Permutation (positive ++ source) (negative ++ target).
Proof.
  destruct (arrow_tensor_top_packets D left right X j top arrow a b r s B top_type arrow_type top_degree)
    as (positive_packet & negative_packet).
  fold node positive in positive_packet. fold node negative in negative_packet.
  split.
  - intros [(_ & _ & _ & balance) _].
    now rewrite positive_packet, negative_packet in balance.
  - intro balance.
    apply unique_from_packet with (F := node b arrow).
    + exact (arrow_tensor_top_generator_unique D names X Z left right outputs_differ slot_external
        output_external only_vertices j top arrow outer_max inner_max).
    + rewrite positive_packet. exact (Logic.proj1 tensor_top_uncancelled).
    + rewrite negative_packet. exact (Logic.proj2 tensor_top_uncancelled).
    + repeat split.
      * eapply Forall_impl; [|exact external]. intros c [inside _]. exact inside.
      * exact target_name.
      * constructor; [|constructor]. split; [exact tensor_top_piece|]. split.
        -- unfold node. rewrite tensor_generator_degree, top_degree, arrow_type. cbn [levels]. lia.
        -- exact (tensor_top_stands D left right X top arrow a b r s B top_type arrow_type).
      * now rewrite positive_packet, negative_packet.
Qed.

Corollary arrow_tensor_top_exactly_one :
  exactly_one (is_cell D names (length left) (left ++ right) Z (S j) negative positive) [node top arrow].
Proof. apply arrow_tensor_top_exactly_one_iff, Permutation_app_comm. Qed.
End ExactlyOne.
