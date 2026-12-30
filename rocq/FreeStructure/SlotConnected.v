From Stdlib Require Import Arith.PeanoNat Lists.List Sorting.Permutation Lia.
From CaTTExp.Kernel Require Import Coherence.
From CaTTExp.FreeStructure Require Import PlanarPieces SlotGeometry SlotPlugging.
Import ListNotations.

Local Lemma rooted_cut_root S T : rooted_cut S T -> root S = root T.
Proof. intro cut. exact (proj1 (proj1 (rooted_cut_properties (fun _ => star)) S T cut)). Qed.

Local Lemma connected_root_declared S T : connected_subtree S T -> In (root S) (tree_vars T).
Proof.
  intro cut. apply (proj2 (connected_subtree_properties (fun _ => star) T S cut)), root_declared.
Qed.

Local Lemma slot_insert_root_in_host insert old new :
  slot_plug insert old new -> In (root insert) (tree_vars old).
Proof.
  intros [prefix [suffix [inputs _]]]%slot_plug_inputs.
  destruct (tree_inputs_remainder old) as [unused order].
  apply (Permutation_in _ (Permutation_sym order)), in_or_app. left.
  rewrite inputs. apply in_or_app. right. now left.
Qed.

Local Lemma child_names Ts T : In T Ts -> incl (tree_vars T) (flat_map tree_vars Ts).
Proof. intros child x inside. apply in_flat_map. now exists T. Qed.

Local Lemma nodup_child_names Ts T :
  NoDup (flat_map tree_vars Ts) -> In T Ts -> NoDup (tree_vars T).
Proof.
  intros distinct [prefix [suffix ->]]%in_split.
  rewrite flat_map_app in distinct. cbn [flat_map] in distinct.
  apply NoDup_app_remove_l in distinct. now apply NoDup_app_remove_r in distinct.
Qed.

Local Lemma disjoint_names (xs ys : list nat) x :
  NoDup (xs ++ ys) -> In x xs -> In x ys -> False.
Proof.
  intros distinct [prefix [suffix ->]]%in_split in_y.
  rewrite <- app_assoc in distinct.
  apply (NoDup_remove_2 prefix (suffix ++ ys) x distinct).
  apply in_or_app. right. now apply in_or_app; right.
Qed.

Local Lemma unique_child_names Ts A B x :
  NoDup (flat_map tree_vars Ts) -> In A Ts -> In B Ts ->
  In x (tree_vars A) -> In x (tree_vars B) -> A = B.
Proof.
  induction Ts as [|T rest IH]; cbn [flat_map In]; [tauto|].
  intros distinct [<-|a] [<-|b] in_a in_b; [reflexivity| | |].
  - exfalso. eapply disjoint_names; [exact distinct|exact in_a|now apply (child_names rest B)].
  - exfalso. eapply disjoint_names; [exact distinct|exact in_b|now apply (child_names rest A)].
  - apply NoDup_app_remove_l in distinct. now apply IH.
Qed.

Local Lemma node_children_distinct P g Y Ts :
  NoDup (tree_vars (Vertex P g Y Ts)) -> NoDup (flat_map tree_vars Ts).
Proof.
  cbn [tree_vars]. intro distinct. inversion distinct as [|? ? _ tail].
  now apply NoDup_app_remove_l in tail.
Qed.

Local Lemma node_root_absent P g Y Ts B :
  NoDup (tree_vars (Vertex P g Y Ts)) -> In B Ts -> ~ In Y (tree_vars B).
Proof.
  cbn [tree_vars]. intros distinct branch inside.
  inversion distinct as [|? ? absent _].
  apply absent, in_or_app. right. now apply (child_names Ts B).
Qed.

Local Lemma cut_in_child S P g Y Ts B :
  NoDup (tree_vars (Vertex P g Y Ts)) ->
  In B Ts -> In (root S) (tree_vars B) ->
  connected_subtree S (Vertex P g Y Ts) -> connected_subtree S B.
Proof.
  intros distinct branch inside local_cut.
  inversion local_cut as [T rooted|P' g' Y' Ts' C child below]; subst.
  - exfalso. apply (node_root_absent P g Y Ts B distinct branch).
    pose proof (rooted_cut_root _ _ rooted) as roots. cbn [root] in roots. now rewrite <- roots.
  - assert (same : B = C).
    { eapply unique_child_names; [exact (node_children_distinct P g Y _ distinct)|exact branch|exact child|exact inside|].
      exact (connected_root_declared S C below). }
    now subst C.
Qed.

Local Lemma cut_at_ambient_root S T :
  NoDup (tree_vars T) -> root S = root T -> connected_subtree S T -> rooted_cut S T.
Proof.
  intros distinct same local_cut. destruct local_cut as [T rooted|P g Y Ts B branch below].
  - exact rooted.
  - cbn [root] in same. exfalso. apply (node_root_absent P g Y Ts B distinct branch).
    rewrite <- same. exact (connected_root_declared S B below).
Qed.

Local Lemma rooted_cuts_split pre S post Ts :
  rooted_cuts (pre ++ S :: post) Ts ->
  exists a T b, Ts = a ++ T :: b /\ rooted_cuts pre a /\ rooted_cut S T /\ rooted_cuts post b.
Proof.
  revert Ts. induction pre as [|v pre IH]; intros Ts cuts.
  - inversion cuts as [|? B ? rest head tail]; subst. exists [], B, rest. repeat split; try assumption. constructor.
  - inversion cuts as [|? T ? rest head tail]; subst.
    destruct (IH rest tail) as (a & U & b & -> & left & center & right).
    exists (T :: a), U, b. repeat split; [now apply cut_cons|assumption|assumption].
Qed.

Local Lemma rooted_cuts_app a b c d :
  rooted_cuts a b -> rooted_cuts c d -> rooted_cuts (a ++ c) (b ++ d).
Proof. intros left right. induction left; cbn [app]; [exact right|]. apply cut_cons; assumption. Qed.

Local Lemma rooted_cut_plug_child insert P g Y pre old new post Ts :
  slot_plug insert old new ->
  (forall T, NoDup (tree_vars T) -> rooted_cut old T -> connected_subtree insert T -> rooted_cut new T) ->
  NoDup (tree_vars (Vertex P g Y Ts)) ->
  rooted_cut (Vertex P g Y (pre ++ old :: post)) (Vertex P g Y Ts) ->
  connected_subtree insert (Vertex P g Y Ts) ->
  rooted_cut (Vertex P g Y (pre ++ new :: post)) (Vertex P g Y Ts).
Proof.
  intros plug IH distinct outer inner.
  inversion outer as [|? ? ? ? ? cuts]; subst.
  destruct (rooted_cuts_split pre old post Ts cuts) as (a & T & b & -> & left & middle & right).
  assert (branch : In T (a ++ T :: b)) by (apply in_or_app; right; now left).
  assert (inside : In (root insert) (tree_vars T)).
  { apply (proj2 (proj2 (proj1 (rooted_cut_properties (fun _ => star)) old T middle))).
    now apply (slot_insert_root_in_host insert old new). }
  apply cut_vertex, rooted_cuts_app; [exact left|].
  apply cut_cons; [|exact right].
  apply IH; [|exact middle|].
  - eapply nodup_child_names; [exact (node_children_distinct P g Y _ distinct)|exact branch].
  - eapply cut_in_child; [exact distinct|exact branch|exact inside|exact inner].
Qed.

Theorem rooted_cut_slot_plug insert old new ambient :
  slot_plug insert old new -> NoDup (tree_vars ambient) ->
  rooted_cut old ambient -> connected_subtree insert ambient -> rooted_cut new ambient.
Proof.
  intro plug. revert ambient.
  induction plug as [|P Y pre old new mid post plug IH|P Y pre mid old new post plug IH];
    intros ambient distinct outer inner.
  - apply cut_at_ambient_root; [exact distinct| |exact inner].
    now apply (rooted_cut_root (Edge (root insert)) ambient).
  - destruct ambient as [X|Q g Z Ts]; inversion outer; subst.
    eapply rooted_cut_plug_child; eassumption.
  - destruct ambient as [X|Q g Z Ts]; inversion outer; subst.
    rewrite app_assoc in outer |- *.
    eapply rooted_cut_plug_child; eassumption.
Qed.

Theorem connected_cut_slot_plug insert old new ambient :
  slot_plug insert old new -> NoDup (tree_vars ambient) ->
  connected_subtree old ambient -> connected_subtree insert ambient -> connected_subtree new ambient.
Proof.
  intros plug distinct outer. revert distinct.
  induction outer as [T cut|P g Y Ts B branch cut IH]; intros distinct inner.
  - apply connected_at_root. eapply rooted_cut_slot_plug; eassumption.
  - eapply connected_in_branch; [exact branch|].
    apply IH.
    + eapply nodup_child_names; [exact (node_children_distinct P g Y _ distinct)|exact branch].
    + eapply cut_in_child; [exact distinct|exact branch| |exact inner].
      apply (proj2 (connected_subtree_properties (fun _ => star) B old cut)).
      now apply (slot_insert_root_in_host insert old new).
Qed.

Corollary connected_slot_plug_typed D insert old new ambient :
  slot_plug insert old new -> planar D ambient -> NoDup (tree_vars ambient) ->
  connected_subtree old ambient -> connected_subtree insert ambient ->
  connected_subtree new ambient /\ planar D new /\ NoDup (tree_vars new).
Proof.
  intros plug typed distinct outer inner.
  pose proof (connected_cut_slot_plug insert old new ambient plug distinct outer inner) as cut.
  split; [exact cut|]. split.
  - now apply (proj1 (connected_subtree_properties D ambient new cut)).
  - now apply (connected_subtree_nodup new ambient cut).
Qed.

Local Lemma lift_slot_plug insert P g Y prefix old new suffix :
  g <= length (prefix ++ old :: suffix) ->
  slot_plug insert old new ->
  slot_plug insert (Vertex P g Y (prefix ++ old :: suffix))
                   (Vertex P g Y (prefix ++ new :: suffix)).
Proof.
  intros bounds plug. rewrite length_app in bounds. cbn [length] in bounds.
  destruct (Nat.le_gt_cases g (length prefix)) as [after_gap|before_gap].
  - set (pre := firstn g prefix). set (mid := skipn g prefix).
    assert (split : prefix = pre ++ mid) by (symmetry; apply firstn_skipn).
    assert (length pre = g) by (unfold pre; rewrite length_firstn, Nat.min_l; lia).
    rewrite split, <- !app_assoc, <- H. now apply plug_after.
  - set (n := g - S (length prefix)).
    set (mid := firstn n suffix). set (post := skipn n suffix).
    assert (split : suffix = mid ++ post) by (symmetry; apply firstn_skipn).
    assert (length mid = n) by (unfold mid; rewrite length_firstn, Nat.min_l; unfold n; lia).
    assert (g = length prefix + S (length mid)) by (unfold n in *; lia).
    rewrite split, H0. now apply plug_before.
Qed.

Theorem slot_plug_input_exists D old insert :
  planar D old -> In (root insert) (tree_inputs old) -> exists new, slot_plug insert old new.
Proof.
  induction old as [X|P g Y Ts IH] using nested_tree_ind; intros typed contains.
  - cbn [tree_inputs] in contains. destruct contains as [->|[]].
    exists insert. apply plug_edge.
  - inversion typed as [|? ? ? ? _ bound _ children]; subst.
    cbn [tree_inputs] in contains.
    apply in_flat_map in contains as (old & occurs & input).
    pose proof (proj1 (Forall_forall _ _) IH old occurs) as replace_old.
    pose proof (proj1 (Forall_forall _ _) children old occurs) as typed_old.
    destruct (replace_old typed_old input) as [new plug].
    apply in_split in occurs as (prefix & suffix & ->).
    exists (Vertex P g Y (prefix ++ new :: suffix)).
    now apply lift_slot_plug.
Qed.

Definition slot_input_index {insert old new} (slot : slot_context insert old new) : nat :=
  length (slot_inputs (slot_context_left slot)).

Lemma slot_context_boundary_inputs insert old new (slot : slot_context insert old new) :
  let pre := slot_inputs (slot_context_left slot) in
  let post := slot_inputs (slot_context_right slot) in
  tree_inputs old = pre ++ root insert :: post /\
  tree_inputs new = pre ++ tree_inputs insert ++ post.
Proof.
  intros pre post. rewrite <- (slot_inputs_exact old), <- (slot_inputs_exact new).
  rewrite (slot_context_old_word slot), (slot_context_new_word slot).
  unfold slot_inputs at 1 2. rewrite !flat_map_app. cbn [flat_map app].
  change (pre ++ root insert :: post = pre ++ root insert :: post /\
    pre ++ slot_inputs (slot_word insert) ++ post = pre ++ tree_inputs insert ++ post).
  now rewrite slot_inputs_exact.
Qed.

Theorem slot_context_matching_index insert old new (slot : slot_context insert old new) :
  nth_error (tree_inputs old) (slot_input_index slot) = Some (root insert).
Proof.
  destruct (slot_context_boundary_inputs insert old new slot) as [outer _].
  unfold slot_input_index. rewrite outer, nth_error_app2 by lia.
  now rewrite Nat.sub_diag.
Qed.

Lemma tree_inputs_nodup T : NoDup (tree_vars T) -> NoDup (tree_inputs T).
Proof.
  intro distinct. destruct (tree_inputs_remainder T) as [unused order].
  eapply NoDup_app_remove_r, (Permutation_NoDup order distinct).
Qed.

Local Lemma nth_error_nodup_index {A} (xs : list A) x i j :
  NoDup xs -> nth_error xs i = Some x -> nth_error xs j = Some x -> i = j.
Proof.
  revert i j. induction xs as [|a rest IH]; intros [|i] [|j] distinct first second;
    cbn [nth_error] in *; try discriminate; try reflexivity.
  all: inversion distinct as [|? ? absent tail]; subst.
  - inversion first; subst. exfalso. apply absent. now apply nth_error_In with (n := j).
  - inversion second; subst. exfalso. apply absent. now apply nth_error_In with (n := i).
  - f_equal. eauto.
Qed.

Theorem slot_context_same_input_index rho insert old new insert' old' new'
    (source : slot_context insert old new) (target : slot_context insert' old' new') :
  tree_inputs old' = map rho (tree_inputs old) ->
  root insert' = rho (root insert) ->
  NoDup (tree_inputs old') ->
  slot_input_index target = slot_input_index source.
Proof.
  intros inputs roots distinct.
  eapply nth_error_nodup_index;
    [exact distinct|apply slot_context_matching_index|].
  rewrite inputs, nth_error_map, slot_context_matching_index. now rewrite roots.
Qed.

Local Lemma split_same_length {A} (p q : list A) (x y : A) s t :
  length p = length q -> p ++ x :: s = q ++ y :: t ->
  p = q /\ x = y /\ s = t.
Proof.
  revert q. induction p as [|a p IH]; intros [|b q] lengths rows; cbn [length app] in *;
    try discriminate.
  - now inversion rows.
  - injection lengths as tail. injection rows as head rest.
    destruct (IH q tail rest) as (-> & -> & ->). now subst b.
Qed.

Theorem slot_context_mapped_split rho insert old new insert' old' new'
    (source : slot_context insert old new) (target : slot_context insert' old' new') :
  tree_inputs old' = map rho (tree_inputs old) ->
  root insert' = rho (root insert) ->
  NoDup (tree_inputs old') ->
  slot_input_index target = slot_input_index source /\
  slot_inputs (slot_context_left target) = map rho (slot_inputs (slot_context_left source)) /\
  slot_inputs (slot_context_right target) = map rho (slot_inputs (slot_context_right source)).
Proof.
  intros outer_inputs inner_root distinct.
  pose proof (slot_context_same_input_index rho insert old new insert' old' new'
    source target outer_inputs inner_root distinct) as index.
  split; [exact index|].
  destruct (slot_context_boundary_inputs insert old new source) as [lhs_before _].
  destruct (slot_context_boundary_inputs insert' old' new' target) as [rhs_before _].
  rewrite lhs_before, map_app in outer_inputs. cbn [map] in outer_inputs.
  rewrite rhs_before in outer_inputs.
  unfold slot_input_index in index. rewrite <- (length_map rho (slot_inputs (slot_context_left source))) in index.
  destruct (split_same_length _ _ _ _ _ _ index outer_inputs) as (left & _ & right).
  now split.
Qed.

Theorem slot_context_mapped_boundary rho insert old new insert' old' new'
    (source : slot_context insert old new) (target : slot_context insert' old' new') :
  tree_inputs old' = map rho (tree_inputs old) ->
  tree_inputs insert' = map rho (tree_inputs insert) ->
  root insert' = rho (root insert) ->
  root old' = rho (root old) ->
  NoDup (tree_inputs old') ->
  slot_input_index target = slot_input_index source /\
  tree_inputs new' = map rho (tree_inputs new) /\ root new' = rho (root new).
Proof.
  intros outer_inputs inner_inputs inner_root outer_root distinct.
  destruct (slot_context_mapped_split rho insert old new insert' old' new'
    source target outer_inputs inner_root distinct) as (index & left & right).
  split; [exact index|].
  destruct (slot_context_boundary_inputs insert old new source) as [_ lhs_after].
  destruct (slot_context_boundary_inputs insert' old' new' target) as [_ rhs_after].
  split.
  - now rewrite rhs_after, lhs_after, left, right, inner_inputs, !map_app.
  - rewrite (slot_plug_root insert' old' new' (slot_context_plug target)).
    now rewrite (slot_plug_root insert old new (slot_context_plug source)).
Qed.

Theorem corresponding_connected_slot_plug D U rho insert old new insert' old'
    (source : slot_context insert old new) :
  planar D U -> NoDup (tree_vars U) ->
  connected_subtree old' U -> connected_subtree insert' U ->
  tree_inputs old' = map rho (tree_inputs old) ->
  tree_inputs insert' = map rho (tree_inputs insert) ->
  root insert' = rho (root insert) ->
  root old' = rho (root old) ->
  exists new' (target : slot_context insert' old' new'),
    connected_subtree new' U /\ planar D new' /\ NoDup (tree_vars new') /\
    slot_input_index target = slot_input_index source /\
    tree_inputs new' = map rho (tree_inputs new) /\ root new' = rho (root new).
Proof.
  intros ambient distinct outer inner outer_inputs inner_inputs inner_root outer_root.
  assert (inside : In (root insert') (tree_inputs old')).
  { apply nth_error_In with (n := slot_input_index source).
    rewrite outer_inputs, nth_error_map, slot_context_matching_index. now rewrite inner_root. }
  pose proof (proj1 (connected_subtree_properties D U old' outer) ambient) as outer_typed.
  destruct (slot_plug_input_exists D old' insert' outer_typed inside) as [new' plug].
  pose proof (connected_subtree_nodup old' U outer distinct) as outer_names.
  pose (target := slot_context_of_plug insert' old' new' plug outer_names).
  exists new', target.
  destruct (connected_slot_plug_typed D insert' old' new' U plug ambient distinct outer inner)
    as (connected & typed & names).
  destruct (slot_context_mapped_boundary rho insert old new insert' old' new' source target
    outer_inputs inner_inputs inner_root outer_root (tree_inputs_nodup old' outer_names))
    as (same_index & same_inputs & same_root).
  repeat split; assumption.
Qed.

Corollary slot_context_edge_host X insert new (slot : slot_context insert (Edge X) new) :
  new = insert /\ slot_input_index slot = 0.
Proof.
  split.
  - pose proof (slot_context_plug slot) as plug. now inversion plug.
  - pose proof (slot_context_matching_index insert (Edge X) new slot) as selected.
    assert (slot_input_index slot < length (tree_inputs (Edge X))) by
      (apply nth_error_Some; rewrite selected; discriminate).
    cbn [tree_inputs length] in H. lia.
Qed.

Corollary slot_context_edge_insert X old new (slot : slot_context (Edge X) old new) :
  new = old.
Proof. apply (slot_plug_edge_unit X old new (slot_context_plug slot)). Qed.

Theorem corresponding_slot_gaps rho insert old new insert' old' new'
    (source : slot_context insert old new) (target : slot_context insert' old' new') og ig :
  slot_input_index target = slot_input_index source ->
  tree_inputs insert' = map rho (tree_inputs insert) ->
  outer_image target og = outer_image source og /\
  inner_image target ig = inner_image source ig /\
  (slot_neighbouring_gaps (slot_input_index target) (length (tree_inputs insert')) og ig <->
   slot_neighbouring_gaps (slot_input_index source) (length (tree_inputs insert)) og ig).
Proof.
  intros at_input inputs. unfold outer_image, inner_image, slot_input_index in *.
  rewrite at_input, inputs, length_map. tauto.
Qed.
