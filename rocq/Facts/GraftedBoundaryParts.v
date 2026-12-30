(* Record where each argument was grafted so each face occurrence
   retains its origin even when it has the same sign and generator. *)
From Stdlib Require Import Lists.List Lia.
From CaTTExp.Kernel Require Import Coherence.
From CaTTExp.Facts Require Import BoundarySlots GraftBoundary.
From CaTTExp.Facts Require Import CoherenceDomain.
Import ListNotations.

Inductive grafted_tree : Type :=
| graft_input : nat -> gcell -> grafted_tree
| graft_node : nat -> list grafted_tree -> grafted_tree.

Fixpoint graft_host (T : grafted_tree) : gcell :=
  match T with
  | graft_input X _ => GE X
  | graft_node c Ts => GN c (map graft_host Ts)
  end.

Fixpoint graft_result (T : grafted_tree) : gcell :=
  match T with
  | graft_input _ K => K
  | graft_node c Ts => GN c (map graft_result Ts)
  end.

Fixpoint graft_args (T : grafted_tree) : list gcell :=
  match T with
  | graft_input _ K => [K]
  | graft_node _ Ts => concat (map graft_args Ts)
  end.

Definition grafted_embed {A} D c (shape : A -> gcell)
    (packet : A -> list (bool * gcell)) (slot : list A * A * list A) :=
  let '(pre, T, post) := slot in
  shift_faces (Nat.odd (child_prefix_degree D c (map shape pre)))
    (fun H => GN c (map shape pre ++ H :: map shape post)) (packet T).

Definition grafted_forest_faces {A} D c (shape : A -> gcell)
    (packet : A -> list (bool * gcell)) (Ts : list A) :=
  flat_map (grafted_embed D c shape packet) (list_slots Ts).

Fixpoint grafted_host_boundary D (T : grafted_tree) : list (bool * gcell) :=
  match T with
  | graft_input _ _ => []
  | graft_node c Ts =>
    local_boundary D c (map graft_result Ts) ++
    grafted_forest_faces D c fst snd
      (map (fun U => (graft_result U, grafted_host_boundary D U)) Ts)
  end.

Fixpoint grafted_argument_boundary D (T : grafted_tree) : list (bool * gcell) :=
  match T with
  | graft_input _ K => boundary D K
  | graft_node c Ts =>
    grafted_forest_faces D c fst snd
      (map (fun U => (graft_result U, grafted_argument_boundary D U)) Ts)
  end.

Lemma grafted_tree_ind_nested (P : grafted_tree -> Prop) :
  (forall X K, P (graft_input X K)) ->
  (forall c Ts, Forall P Ts -> P (graft_node c Ts)) ->
  forall T, P T.
Proof.
  intros input node. fix IH 1. intros [X K|c Ts].
  - apply input.
  - apply node. induction Ts as [|T Ts tail]; [constructor|].
    constructor; [apply IH|exact tail].
Qed.

Lemma grafted_forest_faces_map {A B} D c (shape : B -> gcell) packet (f : A -> B) Ts :
  grafted_forest_faces D c shape packet (map f Ts) =
  grafted_forest_faces D c (fun T => shape (f T)) (fun T => packet (f T)) Ts.
Proof.
  unfold grafted_forest_faces. rewrite list_slots_map, flat_map_mapped.
  apply flat_map_ext. intros [[pre T] post]. unfold grafted_embed.
  now rewrite !map_map.
Qed.

Lemma grafted_host_boundary_node D c Ts :
  grafted_host_boundary D (graft_node c Ts) =
  local_boundary D c (map graft_result Ts) ++
  grafted_forest_faces D c graft_result (grafted_host_boundary D) Ts.
Proof.
  cbn [grafted_host_boundary]. now rewrite grafted_forest_faces_map.
Qed.

Lemma grafted_argument_boundary_node D c Ts :
  grafted_argument_boundary D (graft_node c Ts) =
  grafted_forest_faces D c graft_result (grafted_argument_boundary D) Ts.
Proof.
  cbn [grafted_argument_boundary]. now rewrite grafted_forest_faces_map.
Qed.

Definition graft_forest_args (Ts : list grafted_tree) := concat (map graft_args Ts).

Lemma graft_forest_args_app pre post :
  graft_forest_args (pre ++ post) = graft_forest_args pre ++ graft_forest_args post.
Proof. unfold graft_forest_args. now rewrite map_app, concat_app. Qed.

Lemma graft_realize T rest :
  graft (graft_host T) (graft_args T ++ rest) = (graft_result T,rest).
Proof.
  revert rest. induction T as [X K|c Ts IH] using grafted_tree_ind_nested; intro rest; [reflexivity|].
  assert (forest : forall trailing,
    graft_forest (map graft_host Ts) (graft_forest_args Ts ++ trailing) =
      (map graft_result Ts,trailing)).
  { clear rest. induction IH as [|T Ts head _ tail]; intro trailing; [reflexivity|].
    change (graft_forest (map graft_host (T :: Ts))
      ((graft_args T ++ graft_forest_args Ts) ++ trailing) = (map graft_result (T :: Ts),trailing)).
    rewrite <- app_assoc. cbn [map graft_forest]. now rewrite head, tail. }
  cbn [graft_host graft_result graft_args graft]. fold graft_forest.
  now rewrite forest.
Qed.

Lemma graft_forest_realize Ts rest :
  graft_forest (map graft_host Ts) (graft_forest_args Ts ++ rest) = (map graft_result Ts,rest).
Proof.
  induction Ts as [|T Ts IH]; [reflexivity|].
  change (graft_forest (map graft_host (T :: Ts)) ((graft_args T ++ graft_forest_args Ts) ++ rest) =
    (map graft_result (T :: Ts),rest)).
  rewrite <- app_assoc. cbn [map graft_forest]. now rewrite graft_realize, IH.
Qed.

Lemma graft_args_length T : length (graft_args T) = leaves (graft_host T).
Proof.
  induction T as [X K|c Ts IH] using grafted_tree_ind_nested; [reflexivity|].
  change (length (graft_forest_args Ts) = sum leaves (map graft_host Ts)).
  induction IH as [|T Ts width _ tail]; [reflexivity|].
  change (length (graft_args T ++ graft_forest_args Ts) =
    leaves (graft_host T) + sum leaves (map graft_host Ts)).
  now rewrite length_app, width, tail.
Qed.

Lemma graft_forest_args_length Ts :
  length (graft_forest_args Ts) = sum leaves (map graft_host Ts).
Proof.
  induction Ts as [|T Ts IH]; [reflexivity|].
  change (length (graft_args T ++ graft_forest_args Ts) =
    leaves (graft_host T) + sum leaves (map graft_host Ts)).
  now rewrite length_app, graft_args_length, IH.
Qed.

Lemma graft_result_degree D T :
  degree D (graft_result T) = degree D (graft_host T) + sum (degree D) (graft_args T).
Proof.
  destruct (filled_graft_all D (graft_host T) (graft_args T) (graft_args_length T))
    as (H & filled & grade).
  specialize (filled []).
  rewrite graft_realize in filled. now injection filled as <-.
Qed.

Lemma graft_forest_result_degree D Ts :
  sum (degree D) (map graft_result Ts) =
  sum (degree D) (map graft_host Ts) + sum (degree D) (graft_forest_args Ts).
Proof.
  induction Ts as [|T Ts IH]; [reflexivity|].
  change (degree D (graft_result T) + sum (degree D) (map graft_result Ts) =
    degree D (graft_host T) + sum (degree D) (map graft_host Ts) +
    sum (degree D) (graft_args T ++ graft_forest_args Ts)).
  rewrite sum_app, graft_result_degree. lia.
Qed.

Local Lemma flat_map_permutation_split {A B} (whole lefts rights : A -> list B) xs :
  (forall x, In x xs -> Permutation (whole x) (lefts x ++ rights x)) ->
  Permutation (flat_map whole xs) (flat_map lefts xs ++ flat_map rights xs).
Proof.
  intros split. induction xs as [|x xs IH]; [reflexivity|].
  cbn [flat_map].
  etransitivity.
  - apply Permutation_app; [apply split; now left|apply IH; intros y inside; apply split; now right].
  - rewrite <- !app_assoc. apply Permutation_app_head.
    apply Permutation_app_swap_app.
Qed.

Local Lemma grafted_forest_kernel_boundary D c Ts :
  flat_map (embedded_boundary D c) (list_slots (map graft_result Ts)) =
  grafted_forest_faces D c graft_result (fun T => boundary D (graft_result T)) Ts.
Proof.
  unfold grafted_forest_faces. rewrite list_slots_map, flat_map_mapped.
  apply flat_map_ext. intros [[pre T] post]. apply child_faces_shift.
Qed.

Theorem grafted_boundary_parts D T :
  Permutation (boundary D (graft_result T))
    (grafted_host_boundary D T ++ grafted_argument_boundary D T).
Proof.
  induction T as [X K|c Ts IH] using grafted_tree_ind_nested; [reflexivity|].
  cbn [graft_result]. rewrite boundary_node_slots, grafted_forest_kernel_boundary.
  rewrite (grafted_host_boundary_node D c Ts).
  rewrite (grafted_argument_boundary_node D c Ts).
  rewrite <- (app_assoc (local_boundary D c (map graft_result Ts))
    (grafted_forest_faces D c graft_result (grafted_host_boundary D) Ts)
    (grafted_forest_faces D c graft_result (grafted_argument_boundary D) Ts)).
  apply Permutation_app_head.
  unfold grafted_forest_faces. apply flat_map_permutation_split.
  intros [[pre T] post] occurrence.
  pose proof (list_slot_shape Ts pre T post occurrence) as ->.
  unfold grafted_embed, shift_faces.
  rewrite <- map_app. apply Permutation_map.
  apply (proj1 (Forall_forall _ _) IH T), in_or_app.
  now right; left.
Qed.

Lemma grafted_child_prefix_degree D c pre :
  child_prefix_degree D c (map graft_result pre) =
  child_prefix_degree D c (map graft_host pre) + sum (degree D) (graft_forest_args pre).
Proof.
  unfold child_prefix_degree. rewrite !length_map, graft_forest_result_degree. lia.
Qed.

Lemma graft_node_slot c pre post G middle rest :
  length middle = leaves G ->
  graft (GN c (map graft_host pre ++ G :: map graft_host post))
    (graft_forest_args pre ++ middle ++ graft_forest_args post ++ rest) =
    (GN c (map graft_result pre ++ fst (graft G middle) :: map graft_result post),rest).
Proof.
  intro width.
  cbn [graft]. fold graft_forest.
  rewrite graft_forest_app, graft_forest_realize. cbn [graft_forest].
  now rewrite graft_append_rest, graft_forest_realize by exact width.
Qed.

Local Lemma map_flat_map_graft {A B C} (f : B -> C) (g : A -> list B) xs :
  map f (flat_map g xs) = flat_map (fun x => map f (g x)) xs.
Proof. induction xs; cbn [flat_map]; [reflexivity|now rewrite map_app, IHxs]. Qed.

Local Lemma list_slots_flat {A B} (f : A -> list B) Ts :
  list_slots (flat_map f Ts) =
  flat_map (fun '(pre,T,post) =>
    map (fun '(l,K,r) => (flat_map f pre ++ l,K,r ++ flat_map f post)) (list_slots (f T)))
    (list_slots Ts).
Proof.
  induction Ts as [|T Ts IH]; [reflexivity|].
  cbn [flat_map list_slots]. rewrite list_slots_app, IH. cbn [app].
  f_equal.
  rewrite map_flat_map_graft, !flat_map_mapped. apply flat_map_ext. intros [[pre U] post].
  rewrite map_map. apply map_ext. intros [[l K] r].
  cbn [flat_map]. now rewrite app_assoc.
Qed.

Lemma grafted_argument_slots Ts :
  list_slots (graft_forest_args Ts) =
  flat_map (fun '(pre,T,post) =>
    map (fun '(l,K,r) => (graft_forest_args pre ++ l,K,r ++ graft_forest_args post))
      (list_slots (graft_args T)))
    (list_slots Ts).
Proof.
  assert (as_flat : forall forest, graft_forest_args forest = flat_map graft_args forest).
  { induction forest as [|T forest IH]; [reflexivity|].
    change (graft_args T ++ graft_forest_args forest = graft_args T ++ flat_map graft_args forest).
    now rewrite IH. }
  rewrite as_flat, list_slots_flat. apply flat_map_ext. intros [[pre T] post].
  now rewrite !as_flat.
Qed.

Definition grafted_argument_faces D H g o
    (slot : list gcell * gcell * list gcell) :=
  let '(before,K,after) := slot in
  shift_faces
    (Nat.odd ((if o + length before <? g then 0 else degree D H) + sum (degree D) before))
    (fun F => fst (graft H (before ++ F :: after))) (boundary D K).

Local Lemma grafted_argument_faces_child D c pre T post l K r g o :
  stands D g o (GN c (map graft_host (pre ++ T :: post))) ->
  In (l,K,r) (list_slots (graft_args T)) ->
  grafted_argument_faces D (GN c (map graft_host (pre ++ T :: post))) g o
    (graft_forest_args pre ++ l,K,r ++ graft_forest_args post) =
  shift_faces
    (Nat.odd (child_prefix_degree D c (map graft_result pre)))
    (fun F => GN c (map graft_result pre ++ F :: map graft_result post))
    (grafted_argument_faces D (graft_host T) g
      (o + sum leaves (map graft_host pre)) (l,K,r)).
Proof.
  intros fits argument.
  pose proof (list_slot_shape (graft_args T) l K r argument) as args_shape.
  pose proof (graft_args_length T) as args_width. rewrite args_shape, length_app in args_width.
  cbn [length] in args_width.
  destruct (every_leaf_context (graft_host T) (length l) ltac:(lia)) as
    (X & hole & hole_shape & index).
  rewrite map_app in fits |- *. cbn [map] in fits |- *.
  pose proof fits as whole_fit.
  apply node_stands in fits as [root_fit forest_fit].
  apply forest_stands_app in forest_fit as [pre_fit [child_fit post_fit]].
  set (width := sum leaves (map graft_host pre)) in *.
  pose proof (leaf_prefix_degree_at_gap D hole X g (o + width)) as child_prefix.
  specialize (child_prefix ltac:(now rewrite <- hole_shape)).
  rewrite <- hole_shape, index in child_prefix.
  pose proof (leaf_prefix_degree_at_gap D
    (leaf_under c (map graft_host pre) hole (map graft_host post)) X g o) as full_prefix.
  cbn [fill_leaf leaves_before leaf_prefix_degree] in full_prefix.
  rewrite <- hole_shape, index in full_prefix.
  specialize (full_prefix whole_fit). fold width in full_prefix.
  rewrite child_prefix in full_prefix.
  cbn [grafted_argument_faces]. rewrite shift_faces_compose, <- Nat.odd_add.
  rewrite length_app, graft_forest_args_length. fold width.
  rewrite sum_app.
  rewrite grafted_child_prefix_degree.
  replace (o + (width + length l)) with (o + width + length l) in * by lia.
  lazymatch goal with |- shift_faces (Nat.odd ?lhs) _ _ = shift_faces (Nat.odd ?rhs) _ _ =>
    replace rhs with lhs by lia
  end.
  unfold shift_faces. apply map_ext. intros [s F]. f_equal.
  rewrite <- app_assoc. cbn [app].
  replace (l ++ F :: r ++ graft_forest_args post) with
    ((l ++ F :: r) ++ graft_forest_args post ++ []) by (rewrite app_nil_r, <- app_assoc; reflexivity).
  rewrite (graft_node_slot c pre post (graft_host T) (l ++ F :: r) [])
    by (rewrite length_app; exact args_width).
  reflexivity.
Qed.

Local Lemma flat_map_flat_map_graft {A B C} (f : B -> list C) (g : A -> list B) xs :
  flat_map f (flat_map g xs) = flat_map (fun x => flat_map f (g x)) xs.
Proof. induction xs; cbn [flat_map]; [reflexivity|now rewrite flat_map_app, IHxs]. Qed.

Local Lemma flat_map_ext_in_graft {A B} (f g : A -> list B) xs :
  (forall x, In x xs -> f x = g x) -> flat_map f xs = flat_map g xs.
Proof.
  intros agree. induction xs as [|x xs IH]; [reflexivity|].
  cbn [flat_map]. rewrite agree by now left.
  rewrite IH; [reflexivity|]. intros y inside. apply agree. now right.
Qed.

Theorem grafted_argument_boundary_exact D T g o :
  stands D g o (graft_host T) ->
  grafted_argument_boundary D T =
  flat_map (grafted_argument_faces D (graft_host T) g o) (list_slots (graft_args T)).
Proof.
  revert o. induction T as [X K|c Ts IH] using grafted_tree_ind_nested; intros o fits.
  - cbn [graft_host graft_args grafted_argument_boundary list_slots map flat_map grafted_argument_faces].
    rewrite app_nil_r. cbn [length degree sum fold_right graft fst].
    destruct (o + 0 <? g); unfold shift_faces.
    all: transitivity (map (fun p => p) (boundary D K));
      [symmetry; apply map_id|apply map_ext; intros [s G]; now destruct s].
  - change (grafted_argument_boundary D (graft_node c Ts) =
      flat_map (grafted_argument_faces D (graft_host (graft_node c Ts)) g o)
        (list_slots (graft_forest_args Ts))).
    rewrite grafted_argument_boundary_node, grafted_argument_slots.
    unfold grafted_forest_faces.
    rewrite flat_map_flat_map_graft.
    apply flat_map_ext_in_graft. intros [[pre T] post] occurrence.
    pose proof (list_slot_shape Ts pre T post occurrence) as structure.
    assert (child_fit : stands D g (o + sum leaves (map graft_host pre)) (graft_host T)).
    { rewrite structure in fits. cbn [graft_host] in fits. rewrite map_app in fits.
      apply node_stands in fits as [_ fit].
      apply forest_stands_app in fit as [_ [fit _]]. exact fit. }
    pose proof (proj1 (Forall_forall _ _) IH T) as child_formula.
    specialize (child_formula ltac:(rewrite structure; apply in_or_app; now right; left) _ child_fit).
    unfold grafted_embed. rewrite child_formula. unfold shift_faces at 1.
    rewrite map_flat_map_graft, flat_map_mapped.
    apply flat_map_ext_in_graft. intros [[l K] r] member.
    rewrite structure in fits. symmetry.
    replace (graft_host (graft_node c Ts)) with (GN c (map graft_host (pre ++ T :: post)))
      by now rewrite <- structure.
    exact (grafted_argument_faces_child D c pre T post l K r g o fits member).
Qed.

Lemma grafted_tree_complete H Ks :
  length Ks = leaves H ->
  exists T, graft_host T = H /\ graft_args T = Ks.
Proof.
  revert Ks. induction H as [X|c Gs IH] using CoherenceDomain.gcell_ind_nested; intros Ks width.
  - destruct Ks as [|K [|J more]]; try discriminate.
    exists (graft_input X K). now split.
  - change (length Ks = sum leaves Gs) in width.
    assert (forest : forall args, length args = sum leaves Gs ->
      exists Ts, map graft_host Ts = Gs /\ graft_forest_args Ts = args).
    { clear Ks width. induction IH as [|G Gs head _ tail]; intros args width.
      - destruct args; [|discriminate]. exists []. now split.
      - change (length args = leaves G + sum leaves Gs) in width.
        set (pre := firstn (leaves G) args).
        set (post := skipn (leaves G) args).
        assert (len_pre : length pre = leaves G) by (unfold pre; rewrite length_firstn; lia).
        assert (len_post : length post = sum leaves Gs) by (unfold post; rewrite length_skipn; lia).
        destruct (head pre len_pre) as (T & host_head & args_head).
        destruct (tail post len_post) as (Ts & host_tail & args_tail).
        exists (T :: Ts). split; [cbn [map]; now rewrite host_head, host_tail|].
        change (graft_args T ++ graft_forest_args Ts = args).
        rewrite args_head, args_tail. unfold pre, post. apply firstn_skipn. }
    destruct (forest Ks width) as (Ts & hosts & args).
    exists (graft_node c Ts). split; [cbn [graft_host]; now rewrite hosts|exact args].
Qed.
