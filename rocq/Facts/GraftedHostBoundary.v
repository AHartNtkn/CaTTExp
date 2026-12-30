(* The face terms arising from labels of the graft host. *)
From Stdlib Require Import Lists.List Bool.Bool Lia.
From CaTTExp.Kernel Require Import Coherence.
From CaTTExp.Facts Require Import BoundaryFaces BoundarySlots CoherenceDomain
  GraftBoundary GraftedBoundaryParts SimultaneousWhiskGeneratorZero.
Import ListNotations.

Local Lemma boundary_preserves_leaves D G :
  forall s F, In (s,F) (boundary D G) -> leaves F = leaves G.
Proof.
  induction G as [X|c Gs IH] using CoherenceDomain.gcell_ind_nested.
  - cbn [boundary]. contradiction.
  - intros s F face. apply boundary_node in face as [root|child].
    + destruct root as (? & ? & ? & ? & _ & [[_ ->]|[_ ->]]); reflexivity.
    + destruct child as (pre & K & post & s' & H & -> & occurs & -> & _).
      rewrite Forall_forall in IH.
      assert (in_forest : In K (pre ++ K :: post)) by (apply in_or_app; now right; left).
      specialize (IH K in_forest s' H occurs).
      change (sum leaves (pre ++ H :: post) = sum leaves (pre ++ K :: post)).
      rewrite !sum_app. change (sum leaves pre + (leaves H + sum leaves post) =
        sum leaves pre + (leaves K + sum leaves post)).
      now rewrite IH.
Qed.

Local Lemma name_boundary_at_positive D c :
  name_boundary D c <> [] -> levels (D c) <> 0.
Proof.
  unfold name_boundary. destruct (D c); cbn [levels]; congruence.
Qed.

Local Lemma shift_faces_app q f a b :
  shift_faces q f (a ++ b) = shift_faces q f a ++ shift_faces q f b.
Proof. unfold shift_faces. apply map_app. Qed.

Local Lemma slot_prefix_split D g o pre current post :
  o + length pre <= g <= o + length pre + length current ->
  sum (degree D) (firstn (g-o) (pre ++ current ++ post)) =
    sum (degree D) pre + sum (degree D) (firstn (g-(o + length pre)) current).
Proof.
  intros bounds.
  replace (g-o) with (length pre + (g-(o + length pre))) by lia.
  rewrite sum_firstn_app, firstn_app.
  replace (g - (o + length pre) - length current) with 0 by lia.
  cbn [firstn]. now rewrite app_nil_r.
Qed.

Local Lemma graft_host_root_faces D c Ts g o :
  (levels (D c) = 0 \/ o + sum leaves (firstn (gap_of (view (D c))) (map graft_host Ts)) = g) ->
  local_boundary D c (map graft_result Ts) =
    shift_faces (Nat.odd (sum (degree D) (firstn (g-o) (graft_forest_args Ts))))
      (fun F => fst (graft F (graft_forest_args Ts))) (local_boundary D c (map graft_host Ts)).
Proof.
  (* The root stands at the gap of the host, fixing the argument prefix. *)
  intros root. unfold local_boundary.
  destruct (name_boundary D c) as [|face faces] eqn:available; [reflexivity|].
  destruct root as [zero|at_gap].
  { exfalso. apply (name_boundary_at_positive D c); congruence. }
  set (h := gap_of (view (D c))) in *.
  rewrite !firstn_map in at_gap |- *. rewrite graft_forest_result_degree.
  assert (prefix : firstn (g-o) (graft_forest_args Ts) = graft_forest_args (firstn h Ts)).
  { replace (g-o) with (length (graft_forest_args (firstn h Ts))) by
      (rewrite graft_forest_args_length; lia).
    replace (graft_forest_args Ts) with (graft_forest_args (firstn h Ts ++ skipn h Ts))
      by now rewrite firstn_skipn.
    rewrite graft_forest_args_app, firstn_app, firstn_all, Nat.sub_diag.
    cbn [firstn]. now rewrite app_nil_r. }
  rewrite prefix. unfold shift_faces. rewrite map_map. apply map_ext.
  intros [s n]. rewrite Nat.odd_add.
  pose proof (graft_realize (graft_node n Ts) []) as realized.
  change (graft (GN n (map graft_host Ts)) (graft_forest_args Ts ++ []) =
    (GN n (map graft_result Ts), [])) in realized.
  rewrite app_nil_r in realized. rewrite realized. cbn [fst].
  now rewrite firstn_map, xorb_assoc.
Qed.

Theorem graft_host_boundary_at_gap D T g o :
  stands D g o (graft_host T) ->
  grafted_host_boundary D T =
    shift_faces (Nat.odd (sum (degree D) (firstn (g-o) (graft_args T))))
      (fun F => fst (graft F (graft_args T))) (boundary D (graft_host T)).
Proof.
  revert o. induction T as [X K|c Ts IH] using grafted_tree_ind_nested; intros o fitted.
  - reflexivity.
  - cbn [graft_host] in fitted.
    apply node_stands in fitted as [root children].
    change (grafted_host_boundary D (graft_node c Ts) =
      shift_faces (Nat.odd (sum (degree D) (firstn (g-o) (graft_forest_args Ts))))
        (fun F => fst (graft F (graft_forest_args Ts))) (boundary D (GN c (map graft_host Ts)))).
    rewrite grafted_host_boundary_node, boundary_node_slots, shift_faces_app.
    f_equal; [now apply graft_host_root_faces|].
    unfold grafted_forest_faces. rewrite list_slots_map, flat_map_mapped.
    unfold shift_faces at 1. rewrite !flat_map_concat_map, concat_map, map_map.
    f_equal.
    apply map_ext_in. intros [[pre T] post] slot.
    pose proof (list_slot_shape _ _ _ _ slot) as shape. subst Ts.
    assert (inside : In T (pre ++ T :: post)) by (apply in_or_app; now right; left).
    rewrite Forall_forall in IH. specialize (IH T inside).
    rewrite map_app in children. apply forest_stands_app in children as [_ [child _]].
    rewrite <- graft_forest_args_length in child.
    specialize (IH _ child).
    unfold grafted_embed. rewrite child_faces_shift, IH.
    fold (shift_faces (Nat.odd (sum (degree D)
      (firstn (g-o) (graft_forest_args (pre ++ T :: post)))))
      (fun F => fst (graft F (graft_forest_args (pre ++ T :: post))))
      (shift_faces (Nat.odd (child_prefix_degree D c (map graft_host pre)))
        (fun F => GN c (map graft_host pre ++ F :: map graft_host post))
        (boundary D (graft_host T)))).
    rewrite !shift_faces_compose.
    destruct (stands_support D _ _ _ child) as [zero|within].
    { destruct (zero_degree_piece_boundary_and_gap D _ zero) as [empty _].
      now rewrite empty. }
    (* A positive-degree child contains the gap, including either end. *)
    assert (args_split : graft_forest_args (pre ++ T :: post) =
      graft_forest_args pre ++ graft_args T ++ graft_forest_args post) by apply graft_forest_args_app.
    rewrite args_split.
    rewrite slot_prefix_split by now rewrite graft_args_length.
    rewrite grafted_child_prefix_degree, !Nat.odd_add.
    unfold shift_faces. apply map_ext_in. intros [s F] occurrence.
    assert (width : length (graft_args T) = leaves F).
    { rewrite graft_args_length. symmetry. eapply boundary_preserves_leaves; eassumption. }
    pose proof (graft_node_slot c pre post F (graft_args T) [] width) as grafted.
    rewrite app_nil_r in grafted. rewrite grafted. cbn [fst].
    f_equal. now destruct s,
      (Nat.odd (child_prefix_degree D c (map graft_host pre))),
      (Nat.odd (sum (degree D) (graft_forest_args pre))),
      (Nat.odd (sum (degree D) (firstn (g - (o + length (graft_forest_args pre))) (graft_args T)))).
Qed.

(* The two groups of occurrences give the Leibniz rule for a full graft. *)
Theorem graft_boundary_at_gap D H Ks g o :
  length Ks = leaves H ->
  stands D g o H ->
  Permutation (boundary D (fst (graft H Ks)))
    (shift_faces (Nat.odd (sum (degree D) (firstn (g-o) Ks)))
       (fun F => fst (graft F Ks)) (boundary D H) ++
     flat_map (grafted_argument_faces D H g o) (list_slots Ks)).
Proof.
  intros width fitted.
  destruct (grafted_tree_complete H Ks width) as (T & <- & <-).
  pose proof (graft_realize T []) as realized. rewrite app_nil_r in realized.
  rewrite realized. cbn [fst].
  pose proof (grafted_boundary_parts D T) as parts.
  now rewrite (graft_host_boundary_at_gap D T g o fitted),
    (grafted_argument_boundary_exact D T g o fitted) in parts.
Qed.
