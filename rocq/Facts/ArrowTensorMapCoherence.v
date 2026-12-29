(* Pasting and coherence for a map with a nullary arrow in one slot. *)
From Stdlib Require Import Lia.
From CaTTExp.Kernel Require Import Coherence.
From CaTTExp.Facts Require Import ArrowTensorMapShape ArrowTensorMapCells NullaryWhiskCoherence Substitution.
Import ListNotations.

Lemma arrow_map_sources_range o l r i :
  In i (arrow_map_sources o l r) -> o < i < o + S (S (l+r)).
Proof.
  rewrite arrow_map_sources_seq. intros inside. apply in_rev, in_seq in inside. lia.
Qed.

Lemma arrow_map_external_range o l r i :
  In i (arrow_map_external o l r) ->
  o < i < o + S (S (l+r)) /\ i <> arrow_map_slot o r.
Proof.
  unfold arrow_map_external, arrow_map_left, arrow_map_right, arrow_map_slot.
  rewrite in_app_iff. intros [inside|inside]; apply in_rev, in_seq in inside; lia.
Qed.

Local Lemma shift_seq k o n : map (Nat.add k) (seq o n) = seq (k + o) n.
Proof.
  revert o. induction n as [|n IH]; intro o; [reflexivity|].
  cbn [seq map]. rewrite IH. now rewrite Nat.add_succ_r.
Qed.

Lemma arrow_map_base_weaken k o l r :
  wk_ty k (arrow_map_base o l r) = arrow_map_base (k+o) l r.
Proof.
  unfold arrow_map_base. rewrite !arrow_map_sources_seq.
  change (maps (map (wk k) (map var (rev (seq (S o) (l + S r))))) (var (k+o)) =
    maps (map var (rev (seq (S (k+o)) (l+S r)))) (var (k+o))).
  rewrite map_map, <- (map_map (Nat.add k) var), map_rev, shift_seq.
  now rewrite Nat.add_succ_r.
Qed.

Lemma arrow_map_nullary_weaken k o r :
  wk_ty k (arrow_map_nullary o r) = arrow_map_nullary (k+o) r.
Proof.
  unfold arrow_map_nullary, arrow_map_slot, wk_ty. cbn [ren_ty tr_ty tr_tm].
  now rewrite Nat.add_succ_r, Nat.add_assoc.
Qed.

Local Lemma arrow_planar_edges D roots :
  (forall i, In i roots -> D i = star) ->
  Forall (planar D) (map Edge roots).
Proof.
  intro objects. apply Forall_map, Forall_forall.
  intros x included. apply planar_edge, objects, included.
Qed.

Local Lemma arrow_tree_edge_vars roots : flat_map tree_vars (map Edge roots) = roots.
Proof. induction roots; cbn [flat_map map tree_vars app]; now try rewrite IHroots. Qed.

Local Lemma arrow_globe_pasting D o k l r P :
  D (S o) = star -> D (arrow_map_slot (S o) r) = star ->
  (forall i, In i (arrow_map_external (S o) l r) -> D i = star) ->
  D k = arrow_map_base (S o) l r ->
  Permutation (k :: globe_vars P) (seq 0 (S o)) ->
  globular D 0 (arrow_map_nullary (S o) r) P ->
  pasting D (seq 0 (S o + S (S (l+r)))).
Proof.
  intros output slot others outer names inner.
  set (L := arrow_map_left (S o) l r).
  set (R := arrow_map_right (S o) r).
  set (X := arrow_map_slot (S o) r).
  set (V := Vertex P 0 X []).
  set (roots := map Edge L ++ V :: map Edge R).
  exists (Vertex (Glob k []) 0 (S o) roots). split.
  - apply planar_vertex; [exact output|lia| |].
    + assert (word : map (fun T => var (root T)) roots = map var (arrow_map_sources (S o) l r)).
      { unfold roots, arrow_map_sources. fold X L R. rewrite !map_app. cbn [map root V].
        now rewrite !map_map. }
      rewrite word. apply pss; [exact outer|constructor].
    + unfold roots. apply Forall_app. split.
      * apply arrow_planar_edges. intros i included. apply others, in_or_app. now left.
      * constructor.
        -- apply planar_vertex; [exact slot|lia|exact inner|constructor].
        -- apply arrow_planar_edges. intros i included. apply others, in_or_app. now right.
  - cbn [tree_vars globe_vars app]. unfold roots.
    rewrite flat_map_app, !arrow_tree_edge_vars. cbn [flat_map V tree_vars app].
    rewrite app_nil_r, arrow_tree_edge_vars.
    change (Permutation (S o :: k :: L ++ X :: globe_vars P ++ R)
      (seq 0 (S o + S (S (l+r))))).
    replace (L ++ X :: globe_vars P ++ R) with ((L ++ [X]) ++ globe_vars P ++ R)
      by now rewrite <- app_assoc.
    eapply Permutation_trans.
    { apply perm_skip, perm_skip, Permutation_app_swap_app. }
    replace ((L ++ [X]) ++ R) with (arrow_map_sources (S o) l r)
      by (unfold arrow_map_sources; fold L R X; now rewrite <- app_assoc).
    change (Permutation ([S o] ++ (k :: globe_vars P) ++ arrow_map_sources (S o) l r)
      (seq 0 (S o + S (S (l+r))))).
    eapply Permutation_trans; [apply Permutation_app_swap_app|].
    rewrite seq_app. apply Permutation_app; [exact names|].
    rewrite arrow_map_sources_seq.
    replace (S (S (l+r))) with (S (l + S r)) by lia.
    cbn [seq]. apply perm_skip, Permutation_sym, Permutation_rev.
Qed.

Local Definition arrow_frame_state (C : list ty) := State var (seq 0 (length C)).
Local Lemma arrow_frame_now C i : now C (arrow_frame_state C) i = tyat C i.
Proof. unfold now. apply sub_ty_identity. intro j. reflexivity. Qed.

Local Lemma arrow_end_look l r :
  let D := tyat (arrow_map_end_ctx l r) in
  D 0 = arrow_map_base 2 l r /\ D 1 = arrow_map_nullary 2 r /\
  (forall i, 2 <= i -> D i = star).
Proof.
  cbn zeta. split; [exact (arrow_map_base_weaken 1 1 l r)|].
  split; [exact (arrow_map_nullary_weaken 2 0 r)|].
  intros [|[|i]] bound; try lia.
  unfold tyat. change (match nth_error (arrow_map_object_ctx l r) i with
    | Some A => wk_ty (S (S (S i))) A | None => star end = star).
  destruct (Nat.lt_ge_cases i (S (S (l+r)))).
  - unfold arrow_map_object_ctx. now rewrite nth_error_repeat.
  - assert (outside : nth_error (arrow_map_object_ctx l r) i = None).
    { apply nth_error_None. unfold arrow_map_object_ctx. rewrite repeat_length. lia. }
    now rewrite outside.
Qed.

Local Lemma arrow_tensor_look l r :
  let D := tyat (arrow_map_tensor_ctx l r) in
  D 3 = arrow_map_base 4 l r /\
  D 0 = cell To 0 (arrow_map_nullary 4 r) (var 2) (var 1) /\
  D 1 = arrow_map_nullary 4 r /\ D 2 = arrow_map_nullary 4 r /\
  (forall i, 4 <= i -> D i = star).
Proof.
  cbn zeta. split; [exact (arrow_map_base_weaken 4 0 l r)|].
  split.
  { change (cell To 0 (wk_ty 1 (arrow_map_nullary 3 r)) (var 2) (var 1) = cell To 0 (arrow_map_nullary 4 r) (var 2) (var 1)).
    now rewrite arrow_map_nullary_weaken. }
  split; [exact (arrow_map_nullary_weaken 2 2 r)|].
  split; [exact (arrow_map_nullary_weaken 3 1 r)|].
  intros [|[|[|[|i]]]] bound; try lia.
  unfold tyat. change (match nth_error (arrow_map_object_ctx l r) i with
    | Some A => wk_ty (S (S (S (S (S i))))) A | None => star end = star).
  destruct (Nat.lt_ge_cases i (S (S (l+r)))).
  - unfold arrow_map_object_ctx. now rewrite nth_error_repeat.
  - assert (outside : nth_error (arrow_map_object_ctx l r) i = None).
    { apply nth_error_None. unfold arrow_map_object_ctx. rewrite repeat_length. lia. }
    now rewrite outside.
Qed.


Local Lemma arrow_end_length l r : length (arrow_map_end_ctx l r) = 2 + S (S (l+r)).
Proof. unfold arrow_map_end_ctx, arrow_map_object_ctx. cbn [length]. now rewrite repeat_length. Qed.

Local Lemma arrow_tensor_length l r : length (arrow_map_tensor_ctx l r) = 4 + S (S (l+r)).
Proof. unfold arrow_map_tensor_ctx, arrow_map_object_ctx. cbn [length]. now rewrite repeat_length. Qed.

Local Lemma arrow_end_semantics l r :
  let C := arrow_map_end_ctx l r in
  let st := arrow_frame_state C in
  let D := now C st in
  let node := nullary_whisk_generator 1 (arrow_map_left 2 l r) (arrow_map_right 2 r) 0 in
  ct C st /\ the_cell D (rest st) (arrow_map_result 2 l r) [node].
Proof.
  cbn zeta. set (C := arrow_map_end_ctx l r). set (st := arrow_frame_state C).
  set (D := now C st). set (L := arrow_map_left 2 l r). set (R := arrow_map_right 2 r).
  set (X := arrow_map_slot 2 r).
  destruct (arrow_end_look l r) as (outer & plug & objs). fold C in outer, plug, objs.
  assert (D_outer : D 0 = arrow_map_base 2 l r) by (unfold D, st; now rewrite arrow_frame_now).
  assert (D_plug : D 1 = arrow_map_nullary 2 r) by (unfold D, st; now rewrite arrow_frame_now).
  assert (D_objs : forall i, 2 <= i -> D i = star)
    by (intros i bound; unfold D, st; rewrite arrow_frame_now; exact (objs i bound)).
  assert (incl_objects : forall i, In i (L ++ R) -> 2 < i < 2 + S (S (l+r)) /\ i <> X).
  { exact (arrow_map_external_range 2 l r). }
  assert (included : forall i, i < 2 + S (S (l+r)) -> In i (rest st)).
  { intros i bound. unfold st, arrow_frame_state. cbn [rest]. unfold C. rewrite arrow_end_length.
    apply in_seq. lia. }
  split.
  - split.
    + split; [constructor|].
      intros [|[|i]] _. fold D.
      all: try rewrite D_outer; try rewrite D_plug; try (rewrite D_objs by lia); exact (fun f => f).
    + unfold st, arrow_frame_state. cbn [rest]. unfold C. rewrite arrow_end_length.
      apply (arrow_globe_pasting D 1 0 l r (Glob 1 [])); try assumption.
      * apply D_objs. lia.
      * apply D_objs. unfold arrow_map_slot. lia.
      * intros i inside. apply D_objs. apply incl_objects in inside. lia.
      * apply Permutation_refl.
      * apply pss; [exact D_plug|constructor].
  - apply Coherence.one_map. eapply (nullary_whisk_exactly_one_map D (rest st) 1 X 2 L R).
    + lia.
    + unfold X, arrow_map_slot. lia.
    + intro inside. apply incl_objects in inside. tauto.
    + intro inside. apply incl_objects in inside. lia.
    + intros [|i] less; try lia. now rewrite D_outer.
    + exact D_plug.
    + intros i bound. apply D_objs. lia.
    + apply included. lia.
    + apply included. lia.
    + apply included. unfold X, arrow_map_slot. lia.
    + apply included. lia.
    + apply Forall_forall. intros i inside. apply incl_objects in inside. split; [apply included|apply D_objs]; lia.
    + rewrite D_outer. exact I.
    + now rewrite D_outer.
    + intros c bound _. lia.
Qed.

Local Lemma arrow_tensor_pasting l r :
  ct (arrow_map_tensor_ctx l r) (arrow_frame_state (arrow_map_tensor_ctx l r)).
Proof.
  set (C := arrow_map_tensor_ctx l r). set (st := arrow_frame_state C).
  set (D := now C st).
  destruct (arrow_tensor_look l r) as (outer & arrow & finish & start & objs).
  fold C in outer, arrow, finish, start, objs.
  assert (D_outer : D 3 = arrow_map_base 4 l r) by (unfold D, st; now rewrite arrow_frame_now).
  assert (D_arrow : D 0 = cell To 0 (arrow_map_nullary 4 r) (var 2) (var 1))
    by (unfold D, st; now rewrite arrow_frame_now).
  assert (D_finish : D 1 = arrow_map_nullary 4 r) by (unfold D, st; now rewrite arrow_frame_now).
  assert (D_start : D 2 = arrow_map_nullary 4 r) by (unfold D, st; now rewrite arrow_frame_now).
  assert (D_objs : forall i, 4 <= i -> D i = star)
    by (intros i bound; unfold D, st; rewrite arrow_frame_now; exact (objs i bound)).
  split.
  - split; [constructor|].
    intros [|[|[|[|i]]]] _. fold D.
    all: try rewrite D_outer; try rewrite D_arrow; try rewrite D_finish; try rewrite D_start;
      try (rewrite D_objs by lia); exact (fun f => f).
  - unfold st, arrow_frame_state. cbn [rest]. unfold C. rewrite arrow_tensor_length.
    apply (arrow_globe_pasting D 3 3 l r (Glob 2 [(Glob 0 [], 1)])); try assumption.
    + apply D_objs. lia.
    + apply D_objs. unfold arrow_map_slot. lia.
    + intros i inside. apply arrow_map_external_range in inside. apply D_objs. lia.
    + change (Permutation [3;2;0;1] [0;1;2;3]).
      apply NoDup_Permutation; [repeat constructor; cbn [In]; intuition congruence|
        repeat constructor; cbn [In]; intuition congruence|cbn [In]; tauto].
    + apply pss; [exact D_start|]. apply ps_cons.
      * apply pss; [exact D_arrow|constructor].
      * exact D_finish.
      * constructor.
Qed.

Local Lemma arrow_map_left_shift k o l r :
  map (Nat.add k) (arrow_map_left o l r) = arrow_map_left (k+o) l r.
Proof.
  unfold arrow_map_left. rewrite map_rev, shift_seq.
  now rewrite !Nat.add_succ_r, Nat.add_assoc.
Qed.

Local Lemma arrow_map_right_shift k o r :
  map (Nat.add k) (arrow_map_right o r) = arrow_map_right (k+o) r.
Proof. unfold arrow_map_right. now rewrite map_rev, shift_seq, Nat.add_succ_r. Qed.

Local Lemma arrow_map_external_typed D len o l r :
  (forall i, o <= i -> D i = star) ->
  len = o + S (S (l+r)) ->
  Forall (fun i => In i (seq 0 len) /\ D i = star) (arrow_map_external o l r).
Proof.
  intros objects ->. apply Forall_forall. intros i inside.
  apply arrow_map_external_range in inside as [bound _]. split.
  - apply in_seq. lia.
  - apply objects. lia.
Qed.

Local Lemma arrow_generic_endpoint_value l r p :
  p = 1 \/ p = 2 ->
  let C := arrow_map_tensor_ctx l r in
  let st := arrow_frame_state C in
  let D := now C st in
  value_of D (rest st) (arrow_map_generic_endpoint l r p)
    [nullary_whisk_generator p (arrow_map_left 4 l r) (arrow_map_right 4 r) 3].
Proof.
  intros endpoint. cbn zeta.
  set (C := arrow_map_tensor_ctx l r). set (st := arrow_frame_state C).
  set (D := now C st). set (ns := rest st).
  set (L := arrow_map_left 4 l r). set (R := arrow_map_right 4 r).
  set (X := arrow_map_slot 4 r). set (F := arrow_map_sources 4 l r).
  destruct (arrow_tensor_look l r) as (outer & _ & finish & start & objs).
  fold C in outer, finish, start, objs.
  assert (D_outer : D 3 = arrow_map_base 4 l r) by (unfold D, st; now rewrite arrow_frame_now).
  assert (D_plug : D p = arrow_map_nullary 4 r).
  { destruct endpoint as [->| ->]; unfold D, st; now rewrite arrow_frame_now. }
  assert (D_objs : forall i, 4 <= i -> D i = star)
    by (intros i bound; unfold D, st; rewrite arrow_frame_now; exact (objs i bound)).
  assert (incl : forall i, i < 4 + S (S (l+r)) -> In i ns).
  { unfold ns, st, arrow_frame_state. cbn [rest]. unfold C. rewrite arrow_tensor_length.
    intros i bound. apply in_seq. lia. }
  set (rho := fun i => match i with 0 => 3 | 1 => p | _ => 2+i end).
  set (v := fun i => match i with 0 => [GN 3 (map GE F)] | 1 => [GN p []] | _ => [GE (rho i)] end).
  assert (left_shift : map rho (arrow_map_left 2 l r) = L).
  { transitivity (map (Nat.add 2) (arrow_map_left 2 l r)); [|exact (arrow_map_left_shift 2 2 l r)].
    apply map_ext_in. intros i inside.
    assert (present : In i (arrow_map_external 2 l r)) by (apply in_or_app; now left).
    pose proof (arrow_map_external_range 2 l r i present).
    destruct i as [|[|i]]; try lia; reflexivity. }
  assert (right_shift : map rho (arrow_map_right 2 r) = R).
  { transitivity (map (Nat.add 2) (arrow_map_right 2 r)); [|exact (arrow_map_right_shift 2 2 r)].
    apply map_ext_in. intros i inside.
    assert (present : In i (arrow_map_external 2 l r)) by (apply in_or_app; now right).
    pose proof (arrow_map_external_range 2 l r i present).
    destruct i as [|[|i]]; try lia; reflexivity. }
  assert (source_shift : map rho (arrow_map_sources 2 l r) = F).
  { unfold F, arrow_map_sources. rewrite map_app. cbn [map]. rewrite left_shift, right_shift. reflexivity. }
  set (s := var 3 :: var p :: var 4 :: rev (map var F)).
  assert (s_seq : s = var 3 :: var p :: vs 4 (S (l + S r))).
  { unfold s, F. rewrite arrow_map_sources_seq, map_rev, rev_involutive. reflexivity. }
  assert (values : forall i, In i (rest (arrow_frame_state (arrow_map_end_ctx l r))) ->
    value_of D ns (nth i s (var 0)) (v i)).
  { intros i inside. cbn [arrow_frame_state rest] in inside. rewrite arrow_end_length in inside.
    apply in_seq in inside. rewrite s_seq.
    destruct i as [|[|i]].
    - change (value_of D ns (var 3) [GN 3 (map GE F)]).
      apply value_var with (Y := 4).
      + apply incl. lia.
      + apply Forall_forall. intros x xin. apply arrow_map_sources_range in xin. apply incl. lia.
      + apply incl. lia.
      + now rewrite D_outer.
      + rewrite D_outer. exact I.
    - change (value_of D ns (var p) [GN p (map GE [])]).
      apply value_var with (Y := X).
      + apply incl. destruct endpoint; lia.
      + constructor.
      + apply incl. unfold X, arrow_map_slot. lia.
      + now rewrite D_plug.
      + rewrite D_plug. exact I.
    - change (value_of D ns (nth i (vs 4 (S (l+S r))) (var 0)) [GE (4+i)]).
      unfold vs.
      rewrite (@nth_indep tm _ i (var 0) (var 4)) by (rewrite length_map, length_seq; lia).
      rewrite map_nth, seq_nth by lia. apply value_ob.
      + apply incl. lia.
      + apply D_objs. lia. }
  assert (graft : flat_map (image v)
      [nullary_whisk_generator 1 (arrow_map_left 2 l r) (arrow_map_right 2 r) 0] =
      [nullary_whisk_generator p L R 3]).
  { rewrite <- left_shift, <- right_shift.
    apply (nullary_whisk_value_image v rho 1 (arrow_map_left 2 l r)
      (arrow_map_slot 2 r) (arrow_map_right 2 r) 0).
    - intros i inside. apply (arrow_map_external_range 2 l r) in inside.
      destruct i as [|[|i]]; try lia; reflexivity.
    - reflexivity.
    - change ([GN 3 (map GE F)] = [GN 3 (map GE (map rho (arrow_map_sources 2 l r)))]).
      now rewrite source_shift. }
  rewrite <- graft. unfold arrow_map_generic_endpoint. fold s.
  destruct (arrow_end_semantics l r) as [pasted result].
  eapply value_coh; [exact pasted| |exact values].
  cbn [arrow_frame_state kappa]. rewrite sub_ty_identity by (intro i; reflexivity). exact result.
Qed.

Local Lemma arrow_free_maps roots z : operation_free_ty (maps (map var roots) (var z)).
Proof.
  apply free_maps; [apply Forall_map, Forall_forall; intros; constructor|constructor].
Qed.

Local Lemma arrow_free_stars n : Forall operation_free_ty (repeat star n).
Proof. induction n; [constructor|constructor; [constructor|assumption]]. Qed.

Local Lemma arrow_free_end_ctx l r : Forall operation_free_ty (arrow_map_end_ctx l r).
Proof.
  unfold arrow_map_end_ctx.
  constructor; [apply arrow_free_maps|].
  constructor; [exact (arrow_free_maps [] _)|apply arrow_free_stars].
Qed.

Local Lemma arrow_free_tensor_ctx l r : Forall operation_free_ty (arrow_map_tensor_ctx l r).
Proof.
  unfold arrow_map_tensor_ctx.
  constructor; [apply free_cell; [exact (arrow_free_maps [] _)|constructor|constructor]|].
  constructor; [exact (arrow_free_maps [] _)|].
  constructor; [exact (arrow_free_maps [] _)|].
  constructor; [apply arrow_free_maps|apply arrow_free_stars].
Qed.

Local Lemma arrow_free_endpoint l r p : operation_free (arrow_map_generic_endpoint l r p).
Proof.
  apply free_coh; [apply arrow_free_end_ctx|apply arrow_free_maps|].
  repeat constructor. apply Forall_rev, Forall_map, Forall_forall. intros; constructor.
Qed.

Theorem arrow_map_tensor_coherent l r :
  coherent (arrow_map_tensor_ctx l r) (arrow_map_tensor_type l r).
Proof.
  set (C := arrow_map_tensor_ctx l r). set (T := arrow_map_tensor_type l r).
  set (st := arrow_frame_state C). set (D := now C st). set (ns := rest st).
  split; [discriminate|]. split.
  - apply arrow_free_tensor_ctx.
  - split.
    + unfold T, arrow_map_tensor_type. constructor;
        [apply arrow_free_maps|apply arrow_free_endpoint|apply arrow_free_endpoint].
    + exists st. split; [apply arrow_tensor_pasting|].
      unfold SC, T, st. cbn [arrow_frame_state kappa].
      rewrite sub_ty_identity by (intro i; reflexivity).
      set (L := arrow_map_left 4 l r). set (R := arrow_map_right 4 r).
      set (X := arrow_map_slot 4 r).
      destruct (arrow_tensor_look l r) as (outer & arrow & finish & start & objs).
      fold C in outer, arrow, finish, start, objs.
      assert (D_outer : D 3 = arrow_map_base 4 l r) by (unfold D, st; now rewrite arrow_frame_now).
      assert (D_arrow : D 0 = cell To 0 (arrow_map_nullary 4 r) (var 2) (var 1))
        by (unfold D, st; now rewrite arrow_frame_now).
      assert (D_finish : D 1 = arrow_map_nullary 4 r) by (unfold D, st; now rewrite arrow_frame_now).
      assert (D_start : D 2 = arrow_map_nullary 4 r) by (unfold D, st; now rewrite arrow_frame_now).
      assert (D_objs : forall i, 4 <= i -> D i = star)
        by (intros i bound; unfold D, st; rewrite arrow_frame_now; exact (objs i bound)).
      assert (inside : forall i, i < 4 + S (S (l+r)) -> In i ns).
      { unfold ns, st, arrow_frame_state. cbn [rest]. unfold C. rewrite arrow_tensor_length.
        intros i bound. apply in_seq. lia. }
      unfold arrow_map_tensor_type, arrow_map_result, arrow_map_external. fold L R.
      exists [nullary_whisk_generator 0 L R 3].
      eapply Coherence.one_cell with (Xs := L ++ R) (Z := 4).
      * reflexivity.
      * exact (arrow_generic_endpoint_value l r 2 (or_intror eq_refl)).
      * exact (arrow_generic_endpoint_value l r 1 (or_introl eq_refl)).
      * change (S (levels (maps (map var (L ++ R)) (var 4)))) with 1.
        replace l with (length L) at 1 by (unfold L, arrow_map_left; now rewrite length_rev, length_seq).
        apply (arrow_slot_exactly_one D ns X 4 L R); try assumption.
        -- apply (arrow_map_external_typed D _ 4 l r D_objs). unfold ns, st, C. apply arrow_tensor_length.
        -- unfold X, arrow_map_slot. lia.
        -- split; intro occur; apply (arrow_map_external_range 4 l r) in occur; fold X in occur; lia.
        -- apply inside. lia.
        -- apply inside. lia.
        -- apply inside. unfold X, arrow_map_slot. lia.
        -- apply inside. lia.
Qed.

Lemma arrow_map_end_coherent l r :
  coherent (arrow_map_end_ctx l r) (arrow_map_result 2 l r).
Proof.
  split; [discriminate|]. split.
  - apply arrow_free_end_ctx.
  - split.
    + apply arrow_free_maps.
    + exists (arrow_frame_state (arrow_map_end_ctx l r)).
      destruct (arrow_end_semantics l r) as [pasted result]. split; [exact pasted|].
      cbn [arrow_frame_state kappa]. rewrite sub_ty_identity by (intro i; reflexivity).
      eexists. exact result.
Qed.
