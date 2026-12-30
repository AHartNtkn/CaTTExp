(* Grafting and gap placement on forests, and boundary signs at a selected leaf. *)
From Stdlib Require Import Lists.List Bool.Bool Lia.
From CaTTExp.Kernel Require Import Coherence.
From CaTTExp.Facts Require Import BoundaryFaces BoundarySlots CoherenceDomain.
Import ListNotations.

Inductive leaf_context : Type :=
| leaf_here : leaf_context
| leaf_under : nat -> list gcell -> leaf_context -> list gcell -> leaf_context.

Fixpoint fill_leaf (context : leaf_context) (G : gcell) : gcell :=
  match context with
  | leaf_here => G
  | leaf_under c pre hole post => GN c (pre ++ fill_leaf hole G :: post)
  end.

Definition child_prefix_degree D c pre :=
  sum (degree D) pre +
  (if length pre <? gap_of (view (D c)) then 0 else levels (D c)).

Fixpoint leaf_prefix_degree D (context : leaf_context) : nat :=
  match context with
  | leaf_here => 0
  | leaf_under c pre hole _ =>
    child_prefix_degree D c pre + leaf_prefix_degree D hole
  end.

Definition shift_faces (negative : bool) (build : gcell -> gcell)
    (p : list (bool * gcell)) : list (bool * gcell) :=
  map (fun '(s, G) => (xorb s negative, build G)) p.

Lemma child_faces_shift D c pre G post :
  embedded_boundary D c (pre,G,post) =
    shift_faces (Nat.odd (child_prefix_degree D c pre))
      (fun H => GN c (pre ++ H :: post)) (boundary D G).
Proof.
  unfold embedded_boundary, child_prefix_degree, shift_faces.
  rewrite view_dimension. destruct (length pre <? gap_of (view (D c)));
    now rewrite ?Nat.add_0_r.
Qed.

Lemma shift_faces_compose a b f g p :
  shift_faces a f (shift_faces b g p) =
  shift_faces (xorb b a) (fun G => f (g G)) p.
Proof.
  unfold shift_faces. rewrite map_map. apply map_ext.
  intros [s G]. replace (xorb (xorb s b) a) with (xorb s (xorb b a))
    by (destruct s, a, b; reflexivity).
  reflexivity.
Qed.

Fixpoint graft_forest (Gs args : list gcell) : list gcell * list gcell :=
  match Gs with
  | [] => ([], args)
  | G :: tail =>
    let '(H, next) := graft G args in
    let '(Hs, rest) := graft_forest tail next in
    (H :: Hs, rest)
  end.

Lemma graft_forest_app pre post args :
  graft_forest (pre ++ post) args =
    let '(Gs, next) := graft_forest pre args in
    let '(Hs, rest) := graft_forest post next in
    (Gs ++ Hs, rest).
Proof.
  revert args. induction pre as [|G pre IH]; intros args; cbn [app graft_forest].
  - now destruct (graft_forest post args).
  - destruct (graft G args) as [H next].
    rewrite IH. destruct (graft_forest pre next) as [Gs middle].
    now destruct (graft_forest post middle).
Qed.

Lemma sum_app f (pre post : list gcell) :
  sum f (pre ++ post) = sum f pre + sum f post.
Proof.
  unfold sum. induction pre as [|G pre IH]; cbn [app fold_right]; lia.
Qed.

Lemma sum_firstn_app f (pre post : list gcell) i :
  sum f (firstn (length pre + i) (pre ++ post)) =
  sum f pre + sum f (firstn i post).
Proof.
  rewrite firstn_app, firstn_all2, sum_app by lia.
  now replace (length pre + i - length pre) with i by lia.
Qed.

Definition filled_graft D G :=
  forall args, length args = leaves G ->
  exists H,
    (forall rest, graft G (args ++ rest) = (H,rest)) /\
    degree D H = degree D G + sum (degree D) args.

Local Lemma filled_graft_forest D Gs :
  Forall (filled_graft D) Gs ->
  forall args, length args = sum leaves Gs ->
  exists Hs,
    (forall rest, graft_forest Gs (args ++ rest) = (Hs,rest)) /\
    sum (degree D) Hs = sum (degree D) Gs + sum (degree D) args.
Proof.
  induction 1 as [|G Gs head tail IH]; intros args arity.
  - destruct args; [|discriminate]. exists []. repeat split.
  - change (length args = leaves G + sum leaves Gs) in arity.
    set (xs := firstn (leaves G) args).
    set (ys := skipn (leaves G) args).
    assert (width_xs : length xs = leaves G).
    { unfold xs. rewrite length_firstn. lia. }
    assert (width_ys : length ys = sum leaves Gs).
    { unfold ys. rewrite length_skipn. lia. }
    destruct (head xs width_xs) as (H & fill_head & degree_head).
    destruct (IH ys width_ys) as (Hs & fill_tail & degree_tail).
    assert (split_args : args = xs ++ ys) by (unfold xs, ys; rewrite firstn_skipn; reflexivity).
    exists (H :: Hs). split.
    + intro rest. rewrite split_args, <- app_assoc. cbn [graft_forest].
      now rewrite fill_head, fill_tail.
    + rewrite split_args, sum_app.
      change (degree D H + sum (degree D) Hs =
        degree D G + sum (degree D) Gs + (sum (degree D) xs + sum (degree D) ys)).
      lia.
Qed.

Lemma filled_graft_all D G : filled_graft D G.
Proof.
  induction G as [X|c Gs IH] using CoherenceDomain.gcell_ind_nested.
  - intros [|K [|K' Ks]] arity; try discriminate.
    exists K. split; [reflexivity|]. cbn [degree sum fold_right]. lia.
  - intros args arity. change (length args = sum leaves Gs) in arity.
    destruct (filled_graft_forest D Gs IH args arity) as (Hs & filled & degree_sum).
    exists (GN c Hs). split.
    + intro rest. cbn [graft]. fold graft_forest. now rewrite filled.
    + change (levels (D c) + sum (degree D) Hs =
        levels (D c) + sum (degree D) Gs + sum (degree D) args).
      lia.
Qed.

Lemma graft_append_rest G args rest :
  length args = leaves G ->
  graft G (args ++ rest) = (fst (graft G args), rest).
Proof.
  intros width.
  destruct (filled_graft_all (fun _ => star) G args width) as (H & filled & _).
  pose proof (filled []) as without_rest.
  rewrite app_nil_r in without_rest.
  now rewrite without_rest, filled.
Qed.

Fixpoint leaves_before (context : leaf_context) : nat :=
  match context with
  | leaf_here => 0
  | leaf_under _ pre hole _ => sum leaves pre + leaves_before hole
  end.

Fixpoint leaves_after (context : leaf_context) : nat :=
  match context with
  | leaf_here => 0
  | leaf_under _ _ hole post => leaves_after hole + sum leaves post
  end.

Lemma leaves_fill_leaf context G :
  leaves (fill_leaf context G) = leaves_before context + leaves G + leaves_after context.
Proof.
  induction context as [|c pre hole IH post]; [cbn; lia|].
  change (sum leaves (pre ++ fill_leaf hole G :: post) =
    (sum leaves pre + leaves_before hole) + leaves G + (leaves_after hole + sum leaves post)).
  rewrite sum_app.
  change (sum leaves pre + (leaves (fill_leaf hole G) + sum leaves post) =
    (sum leaves pre + leaves_before hole) + leaves G + (leaves_after hole + sum leaves post)).
  lia.
Qed.

Lemma every_leaf_context G i :
  i < leaves G ->
  exists X context, G = fill_leaf context (GE X) /\ leaves_before context = i.
Proof.
  revert i. induction G as [X|c Gs IH] using CoherenceDomain.gcell_ind_nested;
    intros i in_bounds.
  - exists X, leaf_here. cbn [fill_leaf leaves_before leaves] in *. split; [reflexivity|lia].
  - change (i < sum leaves Gs) in in_bounds.
    assert (child : forall forest j,
      j < sum leaves forest ->
      exists pre G post k,
        forest = pre ++ G :: post /\ In G forest /\
        j = sum leaves pre + k /\ k < leaves G).
    { induction forest as [|G forest inner]; intros j width.
      - cbn [sum fold_right] in width. lia.
      - change (j < leaves G + sum leaves forest) in width.
        destruct (j <? leaves G) eqn:compare.
        + apply Nat.ltb_lt in compare. exists [], G, forest, j.
          repeat split; [now left|exact compare].
        + apply Nat.ltb_ge in compare. destruct (inner (j - leaves G) ltac:(lia)) as
            (pre & H & post & k & shape & inside & index & bound).
          exists (G :: pre), H, post, k.
          split; [cbn [app]; now rewrite <- shape|].
          split; [now right|]. split; [|exact bound].
          change (j = leaves G + sum leaves pre + k). lia. }
    destruct (child Gs i in_bounds) as (pre & G & post & k & -> & inside & index & bound).
    rewrite Forall_forall in IH.
    destruct (IH G inside k bound) as (X & hole & shape & <-).
    exists X, (leaf_under c pre hole post).
    cbn [fill_leaf leaves_before]. now rewrite <- shape.
Qed.

Fixpoint forest_stands D g o (Gs : list gcell) : Prop :=
  match Gs with
  | [] => True
  | G :: tail => stands D g o G /\ forest_stands D g (o + leaves G) tail
  end.

Lemma node_stands D g o c Gs :
  stands D g o (GN c Gs) <->
  (levels (D c) = 0 \/ o + sum leaves (firstn (gap_of (view (D c))) Gs) = g) /\
  forest_stands D g o Gs.
Proof.
  cbn [stands]. apply and_iff_compat_l.
  revert o. induction Gs as [|G Gs IH]; intro o; [reflexivity|].
  cbn [forest_stands]. now rewrite IH.
Qed.

Lemma forest_stands_app D g o pre post :
  forest_stands D g o (pre ++ post) <->
  forest_stands D g o pre /\ forest_stands D g (o + sum leaves pre) post.
Proof.
  revert o. induction pre as [|G pre IH]; intros o.
  - cbn [forest_stands sum fold_right app]. rewrite Nat.add_0_r. tauto.
  - cbn [forest_stands app]. rewrite IH. unfold sum at 2.
    cbn [fold_right]. fold (sum leaves pre).
    replace (o + leaves G + sum leaves pre) with (o + (leaves G + sum leaves pre)) by lia.
    tauto.
Qed.

Lemma sum_leaves_firstn_le n Gs :
  sum leaves (firstn n Gs) <= sum leaves Gs.
Proof.
  rewrite <- (firstn_skipn n Gs) at 2. rewrite sum_app. lia.
Qed.

Lemma stands_support D G g o :
  stands D g o G -> degree D G = 0 \/ o <= g <= o + leaves G.
Proof.
  revert o. induction G as [X|c Gs IH] using CoherenceDomain.gcell_ind_nested; intros o fits.
  - now left.
  - apply node_stands in fits as [root_fit children_fit].
    assert (child_support : forall o, forest_stands D g o Gs ->
      sum (degree D) Gs = 0 \/ o <= g <= o + sum leaves Gs).
    { clear root_fit children_fit o.
      induction IH as [|G Gs head _ IH]; intros o fits.
      - now left.
      - destruct fits as [fits_head fits_tail].
        specialize (head o fits_head). specialize (IH (o + leaves G) fits_tail).
        change (degree D G + sum (degree D) Gs = 0 \/ o <= g <= o + (leaves G + sum leaves Gs)).
        destruct head, IH; lia. }
    specialize (child_support o children_fit).
    pose proof (sum_leaves_firstn_le (gap_of (view (D c))) Gs).
    change (levels (D c) + sum (degree D) Gs = 0 \/ o <= g <= o + sum leaves Gs).
    destruct root_fit, child_support; lia.
Qed.

Local Lemma forest_stands_outside D g o Gs :
  forest_stands D g o Gs ->
  (g < o \/ o + sum leaves Gs < g) ->
  sum (degree D) Gs = 0.
Proof.
  revert o. induction Gs as [|G Gs IH]; intros o fits outside; [reflexivity|].
  destruct fits as [fits_head fits_tail].
  pose proof (stands_support D G g o fits_head) as grade_head.
  change (o + sum leaves (G :: Gs) < g) with
    (o + (leaves G + sum leaves Gs) < g) in outside.
  change (degree D G + sum (degree D) Gs = 0).
  assert (grade_tail : sum (degree D) Gs = 0) by (apply (IH _ fits_tail); lia).
  lia.
Qed.

Local Lemma node_prefix_left h (pre : list gcell) G post :
  h <= length pre ->
  sum leaves (firstn h (pre ++ G :: post)) <= sum leaves pre.
Proof.
  intro short. rewrite firstn_app.
  replace (h - length pre) with 0 by lia.
  cbn [firstn]. rewrite app_nil_r. apply sum_leaves_firstn_le.
Qed.

Local Lemma node_prefix_right h (pre : list gcell) G post :
  length pre < h ->
  sum leaves pre + leaves G <= sum leaves (firstn h (pre ++ G :: post)).
Proof.
  intro long. rewrite firstn_app, firstn_all2 by lia.
  destruct (h - length pre) as [|k] eqn:over; [lia|].
  cbn [firstn]. rewrite sum_app.
  change (sum leaves pre + leaves G <= sum leaves pre + (leaves G + sum leaves (firstn k post))).
  lia.
Qed.

Theorem leaf_prefix_degree_at_gap D context X g o :
  stands D g o (fill_leaf context (GE X)) ->
  leaf_prefix_degree D context =
    if o + leaves_before context <? g then 0 else degree D (fill_leaf context (GE X)).
Proof.
  revert o. induction context as [|c pre hole IH post]; intros o at_gap.
  - cbn [leaf_prefix_degree leaves_before fill_leaf degree]. now destruct (o + 0 <? g).
  - set (G := fill_leaf hole (GE X)) in *.
    change (stands D g o (GN c (pre ++ G :: post))) in at_gap.
    apply node_stands in at_gap as [label_fit children].
    apply forest_stands_app in children as [pre_fit [hole_fit post_fit]].
    specialize (IH (o + sum leaves pre) hole_fit).
    set (h := gap_of (view (D c))) in *.
    change (child_prefix_degree D c pre + leaf_prefix_degree D hole =
      if o + (sum leaves pre + leaves_before hole) <? g then 0
      else levels (D c) + sum (degree D) (pre ++ G :: post)).
    unfold child_prefix_degree. fold h. rewrite sum_app.
    change (sum (degree D) pre + (if length pre <? h then 0 else levels (D c)) +
      leaf_prefix_degree D hole =
      if o + (sum leaves pre + leaves_before hole) <? g then 0
      else levels (D c) + (sum (degree D) pre + (degree D G + sum (degree D) post))).
    replace (o + (sum leaves pre + leaves_before hole)) with
      (o + sum leaves pre + leaves_before hole) by lia.
    pose proof (leaves_fill_leaf hole (GE X)) as leaf_in_bounds.
    fold G in leaf_in_bounds. cbn [leaves] in leaf_in_bounds.
    destruct (o + sum leaves pre + leaves_before hole <? g) eqn:position.
    + apply Nat.ltb_lt in position.
      assert (pre_zero : sum (degree D) pre = 0) by (apply (forest_stands_outside D g o pre pre_fit); lia).
      destruct (length pre <? h) eqn:before_label; [lia|].
      apply Nat.ltb_ge in before_label.
      pose proof (node_prefix_left h pre G post before_label) as within.
      destruct label_fit; lia.
    + apply Nat.ltb_ge in position.
      assert (post_zero : sum (degree D) post = 0).
      { apply (forest_stands_outside D g (o + sum leaves pre + leaves G) post post_fit). lia. }
      destruct (length pre <? h) eqn:before_label; [|lia].
      apply Nat.ltb_lt in before_label.
      pose proof (node_prefix_right h pre G post before_label) as within.
      destruct label_fit; lia.
Qed.
