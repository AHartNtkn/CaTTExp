From Stdlib Require Import Arith.PeanoNat Lists.List Sorting.Permutation Bool.Bool Lia.
From CaTTExp.Kernel Require Import Coherence.
From CaTTExp.FreeStructure Require Import PlanarPieces SlotGeometry.
Import ListNotations.

Fixpoint total_arity (arities : list nat) :=
  match arities with [] => 0 | a :: rest => a + total_arity rest end.

Lemma total_arity_append left right :
  total_arity (left ++ right) = total_arity left + total_arity right.
Proof. induction left; cbn; lia. Qed.

(* Two contributing children select the same gap in the final word.
   The first contributes at its end and the second at its beginning.
   Every child strictly between them is nullary. *)
Theorem shared_gap_boundary offset left between right lg rg :
  lg <= left -> rg <= right ->
  offset + lg = offset + left + total_arity between + rg ->
  lg = left /\ rg = 0 /\ Forall (fun arity => arity = 0) between.
Proof.
  intros left_bound right_bound same.
  assert (total_arity between = 0) as zero by lia.
  repeat split; try lia.
  clear offset left right lg rg left_bound right_bound same.
  induction between as [|a middle IH]; [constructor|].
  cbn in zero. constructor; [lia|apply IH; lia].
Qed.

(* The cursor is the gap adjacent to the next hole in the sweep.
   For a left sweep the insert uses its final gap. The right sweep uses
   the first gap of the next insert. *)
Inductive sweep_step : bool -> nat -> nat -> nat -> nat -> nat -> Prop :=
| sweep_left h a : sweep_step false h a (S h) a (h + a)
| sweep_right h a : sweep_step true h a h 0 h.

Lemma sweep_step_preserves_neighbour side h a old_gap child_gap result :
  sweep_step side h a old_gap child_gap result ->
  (side = false /\ old_gap = S h /\ child_gap = a /\ result = h + a) \/
  (side = true /\ old_gap = h /\ child_gap = 0 /\ result = h).
Proof. destruct 1; auto. Qed.

(* A nullary interior graft leaves the cursor at the hole. This allows
   another neighbouring graft without moving any already selected shape. *)
Lemma interior_sweep_cursor side h old_gap child_gap result :
  sweep_step side h 0 old_gap child_gap result ->
  child_gap = 0 /\ result = h.
Proof. intro step. apply sweep_step_preserves_neighbour in step. lia. Qed.

Theorem slot_plug_child P g Y prefix child suffix :
  g <= length (prefix ++ child :: suffix) ->
  slot_plug child
    (Vertex P g Y (prefix ++ Edge (root child) :: suffix))
    (Vertex P g Y (prefix ++ child :: suffix)).
Proof.
  intro bounds. rewrite length_app in bounds. cbn [length] in bounds.
  destruct (Nat.le_gt_cases g (length prefix)) as [after|before].
  - remember (firstn g prefix) as pre eqn:pre_eq.
    remember (skipn g prefix) as mid eqn:mid_eq.
    assert (split : prefix = pre ++ mid) by (subst pre mid; symmetry; apply firstn_skipn).
    assert (length pre = g) by (rewrite pre_eq, length_firstn, Nat.min_l; lia).
    rewrite split, <- !app_assoc, <- H.
    apply plug_after. apply plug_edge.
  - set (take := g - S (length prefix)).
    remember (firstn take suffix) as mid eqn:mid_eq.
    remember (skipn take suffix) as post eqn:post_eq.
    assert (split : suffix = mid ++ post) by (subst mid post; symmetry; apply firstn_skipn).
    assert (length mid = take) by (rewrite mid_eq, length_firstn, Nat.min_l; unfold take; lia).
    assert (g = length prefix + S (length mid)) by (unfold take in *; lia).
    rewrite split, H0. apply plug_before. apply plug_edge.
Qed.

Lemma rooted_cut_reflexive T : rooted_cut T T.
Proof.
  induction T as [X|P g Y Ts children] using nested_tree_ind.
  - exact (cut_edge (Edge X)).
  - apply cut_vertex. induction children; constructor; assumption.
Qed.

Definition child_installed (partial complete : tree) :=
  partial = Edge (root complete) \/ partial = complete.

Lemma pending_children_are_cuts partial complete :
  Forall2 child_installed partial complete -> rooted_cuts partial complete.
Proof.
  induction 1 as [|x y xs ys choice choices rest]; [constructor|].
  apply cut_cons; [|exact rest].
  destruct choice as [edge | same]; subst x; [apply cut_edge|apply rooted_cut_reflexive].
Qed.

Theorem child_installation_preserves_planar D P g Y prefix old child suffix rest :
  planar D (Vertex P g Y (old ++ child :: rest)) ->
  NoDup (tree_vars (Vertex P g Y (old ++ child :: rest))) ->
  Forall2 child_installed prefix old -> Forall2 child_installed suffix rest ->
  let before := Vertex P g Y (prefix ++ Edge (root child) :: suffix) in
  let after := Vertex P g Y (prefix ++ child :: suffix) in
  slot_plug child before after /\ planar D before /\ planar D after /\
  NoDup (tree_vars before) /\ NoDup (tree_vars after).
Proof.
  intros typed distinct left right before after.
  pose proof (pending_children_are_cuts _ _ left) as left_cut.
  pose proof (pending_children_are_cuts _ _ right) as right_cut.
  assert (append_cuts : forall a b, rooted_cuts a b -> forall c d, rooted_cuts c d ->
    rooted_cuts (a ++ c) (b ++ d)).
  { intros a b cut. induction cut; intros c d other; cbn; [exact other|].
    constructor; auto. }
  assert (before_cut : rooted_cut before (Vertex P g Y (old ++ child :: rest))).
  { apply cut_vertex. apply append_cuts; [exact left_cut|].
    constructor; [apply cut_edge|exact right_cut]. }
  assert (after_cut : rooted_cut after (Vertex P g Y (old ++ child :: rest))).
  { apply cut_vertex. apply append_cuts; [exact left_cut|].
    constructor; [apply rooted_cut_reflexive|exact right_cut]. }
  pose proof (proj1 (proj2 (proj1 (rooted_cut_properties D) _ _ before_cut)) typed) as before_typed.
  pose proof (proj1 (proj2 (proj1 (rooted_cut_properties D) _ _ after_cut)) typed) as after_typed.
  repeat split; try assumption; try (eapply rooted_cut_nodup; eassumption).
  apply slot_plug_child. unfold after in after_typed. inversion after_typed. assumption.
Qed.

(* Install point children first. Visit positive children to the left of
   the corolla shape from right to left, then the remainder left to right. *)
Definition child_installation_order (positive : nat -> bool) pivot arity :=
  let positions := seq 0 arity in
  filter (fun i => negb (positive i)) positions ++
  rev (filter (fun i => positive i && (i <? pivot)) positions) ++
  filter (fun i => positive i && (pivot <=? i)) positions.

Local Lemma filter_split_on {X : Type} (choose : X -> bool) xs :
  Permutation xs (filter choose xs ++ filter (fun x => negb (choose x)) xs).
Proof.
  induction xs as [|x xs IH]; [reflexivity|].
  cbn [filter]. destruct (choose x); cbn [negb].
  - now apply perm_skip.
  - eapply Permutation_trans; [apply perm_skip; exact IH|].
    apply Permutation_middle.
Qed.

Local Lemma filter_filter {X} (p q : X -> bool) xs :
  filter p (filter q xs) = filter (fun x => p x && q x) xs.
Proof. induction xs as [|x xs IH]; [reflexivity|]. cbn [filter]. destruct (p x) eqn:px, (q x); cbn [andb filter]; rewrite ?IH, ?px; reflexivity. Qed.

Theorem child_installation_order_complete positive pivot arity :
  Permutation (seq 0 arity) (child_installation_order positive pivot arity).
Proof.
  unfold child_installation_order.
  eapply Permutation_trans.
  - apply (filter_split_on (fun i => negb (positive i))).
  - apply Permutation_app_head.
    assert (coalesced : forall xs,
      filter (fun i => negb (negb (positive i))) xs = filter positive xs).
    { induction xs as [|x xs IH]; [reflexivity|].
      cbn [filter]. destruct (positive x); cbn; now rewrite IH. }
    rewrite coalesced.
    eapply Permutation_trans.
    + apply (filter_split_on (fun i => i <? pivot)).
    + rewrite !filter_filter.
      apply Permutation_app.
      * replace (filter (fun x => (x <? pivot) && positive x) (seq 0 arity))
          with (filter (fun x => positive x && (x <? pivot)) (seq 0 arity)).
        -- apply Permutation_rev.
        -- apply filter_ext. intro x. now rewrite Bool.andb_comm.
      * replace (filter (fun x => negb (x <? pivot) && positive x) (seq 0 arity))
          with (filter (fun x => positive x && (pivot <=? x)) (seq 0 arity)); [reflexivity|].
        symmetry.
        apply filter_ext. intro x. rewrite Bool.andb_comm.
        destruct (x <? pivot) eqn:compare.
        -- apply Nat.ltb_lt in compare. assert ((pivot <=? x) = false) by (apply Nat.leb_gt; lia).
           now rewrite H.
        -- apply Nat.ltb_ge in compare. assert ((pivot <=? x) = true) by (apply Nat.leb_le; lia).
           now rewrite H.
Qed.

Fixpoint installed_children (already : list nat) (offset : nat) (children : list tree) :=
  match children with
  | [] => []
  | child :: rest =>
    (if in_dec Nat.eq_dec offset already then child else Edge (root child)) ::
    installed_children already (S offset) rest
  end.

Lemma installed_children_pending already offset children :
  Forall2 child_installed (installed_children already offset children) children.
Proof.
  revert offset. induction children as [|child rest IH]; intro offset; [constructor|].
  cbn [installed_children]. constructor; [|apply IH].
  unfold child_installed. destruct (in_dec Nat.eq_dec offset already); auto.
Qed.

Lemma installed_children_append already offset prefix suffix :
  installed_children already offset (prefix ++ suffix) =
    installed_children already offset prefix ++
    installed_children already (offset + length prefix) suffix.
Proof.
  revert offset. induction prefix as [|child rest IH]; intro offset.
  - cbn. now rewrite Nat.add_0_r.
  - cbn [app installed_children length]. rewrite IH.
    replace (S offset + length rest) with (offset + S (length rest)) by lia. reflexivity.
Qed.

Lemma installed_children_irrelevant already offset children i :
  i < offset \/ offset + length children <= i ->
  installed_children (i :: already) offset children =
  installed_children already offset children.
Proof.
  revert offset. induction children as [|child rest IH]; intros offset outside; [reflexivity|].
  cbn [installed_children]. rewrite IH by (cbn [length] in outside; lia).
  destruct (in_dec Nat.eq_dec offset already) as [yes|no],
    (in_dec Nat.eq_dec offset (i::already)) as [yes'|no']; try reflexivity.
  - exfalso. apply no'. now right.
  - destruct yes' as [same|inside]; [cbn [length] in outside; lia|contradiction].
Qed.

Theorem installed_children_next D P g Y children already i child :
  planar D (Vertex P g Y children) -> NoDup (tree_vars (Vertex P g Y children)) ->
  ~ In i already -> nth_error children i = Some child ->
  let before := Vertex P g Y (installed_children already 0 children) in
  let after := Vertex P g Y (installed_children (i :: already) 0 children) in
  slot_plug child before after /\ planar D before /\ planar D after /\
  NoDup (tree_vars before) /\ NoDup (tree_vars after).
Proof.
  intros typed distinct fresh position.
  apply nth_error_split in position as (prefix & suffix & -> & length_prefix).
  rewrite !installed_children_append, length_prefix. cbn [Nat.add installed_children].
  rewrite !installed_children_irrelevant by (rewrite ?length_prefix; lia).
  destruct (in_dec Nat.eq_dec i already) as [present|absent]; [contradiction|].
  destruct (in_dec Nat.eq_dec i (i :: already)) as [installed|missing]; [|exfalso; apply missing; now left].
  eapply child_installation_preserves_planar with (old := prefix) (rest := suffix); auto using installed_children_pending.
Qed.

Lemma installed_children_all already offset children :
  (forall i, offset <= i < offset + length children -> In i already) ->
  installed_children already offset children = children.
Proof.
  revert offset. induction children as [|child rest IH]; intros offset all; [reflexivity|].
  cbn [installed_children].
  destruct (in_dec Nat.eq_dec offset already) as [yes|no].
  - rewrite IH; [reflexivity|]. intros i bounds. apply all. cbn [length]. lia.
  - exfalso. apply no, all. cbn [length]. lia.
Qed.

Lemma scheduled_children_all positive pivot children :
  installed_children (child_installation_order positive pivot (length children)) 0 children = children.
Proof.
  apply installed_children_all. intros i range.
  eapply Permutation_in; [apply child_installation_order_complete|].
  apply in_seq. exact range.
Qed.

Inductive child_installation_trace D P g Y children :
    list nat -> list nat -> Prop :=
| installation_done already :
    child_installation_trace D P g Y children already []
| installation_step already i pending child :
    nth_error children i = Some child ->
    slot_plug child
      (Vertex P g Y (installed_children already 0 children))
      (Vertex P g Y (installed_children (i :: already) 0 children)) ->
    planar D child ->
    NoDup (tree_vars child) ->
    child_installation_trace D P g Y children (i :: already) pending ->
    child_installation_trace D P g Y children already (i :: pending).

Theorem child_installation_trace_exists D P g Y children positive :
  planar D (Vertex P g Y children) -> NoDup (tree_vars (Vertex P g Y children)) ->
  child_installation_trace D P g Y children [] (child_installation_order positive g (length children)).
Proof.
  intros typed distinct.
  assert (install : forall pending already, NoDup (pending ++ already) ->
    (forall i, In i pending -> i < length children) ->
    child_installation_trace D P g Y children already pending).
  { induction pending as [|i pending IH]; intros already unique bounded; [constructor|].
    change (NoDup (i :: pending ++ already)) in unique.
    inversion unique as [|? ? fresh tail]; subst.
    assert (i < length children) by (apply bounded; now left).
    destruct (nth_error children i) as [child|] eqn:position.
    2: apply nth_error_None in position; lia.
    assert (~ In i already) as unseen by (intro occurs; apply fresh; apply in_or_app; now right).
    destruct (installed_children_next D P g Y children already i child typed distinct unseen position)
      as [plug _].
    eapply installation_step; [exact position|exact plug| | |].
    - inversion typed as [|? ? ? ? _ _ _ children_typed]; subst.
      apply (proj1 (Forall_forall _ _)) with (x := child) in children_typed.
      + exact children_typed.
      + now apply nth_error_In in position.
    - apply (connected_subtree_nodup child (Vertex P g Y children)); [|exact distinct].
      apply connected_in_branch with (T := child); [now apply nth_error_In in position|].
      apply connected_at_root, rooted_cut_reflexive.
    - apply IH.
      + eapply Permutation_NoDup; [apply Permutation_middle|exact unique].
      + intros j occurs. apply bounded. now right. }
  apply install.
  - rewrite app_nil_r. eapply Permutation_NoDup; [apply child_installation_order_complete|apply seq_NoDup].
  - intros i occurs.
    apply (Permutation_in i (Permutation_sym (child_installation_order_complete positive g _))) in occurs.
    apply in_seq in occurs. lia.
Qed.

Lemma adjacent_child_imaged_gap h arity local old_gap :
  slot_neighbouring_gaps h arity old_gap local ->
  outer_gap_image h arity old_gap = h + local.
Proof.
  unfold slot_neighbouring_gaps, outer_gap_image.
  intros [[-> ->]|[-> ->]].
  - rewrite Nat.leb_refl. lia.
  - assert ((S h <=? h) = false) by (apply Nat.leb_gt; lia).
    rewrite H. lia.
Qed.
