From Stdlib Require Import Arith.PeanoNat Lists.List Sorting.Permutation Sorting.Sorted Bool.Bool Lia.
From CaTTExp.Kernel Require Import Coherence.
From CaTTExp.FreeStructure Require Import PlanarPieces SlotGeometry SlotPlugging.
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

(* The key is increasing in installation order, including through the two
   transitions from point children to the left and right sweeps. *)
Definition child_installation_key (positive : nat -> bool) pivot arity i :=
  if positive i then
    if i <? pivot then arity + (arity - i) else S (2 * arity) + i
  else i.

Local Lemma sorted_seq start count :
  StronglySorted Nat.lt (seq start count).
Proof.
  revert start. induction count; intro start; cbn; constructor; auto.
  apply Forall_forall. intros i inside. apply in_seq in inside. lia.
Qed.

Local Lemma sorted_filter {A} (R : A -> A -> Prop) p xs :
  StronglySorted R xs -> StronglySorted R (filter p xs).
Proof.
  induction 1 as [|x xs sorted IH head]; cbn; [constructor|].
  destruct (p x); [constructor; [exact IH|]|exact IH].
  apply Forall_forall. intros y inside. apply filter_In in inside as [inside _].
  now apply (proj1 (Forall_forall _ _) head).
Qed.

Local Lemma sorted_change {A} (R S : A -> A -> Prop) xs :
  StronglySorted R xs ->
  (forall x y, In x xs -> In y xs -> R x y -> S x y) -> StronglySorted S xs.
Proof.
  intros sorted. induction sorted as [|x xs sorted IH head]; intro change; constructor.
  - apply IH. intros a b inside other. apply change; now right.
  - apply Forall_forall. intros y inside. apply change; [now left|now right|].
    now apply (proj1 (Forall_forall _ _) head).
Qed.

Local Lemma sorted_app {A} (R : A -> A -> Prop) xs ys :
  StronglySorted R xs -> StronglySorted R ys ->
  (forall x y, In x xs -> In y ys -> R x y) -> StronglySorted R (xs ++ ys).
Proof.
  intros sorted. induction sorted as [|x xs sorted IH head]; intros tail across; cbn; [exact tail|].
  constructor.
  - apply IH; [exact tail|]. intros a b inside other. apply across; [now right|exact other].
  - apply Forall_app. split; [exact head|].
    apply Forall_forall. intros y inside. apply across; [now left|exact inside].
Qed.

Local Lemma sorted_rev {A} (R : A -> A -> Prop) xs :
  StronglySorted R xs -> StronglySorted (fun x y => R y x) (rev xs).
Proof.
  induction 1 as [|x xs sorted IH head]; cbn; [constructor|].
  apply sorted_app; [exact IH|repeat constructor|].
  intros a b inside [<-|bad]; [|contradiction].
  apply (proj1 (Forall_forall _ _) head), (proj2 (in_rev _ _)), inside.
Qed.

Theorem child_installation_order_sorted positive pivot arity :
  StronglySorted (fun i j => child_installation_key positive pivot arity i <
    child_installation_key positive pivot arity j) (child_installation_order positive pivot arity).
Proof.
  unfold child_installation_order.
  set (positions := seq 0 arity).
  set (points := filter (fun i => negb (positive i)) positions).
  set (left := filter (fun i => positive i && (i <? pivot)) positions).
  set (right := filter (fun i => positive i && (pivot <=? i)) positions).
  assert (point_key : forall i, In i points ->
    i < arity /\ child_installation_key positive pivot arity i = i).
  { intros i [range point]%filter_In. apply in_seq in range. apply Bool.negb_true_iff in point.
    split; [lia|unfold child_installation_key; now rewrite point]. }
  assert (left_key : forall i, In i left ->
    i < arity /\ child_installation_key positive pivot arity i = arity + (arity - i)).
  { intros i [range [pos side]%Bool.andb_true_iff]%filter_In. apply in_seq in range.
    split; [lia|unfold child_installation_key; now rewrite pos, side]. }
  assert (right_key : forall i, In i right ->
    i < arity /\ child_installation_key positive pivot arity i = S (2 * arity) + i).
  { intros i [range [pos side]%Bool.andb_true_iff]%filter_In. apply in_seq in range.
    assert ((i <? pivot) = false) by now apply Nat.ltb_ge, Nat.leb_le.
    split; [lia|unfold child_installation_key; now rewrite pos, H]. }
  assert (positions_sorted : StronglySorted Nat.lt positions) by apply sorted_seq.
  apply sorted_app.
  - eapply sorted_change; [apply sorted_filter, positions_sorted|].
    intros i j [_ ->]%point_key [_ ->]%point_key. trivial.
  - apply sorted_app.
    + eapply sorted_change; [apply sorted_rev, sorted_filter, positions_sorted|].
      intros i j i_in j_in order. change (j < i) in order. apply <- in_rev in i_in; apply <- in_rev in j_in.
      destruct (left_key i i_in) as [bi ->], (left_key j j_in) as [bj ->]. lia.
    + eapply sorted_change; [apply sorted_filter, positions_sorted|].
      intros i j [_ ->]%right_key [_ ->]%right_key. lia.
    + intros i j i_in j_in. apply <- in_rev in i_in.
      destruct (left_key i i_in) as [bi ->], (right_key j j_in) as [bj ->]. lia.
  - intros i j i_in [j_in|j_in]%in_app_or.
    + apply <- in_rev in j_in.
      destruct (point_key i i_in) as [bi ->], (left_key j j_in) as [bj ->]. lia.
    + destruct (point_key i i_in) as [bi ->], (right_key j j_in) as [bj ->]. lia.
Qed.

Local Lemma sorted_prefix_key (key : nat -> nat) done i pending :
  StronglySorted (fun x y => key x < key y) (done ++ i :: pending) ->
  (forall j, In j done -> key j < key i) /\
  (forall j, In j pending -> key i < key j).
Proof.
  induction done as [|a done IH]; cbn.
  - intro sorted. inversion sorted as [|? ? _ head]; subst.
    split; [contradiction|]. intros j inside. now apply (proj1 (Forall_forall _ _) head).
  - intro sorted. inversion sorted as [|? ? tail head]; subst.
    destruct (IH tail) as [earlier later]. split; [|exact later].
    intros j [<-|inside]; [|now apply earlier].
    apply (proj1 (Forall_forall _ _) head), in_or_app. right. now left.
Qed.

Theorem child_installation_frontier positive pivot arity done i pending :
  child_installation_order positive pivot arity = done ++ i :: pending ->
  let on_left := i < pivot in
  positive i = true ->
  (forall k, k < arity -> ((on_left /\ i < k < pivot) \/ (~ on_left /\ k < i)) ->
    In k done) /\
  (forall j, In j done -> positive j = true ->
    (on_left /\ i < j < pivot) \/ (~ on_left /\ j < i)).
Proof.
  intros order on_left positive_i. unfold on_left.
  pose proof (child_installation_order_sorted positive pivot arity) as sorted.
  rewrite order in sorted. destruct (sorted_prefix_key _ _ _ _ sorted) as [earlier later].
  pose proof (child_installation_order_complete positive pivot arity) as permutation.
  rewrite order in permutation.
  assert (valid : forall j, In j (done ++ i :: pending) -> j < arity).
  { intros j occurs.
    apply (Permutation_in j (Permutation_sym permutation)) in occurs. apply in_seq in occurs. lia. }
  assert (i_bound : i < arity) by (apply valid, in_or_app; right; now left).
  assert (done_by_key : forall j, j < arity ->
    child_installation_key positive pivot arity j < child_installation_key positive pivot arity i ->
    In j done).
  { intros j bounded key.
    assert (occurs : In j (done ++ i :: pending)).
    { apply (Permutation_in j permutation), in_seq. lia. }
    apply in_app_or in occurs as [occurs|[<-|occurs]]; [exact occurs|lia|].
    specialize (later j occurs). lia. }
  unfold child_installation_key in earlier, done_by_key.
  rewrite positive_i in earlier, done_by_key.
  split.
  - intros k k_bound location. apply done_by_key; [exact k_bound|].
    destruct location as [[left between]|[right before]].
    + assert (at_left : (i <? pivot) = true) by now apply Nat.ltb_lt.
      assert (k_left : (k <? pivot) = true) by (apply Nat.ltb_lt; lia).
      rewrite at_left, k_left. destruct (positive k); lia.
    + assert (at_right : (i <? pivot) = false) by (apply Nat.ltb_ge; lia).
      rewrite at_right. destruct (positive k), (k <? pivot); lia.
  - intros j j_in positive_j.
    assert (j_bound : j < arity) by (apply valid, in_or_app; now left).
    specialize (earlier j j_in). rewrite positive_j in earlier.
    destruct (i <? pivot) eqn:at_i, (j <? pivot) eqn:at_j;
      apply Nat.ltb_lt in at_i || apply Nat.ltb_ge in at_i;
      apply Nat.ltb_lt in at_j || apply Nat.ltb_ge in at_j; lia.
Qed.

(* A pending child contributes one input, even if its final arity is zero.
   Widths outside the interval between two anchors need not be final yet. *)
Fixpoint child_prefix_arity (width : nat -> nat) (i : nat) :=
  match i with
  | 0 => 0
  | S j => child_prefix_arity width j + width j
  end.

Definition partial_child_arity (width : nat -> nat) (done : list nat) i :=
  if in_dec Nat.eq_dec i done then width i else 1.

Local Lemma child_prefix_arity_monotone width i j :
  i <= j -> child_prefix_arity width i <= child_prefix_arity width j.
Proof. induction 1; cbn; lia. Qed.

Local Lemma child_prefix_arity_interval f g i j :
  i <= j -> (forall k, i <= k < j -> f k = g k) ->
  child_prefix_arity f j + child_prefix_arity g i =
  child_prefix_arity g j + child_prefix_arity f i.
Proof.
  induction 1 as [|j bound IH]; intro agree; [lia|].
  cbn. rewrite (agree j) by lia.
  assert (partial : forall k, i <= k < j -> f k = g k) by (intros; apply agree; lia).
  specialize (IH partial). lia.
Qed.

Theorem child_prefix_arity_frontier width done i j :
  i <= j -> (forall k, i <= k < j -> In k done) ->
  child_prefix_arity (partial_child_arity width done) j + child_prefix_arity width i =
  child_prefix_arity width j + child_prefix_arity (partial_child_arity width done) i.
Proof.
  intros bound installed. apply child_prefix_arity_interval; [exact bound|].
  intros k between. unfold partial_child_arity. destruct (in_dec _ _ _); [reflexivity|].
  now apply installed in between.
Qed.

Inductive assembly_anchor :=
| assembly_parent
| assembly_child (index local : nat).

Definition assembly_anchor_gap width pivot anchor :=
  match anchor with
  | assembly_parent => child_prefix_arity width pivot
  | assembly_child index local => child_prefix_arity width index + local
  end.

Definition installed_assembly_anchor width (positive : nat -> bool) done anchor :=
  match anchor with
  | assembly_parent => True
  | assembly_child index local =>
      In index done /\ positive index = true /\ local <= width index
  end.

(* Any earlier positive contributor, or the parent if it contributes,
   determines the gap before the graft. The anchor and the incoming
   child must select the same gap in the fully installed tree. *)
Theorem child_installation_neighbours width positive pivot arity prefix done i pending anchor local :
  pivot <= arity ->
  child_installation_order positive pivot arity = prefix ++ i :: pending ->
  Permutation prefix done ->
  positive i = true -> local <= width i ->
  installed_assembly_anchor width positive done anchor ->
  assembly_anchor_gap width pivot anchor = child_prefix_arity width i + local ->
  slot_neighbouring_gaps
    (child_prefix_arity (partial_child_arity width done) i) (width i)
    (assembly_anchor_gap (partial_child_arity width done) pivot anchor) local.
Proof.
  intros pivot_bound order prefix_done selected local_bound installed same.
  destruct (child_installation_frontier positive pivot arity prefix i pending order selected)
    as [frontier earlier].
  pose proof (child_installation_order_complete positive pivot arity) as schedule.
  rewrite order in schedule.
  assert (scheduled : forall k, In k (prefix ++ i :: pending) -> k < arity).
  { intros k occurs. apply (Permutation_in k (Permutation_sym schedule)) in occurs.
    apply in_seq in occurs. lia. }
  assert (i_bound : i < arity) by (apply scheduled, in_or_app; right; now left).
  assert (fresh : ~ In i done).
  { pose proof (Permutation_NoDup schedule (seq_NoDup arity 0)) as distinct.
    intro occurs. apply (NoDup_remove_2 prefix pending i distinct), in_or_app. left.
    exact (Permutation_in i (Permutation_sym prefix_done) occurs). }
  set (f := child_prefix_arity width) in *.
  set (p := child_prefix_arity (partial_child_arity width done)) in *.
  assert (pending_width : p (S i) = p i + 1).
  { unfold p. cbn [child_prefix_arity]. unfold partial_child_arity.
    destruct (in_dec Nat.eq_dec i done); [contradiction|reflexivity]. }
  assert (full_width : forall k, f (S k) = f k + width k) by reflexivity.
  assert (full_order : forall a b, a <= b -> f a <= f b)
    by (intros; now apply child_prefix_arity_monotone).
  assert (interval : forall a b, a <= b -> (forall k, a <= k < b -> In k done) ->
    p b + f a = f b + p a) by (intros; now apply child_prefix_arity_frontier).
  destruct anchor as [|j previous]; cbn [assembly_anchor_gap] in same |- *; fold f in same; fold p.
  - destruct (Nat.lt_ge_cases i pivot) as [left|right].
    + assert (all : forall k, S i <= k < pivot -> In k done).
      { intros k pos. apply (Permutation_in k prefix_done), frontier; [lia|left; lia]. }
      pose proof (interval (S i) pivot ltac:(lia) all) as gap.
      pose proof (full_order (S i) pivot ltac:(lia)) as full_gap.
      rewrite full_width in gap, full_gap. right. lia.
    + assert (all : forall k, pivot <= k < i -> In k done).
      { intros k pos. apply (Permutation_in k prefix_done), frontier; [lia|right; lia]. }
      pose proof (interval pivot i right all) as gap.
      pose proof (full_order pivot i right) as full_gap.
      left. lia.
  - destruct installed as (known & contributes & previous_bound).
    pose proof (Permutation_in j (Permutation_sym prefix_done) known) as in_prefix.
    assert (j_bound : j < arity) by (apply scheduled, in_or_app; now left).
    destruct (earlier j in_prefix contributes) as [[left range]|[right range]].
    + assert (all : forall k, S i <= k < j -> In k done).
      { intros k pos. apply (Permutation_in k prefix_done), frontier; [lia|left; lia]. }
      pose proof (interval (S i) j ltac:(lia) all) as gap.
      pose proof (full_order (S i) j ltac:(lia)) as full_gap.
      rewrite full_width in gap, full_gap. right. lia.
    + assert (all : forall k, j <= k < i -> In k done).
      { intros k pos. apply (Permutation_in k prefix_done), frontier; [lia|right; lia]. }
      pose proof (interval j i ltac:(lia) all) as gap.
      pose proof (full_order (S j) i ltac:(lia)) as full_gap.
      rewrite full_width in full_gap. left. lia.
Qed.

Lemma slot_forest_inputs children :
  slot_inputs (slot_forest_word children) = flat_map tree_inputs children.
Proof.
  induction children as [|child rest IH]; [reflexivity|].
  change (slot_inputs (slot_word child ++ slot_forest_word rest) = tree_inputs child ++ flat_map tree_inputs rest).
  unfold slot_inputs at 1. rewrite flat_map_app.
  fold (slot_inputs (slot_word child)). fold (slot_inputs (slot_forest_word rest)).
  now rewrite slot_inputs_exact, IH.
Qed.

(* The corolla's descriptor contributes no inputs. Thus in either position
   of the parent descriptor the hole starts after the same child prefix. *)
Definition slot_child_context P pivot Y prefix child suffix
    (bound : pivot <= length (prefix ++ child :: suffix)) :
    {slot : slot_context child
              (Vertex P pivot Y (prefix ++ Edge (root child) :: suffix))
              (Vertex P pivot Y (prefix ++ child :: suffix)) |
      length (slot_inputs (slot_context_left slot)) = length (flat_map tree_inputs prefix)}.
Proof.
  destruct (pivot <=? length prefix) eqn:side.
  - apply Nat.leb_le in side.
    pose proof (firstn_skipn pivot prefix) as split.
    set (left := firstn pivot prefix) in *.
    set (mid := skipn pivot prefix) in *.
    assert (at_parent : length left = pivot) by (unfold left; rewrite length_firstn; lia).
    set (descriptor := slot_shape P pivot Y (map root (prefix ++ child :: suffix))).
    unshelve refine (exist _ {| slot_context_plug := slot_plug_child P pivot Y prefix child suffix bound;
      slot_context_left := slot_forest_word left ++ descriptor :: slot_forest_word mid;
      slot_context_right := slot_forest_word suffix |} _).
    + replace (Vertex P pivot Y (prefix ++ Edge (root child) :: suffix))
        with (Vertex P (length left) Y (left ++ (mid ++ Edge (root child) :: suffix)))
        by now rewrite at_parent, app_assoc, split.
      rewrite slot_word_prefix, slot_forest_app.
      change (slot_forest_word left ++
        slot_shape P (length left) Y (map root (left ++ mid ++ Edge (root child) :: suffix)) ::
        (slot_forest_word mid ++ slot_input (root child) :: slot_forest_word suffix) =
        (slot_forest_word left ++ descriptor :: slot_forest_word mid) ++
          slot_input (root child) :: slot_forest_word suffix).
      unfold descriptor. rewrite at_parent.
      rewrite (app_assoc left mid), split, !map_app. cbn [map root].
      now rewrite <- app_assoc.
    + replace (Vertex P pivot Y (prefix ++ child :: suffix))
        with (Vertex P (length left) Y (left ++ (mid ++ child :: suffix)))
        by now rewrite at_parent, app_assoc, split.
      rewrite slot_word_prefix, slot_forest_app.
      change (slot_forest_word left ++
        slot_shape P (length left) Y (map root (left ++ mid ++ child :: suffix)) ::
        (slot_forest_word mid ++ slot_word child ++ slot_forest_word suffix) =
        (slot_forest_word left ++ descriptor :: slot_forest_word mid) ++
          slot_word child ++ slot_forest_word suffix).
      unfold descriptor. rewrite at_parent, (app_assoc left mid), split. now rewrite <- app_assoc.
    + cbn [slot_context_left]. unfold slot_inputs at 1. rewrite flat_map_app.
      change (length (slot_inputs (slot_forest_word left) ++ slot_inputs (slot_forest_word mid)) =
        length (flat_map tree_inputs prefix)).
      now rewrite !slot_forest_inputs, <- flat_map_app, split.
  - apply Nat.leb_gt in side.
    set (take := pivot - S (length prefix)).
    pose proof (firstn_skipn take suffix) as split.
    set (mid := firstn take suffix) in *.
    set (right := skipn take suffix) in *.
    assert (at_parent : forall T, pivot = length (prefix ++ T :: mid)).
    { intro T. unfold mid, take. rewrite length_app. cbn [length].
      rewrite length_firstn, Nat.min_l; [lia|].
      rewrite length_app in bound. cbn [length] in bound. lia. }
    set (descriptor := slot_shape P pivot Y (map root (prefix ++ child :: suffix))).
    unshelve refine (exist _ {| slot_context_plug := slot_plug_child P pivot Y prefix child suffix bound;
      slot_context_left := slot_forest_word prefix;
      slot_context_right := slot_forest_word mid ++ descriptor :: slot_forest_word right |} _).
    + replace (Vertex P pivot Y (prefix ++ Edge (root child) :: suffix))
        with (Vertex P (length (prefix ++ Edge (root child) :: mid)) Y
          ((prefix ++ Edge (root child) :: mid) ++ right))
        by (rewrite <- at_parent, <- app_assoc; cbn [app]; now rewrite split).
      rewrite slot_word_prefix, slot_forest_app.
      change ((slot_forest_word prefix ++ slot_input (root child) :: slot_forest_word mid) ++
        slot_shape P (length (prefix ++ Edge (root child) :: mid)) Y
          (map root ((prefix ++ Edge (root child) :: mid) ++ right)) :: slot_forest_word right =
        slot_forest_word prefix ++ slot_input (root child) :: slot_forest_word mid ++ descriptor :: slot_forest_word right).
      unfold descriptor. rewrite <- at_parent, <- !app_assoc. cbn [app].
      rewrite split, !map_app. cbn [map root]. reflexivity.
    + replace (Vertex P pivot Y (prefix ++ child :: suffix))
        with (Vertex P (length (prefix ++ child :: mid)) Y ((prefix ++ child :: mid) ++ right))
        by (rewrite <- at_parent, <- app_assoc; cbn [app]; now rewrite split).
      rewrite slot_word_prefix, slot_forest_app.
      change ((slot_forest_word prefix ++ slot_word child ++ slot_forest_word mid) ++
        slot_shape P (length (prefix ++ child :: mid)) Y
          (map root ((prefix ++ child :: mid) ++ right)) :: slot_forest_word right =
        slot_forest_word prefix ++ slot_word child ++ slot_forest_word mid ++ descriptor :: slot_forest_word right).
      unfold descriptor. rewrite <- at_parent, <- !app_assoc. cbn [app]. now rewrite split.
    + cbn [slot_context_left]. now rewrite slot_forest_inputs.
Defined.

Definition tree_child_arity children i :=
  length (tree_inputs (nth i children (Edge 0))).

Lemma tree_child_arity_at children i child :
  nth_error children i = Some child ->
  tree_child_arity children i = length (tree_inputs child).
Proof.
  intro child_at. unfold tree_child_arity.
  now erewrite nth_error_nth.
Qed.

Lemma installed_children_prefix_width done width offset children :
  (forall i child, nth_error children i = Some child ->
    width (offset + i) = length (tree_inputs child)) ->
  child_prefix_arity (partial_child_arity width done) (offset + length children) =
  child_prefix_arity (partial_child_arity width done) offset +
    length (flat_map tree_inputs (installed_children done offset children)).
Proof.
  revert offset. induction children as [|child rest IH]; intros offset arities.
  - cbn [length installed_children flat_map]. now rewrite !Nat.add_0_r.
  - cbn [length installed_children flat_map]. rewrite length_app.
    replace (offset + S (length rest)) with (S offset + length rest) by lia.
    rewrite IH.
    + cbn [child_prefix_arity]. unfold partial_child_arity at 2.
      assert (head : width offset = length (tree_inputs child)).
      { rewrite <- (Nat.add_0_r offset) at 1. now apply (arities 0 child). }
      destruct (in_dec Nat.eq_dec offset done); [lia|cbn [tree_inputs length]; lia].
    + intros i tree at_i.
      replace (S offset + i) with (offset + S i) by lia. now apply (arities (S i) tree).
Qed.

Lemma installed_children_hole_prefix_width done prefix child suffix :
  let children := prefix ++ child :: suffix in
  child_prefix_arity (partial_child_arity (tree_child_arity children) done) (length prefix) =
  length (flat_map tree_inputs (installed_children done 0 prefix)).
Proof.
  intro children.
  change (child_prefix_arity (partial_child_arity (tree_child_arity children) done)
    (0 + length prefix) = length (flat_map tree_inputs (installed_children done 0 prefix))).
  erewrite installed_children_prefix_width; [reflexivity|].
  intros i tree at_i. apply tree_child_arity_at.
  unfold children. rewrite nth_error_app1; [exact at_i|].
  apply (proj1 (nth_error_Some prefix i)). congruence.
Qed.

Local Lemma partial_child_arity_unchanged width done i k :
  k <> i ->
  partial_child_arity width (i :: done) k = partial_child_arity width done k.
Proof.
  intro other. unfold partial_child_arity.
  destruct (in_dec Nat.eq_dec k done), (in_dec Nat.eq_dec k (i :: done)); auto.
  - exfalso. apply n. now right.
  - destruct i0; [congruence|contradiction].
Qed.

Theorem child_prefix_arity_install width done i j :
  ~ In i done ->
  let before := child_prefix_arity (partial_child_arity width done) in
  let after := child_prefix_arity (partial_child_arity width (i :: done)) in
  (j <= i -> after j = before j) /\ (i < j -> S (after j) = before j + width i).
Proof.
  intros fresh before after.
  assert (step_before : forall k, before (S k) = before k + partial_child_arity width done k)
    by reflexivity.
  assert (step_after : forall k, after (S k) = after k + partial_child_arity width (i :: done) k)
    by reflexivity.
  induction j as [|j [earlier later]]; [split; [reflexivity|lia]|].
  rewrite step_before, step_after.
  destruct (Nat.eq_dec j i) as [->|different].
  - assert (pending_width : partial_child_arity width done i = 1).
    { unfold partial_child_arity. destruct (in_dec Nat.eq_dec i done); [contradiction|reflexivity]. }
    assert (installed_width : partial_child_arity width (i :: done) i = width i).
    { unfold partial_child_arity. destruct (in_dec Nat.eq_dec i (i :: done)); [reflexivity|].
      exfalso. apply n. now left. }
    rewrite pending_width, installed_width. specialize (earlier (Nat.le_refl i)). lia.
  - rewrite partial_child_arity_unchanged by exact different.
    split; [intro bound; rewrite earlier by lia|intro bound; specialize (later ltac:(lia))]; lia.
Qed.

Theorem assembly_anchor_gap_install width positive pivot done i anchor :
  ~ In i done ->
  installed_assembly_anchor width positive done anchor ->
  let h := child_prefix_arity (partial_child_arity width done) i in
  outer_gap_image h (width i) (assembly_anchor_gap (partial_child_arity width done) pivot anchor) =
    assembly_anchor_gap (partial_child_arity width (i :: done)) pivot anchor.
Proof.
  intros fresh installed h.
  set (before := child_prefix_arity (partial_child_arity width done)) in *.
  set (after := child_prefix_arity (partial_child_arity width (i :: done))).
  assert (pending_width : before (S i) = before i + 1).
  { unfold before. cbn [child_prefix_arity]. unfold partial_child_arity.
    destruct (in_dec Nat.eq_dec i done); [contradiction|reflexivity]. }
  assert (monotone : forall j k, j <= k -> before j <= before k).
  { intros. now apply child_prefix_arity_monotone. }
  assert (width_update : forall j, (j <= i -> after j = before j) /\
    (i < j -> S (after j) = before j + width i)).
  { intro j. now apply child_prefix_arity_install. }
  unfold outer_gap_image, h.
  destruct anchor as [|j local]; cbn [assembly_anchor_gap]; fold before after.
  - destruct (Nat.le_gt_cases pivot i) as [left|right].
    + assert (side : (before pivot <=? before i) = true) by (apply Nat.leb_le; now apply monotone).
      rewrite side. symmetry. now apply (proj1 (width_update pivot)).
    + pose proof (monotone (S i) pivot ltac:(lia)) as gap.
      pose proof (proj2 (width_update pivot) right) as update.
      assert (side : (before pivot <=? before i) = false) by (apply Nat.leb_gt; lia).
      rewrite side. lia.
  - destruct installed as (known & _ & local_bound).
    destruct (Nat.lt_ge_cases j i) as [left|right].
    + assert (done_width : before (S j) = before j + width j).
      { unfold before. cbn [child_prefix_arity]. unfold partial_child_arity.
        destruct (in_dec Nat.eq_dec j done); [reflexivity|contradiction]. }
      pose proof (monotone (S j) i ltac:(lia)) as gap.
      assert (side : (before j + local <=? before i) = true) by (apply Nat.leb_le; lia).
      rewrite side, (proj1 (width_update j)) by lia. reflexivity.
    + assert (strict : i < j) by (destruct (Nat.eq_dec i j) as [->|]; [contradiction|lia]).
      pose proof (monotone (S i) j ltac:(lia)) as gap.
      pose proof (proj2 (width_update j) strict) as update.
      assert (side : (before j + local <=? before i) = false) by (apply Nat.leb_gt; lia).
      rewrite side. lia.
Qed.

Local Definition nth_child_split children i child (position : nth_error children i = Some child) :
  {prefix : list tree & {suffix : list tree |
    children = prefix ++ child :: suffix /\ length prefix = i}}.
Proof.
  revert i position. induction children as [|head tail IH]; intros [|i] position;
    cbn [nth_error] in position; try discriminate.
  - inversion position. subst head. exists [], tail. now split.
  - destruct (IH i position) as (prefix & suffix & split & count).
    exists (head :: prefix), suffix. cbn [app length]. now rewrite split, count.
Defined.

Local Lemma installed_children_length done offset children :
  length (installed_children done offset children) = length children.
Proof. revert offset. induction children; intro offset; cbn; auto. Qed.

Definition installed_children_slot_context P pivot Y children done i child
    (bound : pivot <= length children) (fresh : ~ In i done)
    (position : nth_error children i = Some child) :
    {slot : slot_context child
       (Vertex P pivot Y (installed_children done 0 children))
       (Vertex P pivot Y (installed_children (i :: done) 0 children)) |
     length (slot_inputs (slot_context_left slot)) =
       child_prefix_arity (partial_child_arity (tree_child_arity children) done) i}.
Proof.
  destruct (nth_child_split children i child position) as (prefix & suffix & -> & <-).
  rewrite !installed_children_append. cbn [Nat.add installed_children].
  rewrite !installed_children_irrelevant by lia.
  destruct (in_dec Nat.eq_dec (length prefix) done) as [bad|absent]; [contradiction|].
  destruct (in_dec Nat.eq_dec (length prefix) (length prefix :: done)) as [present|bad];
    [|exfalso; apply bad; now left].
  assert (partial_bound : pivot <= length (installed_children done 0 prefix ++
    child :: installed_children done (S (length prefix)) suffix)).
  { rewrite length_app. cbn [length]. rewrite !installed_children_length.
    now rewrite length_app in bound. }
  destruct (slot_child_context P pivot Y (installed_children done 0 prefix) child
    (installed_children done (S (length prefix)) suffix) partial_bound) as [context left_count].
  exists context. rewrite left_count. symmetry. apply installed_children_hole_prefix_width.
Defined.

Theorem installed_children_slot_neighbours P pivot Y children done i child bound fresh position
    positive prefix pending anchor local :
  child_installation_order positive pivot (length children) = prefix ++ i :: pending ->
  Permutation prefix done ->
  positive i = true -> local <= length (tree_inputs child) ->
  installed_assembly_anchor (tree_child_arity children) positive done anchor ->
  assembly_anchor_gap (tree_child_arity children) pivot anchor =
    child_prefix_arity (tree_child_arity children) i + local ->
  let context := proj1_sig (installed_children_slot_context P pivot Y children done i child
    bound fresh position) in
  slot_neighbouring_gaps (length (slot_inputs (slot_context_left context)))
    (length (tree_inputs child))
    (assembly_anchor_gap (partial_child_arity (tree_child_arity children) done) pivot anchor)
    local.
Proof.
  intros order prefix_done selected local_bound installed same context.
  unfold context. rewrite (proj2_sig (installed_children_slot_context P pivot Y children done i child
    bound fresh position)).
  rewrite <- (tree_child_arity_at children i child position) in local_bound |- *.
  now apply (child_installation_neighbours _ positive pivot (length children) prefix done i pending anchor local).
Qed.

Lemma child_prefix_arity_before_install width done i :
  ~ In i done ->
  child_prefix_arity (partial_child_arity width (i :: done)) i =
  child_prefix_arity (partial_child_arity width done) i.
Proof.
  intro fresh. now apply (proj1 (child_prefix_arity_install width done i i fresh)).
Qed.

Lemma assembly_anchor_installed_next width positive done i anchor :
  installed_assembly_anchor width positive (i :: done) anchor ->
  installed_assembly_anchor width positive done anchor \/
  exists local, anchor = assembly_child i local /\ positive i = true /\ local <= width i.
Proof.
  destruct anchor as [|j local]; [now left|].
  intros ([<-|inside] & selected & bound); [right; now exists local|now left].
Qed.

(* At every scheduled frontier all installed contributors to one final
   gap already occupy one common gap. The parent is an anchor only when
   its coordinate contributes; its eligibility is selected by the caller. *)
Theorem child_installation_common_gap width positive pivot arity prefix rest a b :
  pivot <= arity ->
  child_installation_order positive pivot arity = prefix ++ rest ->
  installed_assembly_anchor width positive (rev prefix) a ->
  installed_assembly_anchor width positive (rev prefix) b ->
  assembly_anchor_gap width pivot a = assembly_anchor_gap width pivot b ->
  assembly_anchor_gap (partial_child_arity width (rev prefix)) pivot a =
  assembly_anchor_gap (partial_child_arity width (rev prefix)) pivot b.
Proof.
  intro pivot_bound. revert rest a b.
  induction prefix as [|i prefix IH] using rev_ind; intros rest a b order a_ready b_ready same.
  - destruct a, b; cbn in *; tauto.
  - rewrite rev_app_distr in *. cbn [rev app] in *.
    rewrite <- app_assoc in order. cbn [app] in order.
    pose proof (child_installation_order_complete positive pivot arity) as permutation.
    rewrite order in permutation.
    pose proof (Permutation_NoDup permutation (seq_NoDup arity 0)) as distinct.
    assert (fresh : ~ In i (rev prefix)).
    { intro occurs. apply (NoDup_remove_2 prefix rest i distinct), in_or_app. left.
      exact (proj2 (in_rev prefix i) occurs). }
    assert (propagate : forall anchor, installed_assembly_anchor width positive (rev prefix) anchor ->
      outer_gap_image (child_prefix_arity (partial_child_arity width (rev prefix)) i) (width i)
        (assembly_anchor_gap (partial_child_arity width (rev prefix)) pivot anchor) =
      assembly_anchor_gap (partial_child_arity width (i :: rev prefix)) pivot anchor).
    { intros. now apply (assembly_anchor_gap_install width positive). }
    assert (new_anchor : forall anchor local, installed_assembly_anchor width positive (rev prefix) anchor ->
      positive i = true -> local <= width i ->
      assembly_anchor_gap width pivot anchor = child_prefix_arity width i + local ->
      assembly_anchor_gap (partial_child_arity width (i :: rev prefix)) pivot anchor =
      assembly_anchor_gap (partial_child_arity width (i :: rev prefix)) pivot (assembly_child i local)).
    { intros anchor local ready selected bounded final_gap.
      rewrite <- (propagate anchor ready).
      cbn [assembly_anchor_gap]. rewrite child_prefix_arity_before_install by exact fresh.
      apply adjacent_child_imaged_gap.
      eapply child_installation_neighbours; try eassumption. apply Permutation_rev. }
    destruct (assembly_anchor_installed_next _ _ _ _ _ a_ready)
      as [a_old|(x & -> & x_selected & x_range)].
    + destruct (assembly_anchor_installed_next _ _ _ _ _ b_ready)
        as [b_old|(y & -> & y_selected & y_range)].
      * rewrite <- (propagate a a_old), <- (propagate b b_old).
        now rewrite (IH (i :: rest) a b order a_old b_old same).
      * now apply new_anchor.
    + destruct (assembly_anchor_installed_next _ _ _ _ _ b_ready)
        as [b_old|(y & -> & y_selected & y_range)].
      * symmetry. apply new_anchor; auto.
      * cbn [assembly_anchor_gap] in same |- *. lia.
Qed.

Corollary child_prefix_arity_empty width i :
  child_prefix_arity (partial_child_arity width []) i = i.
Proof.
  induction i as [|i IH]; [reflexivity|].
  cbn [child_prefix_arity]. change (child_prefix_arity (partial_child_arity width []) i + 1 = S i). lia.
Qed.

Corollary child_prefix_arity_complete width done i :
  (forall k, k < i -> In k done) ->
  child_prefix_arity (partial_child_arity width done) i = child_prefix_arity width i.
Proof.
  intro installed. pose proof (child_prefix_arity_frontier width done 0 i ltac:(lia)
    ltac:(intros; apply installed; lia)) as at_all.
  cbn [child_prefix_arity] in at_all. lia.
Qed.
