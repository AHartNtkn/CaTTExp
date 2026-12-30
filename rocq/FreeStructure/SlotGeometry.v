From Stdlib Require Import Arith.PeanoNat Lists.List Lia.
From CaTTExp.Kernel Require Import Coherence.
From CaTTExp.FreeStructure Require Import PlanarPieces.
Import ListNotations.

(* Ancestor subtrees change as a slot is filled. Their local shape and the
   objects at its boundary do not, so record only these in a slot word. *)
Inductive slot_item :=
| slot_input (X : nat)
| slot_shape (P : globe) (g Y : nat) (inputs : list nat).

Definition slot_item_of (item : word_item) : slot_item :=
  match item with
  | word_input X | word_vertex (Edge X) => slot_input X
  | word_vertex (Vertex P g Y children) => slot_shape P g Y (map root children)
  end.

Definition slot_word T := map slot_item_of (input_word T).

(* Plug at one occurrence of an input. The two vertex rules say that the
   selected branch is respectively before or after the vertex's own shape. *)
Inductive slot_plug (insert : tree) : tree -> tree -> Prop :=
| plug_edge : slot_plug insert (Edge (root insert)) insert
| plug_before P Y prefix old new middle suffix :
    slot_plug insert old new ->
    slot_plug insert
      (Vertex P (length prefix + S (length middle)) Y (prefix ++ old :: middle ++ suffix))
      (Vertex P (length prefix + S (length middle)) Y (prefix ++ new :: middle ++ suffix))
| plug_after P Y prefix middle old new suffix :
    slot_plug insert old new ->
    slot_plug insert
      (Vertex P (length prefix) Y (prefix ++ middle ++ old :: suffix))
      (Vertex P (length prefix) Y (prefix ++ middle ++ new :: suffix)).

Lemma slot_plug_root insert old new :
  slot_plug insert old new -> root new = root old.
Proof. destruct 1; reflexivity. Qed.

Lemma slot_plug_planar D insert old new :
  slot_plug insert old new -> planar D insert -> planar D old -> planar D new.
Proof.
  induction 1; intros inserted outer; [exact inserted| |].
  - inversion outer as [|? ? ? ? output gap shape children]; subst.
    rewrite !map_app in shape. cbn [map] in shape.
    rewrite <- (slot_plug_root _ _ _ H) in shape.
    rewrite !Forall_app in children. destruct children as (pre & branch).
    inversion branch as [|? ? old_typed rest]; subst.
    constructor.
    + exact output.
    + rewrite !length_app in *. cbn [length] in *. lia.
    + rewrite !map_app. cbn [map]. exact shape.
    + apply Forall_app. split; [exact pre|]. constructor; auto.
  - inversion outer as [|? ? ? ? output gap shape children]; subst.
    rewrite !map_app in shape. cbn [map] in shape.
    rewrite <- (slot_plug_root _ _ _ H) in shape.
    rewrite !Forall_app in children. destruct children as (pre & mid & branch).
    inversion branch as [|? ? old_typed rest]; subst.
    constructor.
    + exact output.
    + rewrite !length_app in *. cbn [length] in *. lia.
    + rewrite !map_app. cbn [map]. exact shape.
    + apply Forall_app. split; [exact pre|].
      apply Forall_app. split; [exact mid|]. constructor; auto.
Qed.

Local Lemma firstn_prefix {A} (prefix suffix : list A) :
  firstn (length prefix) (prefix ++ suffix) = prefix.
Proof. rewrite firstn_app, firstn_all, Nat.sub_diag. now rewrite app_nil_r. Qed.

Local Lemma skipn_prefix {A} (prefix suffix : list A) :
  skipn (length prefix) (prefix ++ suffix) = suffix.
Proof. rewrite skipn_app, skipn_all, Nat.sub_diag. reflexivity. Qed.

Definition slot_forest_word Ts := concat (map slot_word Ts).

Lemma slot_word_vertex P g Y Ts :
  slot_word (Vertex P g Y Ts) =
    slot_forest_word (firstn g Ts) ++
    slot_shape P g Y (map root Ts) :: slot_forest_word (skipn g Ts).
Proof.
  unfold slot_word, slot_forest_word. cbn [input_word].
  rewrite map_app. cbn [map slot_item_of].
  rewrite !concat_map, !firstn_map, !skipn_map, !map_map. reflexivity.
Qed.

Lemma slot_forest_app a b :
  slot_forest_word (a ++ b) = slot_forest_word a ++ slot_forest_word b.
Proof. unfold slot_forest_word. now rewrite map_app, concat_app. Qed.

Lemma slot_word_prefix P Y pre post :
  slot_word (Vertex P (length pre) Y (pre ++ post)) =
    slot_forest_word pre ++ slot_shape P (length pre) Y (map root (pre ++ post))
    :: slot_forest_word post.
Proof. now rewrite slot_word_vertex, firstn_prefix, skipn_prefix. Qed.

Theorem slot_plug_word insert old new :
  slot_plug insert old new ->
  exists left right,
    slot_word old = left ++ slot_input (root insert) :: right /\
    slot_word new = left ++ slot_word insert ++ right.
Proof.
  induction 1 as [|P Y pre old new mid post plug [left [right [out into]]]
                  |P Y pre mid old new post plug [left [right [out into]]]].
  - exists [], []. simpl. now rewrite app_nil_r.
  - assert (roots : map root (pre ++ old :: mid ++ post) =
                    map root (pre ++ new :: mid ++ post)).
    { rewrite !map_app. cbn [map]. now rewrite (slot_plug_root _ _ _ plug). }
    replace (pre ++ old :: mid ++ post) with ((pre ++ old :: mid) ++ post)
      in * by now rewrite <- app_assoc.
    replace (pre ++ new :: mid ++ post) with ((pre ++ new :: mid) ++ post)
      in * by now rewrite <- app_assoc.
    set (tail := slot_shape P (length pre + S (length mid)) Y
      (map root ((pre ++ old :: mid) ++ post)) :: slot_forest_word post).
    exists (slot_forest_word pre ++ left), (right ++ slot_forest_word mid ++ tail).
    replace (length pre + S (length mid)) with (length (pre ++ old :: mid))
      at 1 by now rewrite length_app.
    split.
    + rewrite slot_word_prefix, slot_forest_app. cbn [slot_forest_word map concat].
      rewrite out. unfold tail. rewrite length_app. cbn [length].
      now rewrite <- !app_assoc.
    + replace (length pre + S (length mid)) with (length (pre ++ new :: mid))
        by now rewrite length_app.
      rewrite slot_word_prefix, slot_forest_app. cbn [slot_forest_word map concat].
      rewrite into. unfold tail. rewrite <- roots, length_app. cbn [length].
      now rewrite <- !app_assoc.
  - assert (roots : map root (pre ++ mid ++ old :: post) =
                    map root (pre ++ mid ++ new :: post)).
    { rewrite !map_app. cbn [map]. now rewrite (slot_plug_root _ _ _ plug). }
    set (head := slot_forest_word pre ++ [slot_shape P (length pre) Y
      (map root (pre ++ mid ++ old :: post))] ++ slot_forest_word mid).
    exists (head ++ left), (right ++ slot_forest_word post).
    rewrite !slot_word_prefix, !slot_forest_app. cbn [slot_forest_word map concat].
    rewrite out, into, <- roots. unfold head.
    now rewrite <- !app_assoc.
Qed.

Definition slot_inputs (word : list slot_item) : list nat :=
  flat_map (fun item => match item with slot_input X => [X] | _ => [] end) word.

Local Lemma slot_forall_split {A} (P : A -> Prop) n xs :
  Forall P xs -> Forall P (firstn n xs) /\ Forall P (skipn n xs).
Proof. intro all. apply Forall_app. now rewrite firstn_skipn. Qed.

Lemma vertices_are_slots T :
  Forall (fun item => match item with word_vertex (Edge _) => False | _ => True end)
    (input_word T).
Proof.
  induction T as [X|P g Y Ts IH] using nested_tree_ind.
  - repeat constructor.
  - cbn [input_word]. apply Forall_app. split; [|constructor; [exact I|]].
    + apply Forall_concat. apply slot_forall_split. now apply Forall_map.
    + apply Forall_concat. apply slot_forall_split. now apply Forall_map.
Qed.

Lemma slot_inputs_exact T : slot_inputs (slot_word T) = tree_inputs T.
Proof.
  rewrite <- word_inputs_exact. unfold slot_inputs, slot_word, word_inputs.
  rewrite !flat_map_concat_map, map_map, <- !flat_map_concat_map.
  apply flat_map_congr. eapply Forall_impl; [|apply vertices_are_slots].
  intros [X|[X|P g Y Ts]]; cbn [slot_item_of]; tauto.
Qed.

Corollary slot_plug_inputs insert old new :
  slot_plug insert old new ->
  exists left right,
    tree_inputs old = left ++ root insert :: right /\
    tree_inputs new = left ++ tree_inputs insert ++ right.
Proof.
  intros [left [right [before after]]]%slot_plug_word.
  exists (slot_inputs left), (slot_inputs right).
  unfold slot_inputs in *. rewrite <- !slot_inputs_exact.
  unfold slot_inputs. rewrite before, after, !flat_map_app. split; reflexivity.
Qed.

(* A nullary insert removes the selected input, allowing the two gaps
   immediately adjacent to it to merge. A single edge is the unit. *)
Corollary slot_plug_nullary insert old new :
  slot_plug insert old new -> tree_inputs insert = [] ->
  exists left right, tree_inputs old = left ++ root insert :: right /\
    tree_inputs new = left ++ right.
Proof. intros [left [right [out into]]]%slot_plug_inputs empty.
  exists left, right. now rewrite empty in into.
Qed.

Corollary slot_plug_edge_unit X old new :
  slot_plug (Edge X) old new -> new = old.
Proof. remember (Edge X) as insert eqn:edge. induction 1; subst; cbn in *; congruence. Qed.

(* Only nontrivial local globes contribute shape factors. The positions
   count external inputs, including when a branch has no external inputs. *)
Definition slot_has_shape (item : slot_item) : bool :=
  match item with slot_shape (Glob _ (_ :: _)) _ _ _ => true | _ => false end.

Fixpoint slot_shapes_at (offset : nat) (word : list slot_item) : list (nat * slot_item) :=
  match word with
  | [] => []
  | slot_input _ :: rest => slot_shapes_at (S offset) rest
  | item :: rest => (offset, item) :: slot_shapes_at offset rest
  end.

Lemma slot_shapes_app offset left right :
  slot_shapes_at offset (left ++ right) =
  slot_shapes_at offset left ++ slot_shapes_at (offset + length (slot_inputs left)) right.
Proof.
  revert offset. induction left as [|[X|P g Y Xs] left IH]; intro offset.
  - cbn [app slot_shapes_at slot_inputs flat_map length]. now rewrite Nat.add_0_r.
  - cbn [app slot_shapes_at slot_inputs flat_map length]. now rewrite IH, Nat.add_succ_r.
  - cbn [app slot_shapes_at slot_inputs flat_map length]. now rewrite IH.
Qed.

Lemma slot_shapes_shift amount offset word :
  slot_shapes_at (amount + offset) word =
  map (fun entry => (amount + fst entry, snd entry)) (slot_shapes_at offset word).
Proof.
  revert offset. induction word as [|[X|P g Y Xs] word IH]; intro offset.
  - reflexivity.
  - cbn [slot_shapes_at]. now rewrite <- Nat.add_succ_r, IH.
  - cbn [slot_shapes_at map fst snd]. now rewrite IH.
Qed.

Local Lemma slot_shapes_annotation offset word :
  Forall (fun item => match item with word_vertex (Edge _) => False | _ => True end) word ->
  slot_shapes_at offset (map slot_item_of word) =
  map (fun entry => (fst entry, slot_item_of (word_vertex (snd entry))))
    (vertices_with_gaps offset word).
Proof.
  intro valid. revert offset.
  induction valid as [|[X|[X|P g Y Ts]] word valid all IH]; intro offset.
  - reflexivity.
  - cbn [map slot_item_of slot_shapes_at vertices_with_gaps]. apply IH.
  - contradiction.
  - cbn [map slot_item_of slot_shapes_at vertices_with_gaps fst snd]. now rewrite IH.
Qed.

Definition slot_factors word gap :=
  map snd (filter (fun entry => slot_has_shape (snd entry) && Nat.eqb (fst entry) gap)
    (slot_shapes_at 0 word)).

Theorem slot_factors_exact T gap :
  slot_factors (slot_word T) gap = map (fun V => slot_item_of (word_vertex V)) (gap_factors T gap).
Proof.
  unfold slot_factors, slot_word, gap_factors, gap_vertices.
  rewrite slot_shapes_annotation by apply vertices_are_slots.
  rewrite filter_map_swap, !map_map.
  f_equal. apply filter_ext. intros [i [X|[c Ps] g Y Ts]]; cbn; [reflexivity|].
  now destruct Ps.
Qed.

(* The first list keeps its gaps, the inserted list starts at the hole,
   and the final list starts after the inputs of the insert. *)
Theorem slot_plug_shape_positions insert old new :
  slot_plug insert old new ->
  exists left right,
    slot_word old = left ++ slot_input (root insert) :: right /\
    slot_shapes_at 0 (slot_word old) =
      slot_shapes_at 0 left ++ slot_shapes_at (S (length (slot_inputs left))) right /\
    slot_shapes_at 0 (slot_word new) =
      slot_shapes_at 0 left ++
      slot_shapes_at (length (slot_inputs left)) (slot_word insert) ++
      slot_shapes_at (length (slot_inputs left) + length (tree_inputs insert)) right.
Proof.
  intros [left [right [before after]]]%slot_plug_word.
  exists left, right. split; [assumption|]. split.
  - now rewrite before, slot_shapes_app.
  - rewrite after, !slot_shapes_app. cbn [Nat.add]. now rewrite slot_inputs_exact.
Qed.

(* Two shapes stand next to each other exactly when they carry the same
   input count. This includes shapes on either side of a nullary slot. *)
Lemma slot_neighbour_inputs left shape between :
  slot_has_shape shape = true ->
  (length (slot_inputs left) =
     length (slot_inputs (left ++ shape :: between)) <->
   slot_inputs between = []).
Proof.
  unfold slot_inputs. rewrite flat_map_app, length_app.
  destruct shape as [X|[c Ps] g Y Xs]; cbn [slot_has_shape]; [discriminate|].
  cbn [flat_map app]. intros _. split.
  - intro same. apply length_zero_iff_nil. lia.
  - intro empty. rewrite empty. cbn [length]. now rewrite Nat.add_0_r.
Qed.

Lemma slot_shapes_bounds offset word g item :
  In (g, item) (slot_shapes_at offset word) ->
  offset <= g <= offset + length (slot_inputs word).
Proof.
  revert offset. induction word as [|[X|P h Y Xs] rest IH]; intro offset.
  - contradiction.
  - cbn [slot_shapes_at slot_inputs flat_map length app].
    intro occurs. specialize (IH (S offset) occurs). unfold slot_inputs in *; lia.
  - cbn [slot_shapes_at slot_inputs flat_map length app].
    intros [same|occurs]; [injection same; lia|now apply IH].
Qed.

Definition slot_neighbouring_gaps (hole arity outer_gap inner_gap : nat) : Prop :=
  (outer_gap = hole /\ inner_gap = 0) \/
  (outer_gap = S hole /\ inner_gap = arity).

(* An outer group always lies wholly to one side of the selected input.
   When both groups have shapes, they share a gap exactly when the inner
   group touches that same side of the insert. In a nullary insert the
   two boundary gaps of the inner word coincide. *)
Theorem slot_neighbouring_gaps_exact left inner right outer_gap inner_gap outer_item inner_item :
  In (inner_gap, inner_item) (slot_shapes_at 0 inner) ->
  (In (outer_gap, outer_item) (slot_shapes_at 0 left) \/
   In (outer_gap, outer_item) (slot_shapes_at (S (length (slot_inputs left))) right)) ->
  let hole := length (slot_inputs left) in
  let arity := length (slot_inputs inner) in
  let outer_image := if outer_gap <=? hole then outer_gap else outer_gap + arity - 1 in
  outer_image = hole + inner_gap <-> slot_neighbouring_gaps hole arity outer_gap inner_gap.
Proof.
  intros inner_occurs outer_occurs hole arity outer_image.
  pose proof (slot_shapes_bounds _ _ _ _ inner_occurs) as inner_bounds.
  change (0 <= inner_gap <= arity) in inner_bounds.
  unfold outer_image, slot_neighbouring_gaps.
  destruct outer_occurs as [before|after].
  - pose proof (slot_shapes_bounds _ _ _ _ before) as outer_bounds.
    change (0 <= outer_gap <= hole) in outer_bounds.
    rewrite (proj2 (Nat.leb_le _ _) (proj2 outer_bounds)). lia.
  - pose proof (slot_shapes_bounds _ _ _ _ after) as outer_bounds.
    assert (away : (outer_gap <=? hole) = false) by (apply Nat.leb_gt; lia).
    rewrite away. lia.
Qed.

(* When the selected branch is nullary, every vertex immediately to
   its right moves one gap left. This can add fixed padding beside the
   outer source group, which stood to the left of the selected input. *)
Lemma slot_nullary_merges_adjacent insert old new :
  slot_plug insert old new -> tree_inputs insert = [] ->
  exists left right,
    slot_word old = left ++ slot_input (root insert) :: right /\
    forall item, In (S (length (slot_inputs left)), item)
      (slot_shapes_at (S (length (slot_inputs left))) right) ->
    In (length (slot_inputs left), item) (slot_shapes_at 0 (slot_word new)).
Proof.
  intros [left [right [before [_ after]]]]%slot_plug_shape_positions nullary.
  exists left, right. split; [assumption|].
  intros item old_gap. rewrite after, nullary. cbn [length]. rewrite Nat.add_0_r.
  apply in_or_app. right. apply in_or_app. right.
  rewrite <- Nat.add_1_l in old_gap. rewrite slot_shapes_shift in old_gap.
  apply in_map_iff in old_gap as ([gap shape] & same & occurs).
  cbn [fst snd Nat.add] in same. injection same as numbers items.
  replace gap with (length (slot_inputs left)) in occurs by lia. now subst shape.
Qed.

Definition slot_factors_at offset word gap :=
  map snd (filter (fun entry => slot_has_shape (snd entry) && Nat.eqb (fst entry) gap)
    (slot_shapes_at offset word)).

Lemma slot_factors_at_shift amount offset word gap :
  slot_factors_at (amount + offset) word (amount + gap) = slot_factors_at offset word gap.
Proof.
  unfold slot_factors_at. rewrite slot_shapes_shift, filter_map_swap, !map_map.
  f_equal. apply filter_ext. intros [i shape]. cbn [fst snd].
  assert (same : (amount + i =? amount + gap) = (i =? gap)).
  { destruct (Nat.eqb_spec i gap) as [->|different]; [now rewrite Nat.eqb_refl|].
    apply Nat.eqb_neq. lia. }
  now rewrite same.
Qed.

Lemma slot_factors_at_app offset left right gap :
  slot_factors_at offset (left ++ right) gap =
  slot_factors_at offset left gap ++
  slot_factors_at (offset + length (slot_inputs left)) right gap.
Proof. unfold slot_factors_at. now rewrite slot_shapes_app, filter_app, map_app. Qed.

Lemma slot_factors_at_empty offset word gap :
  gap < offset \/ offset + length (slot_inputs word) < gap ->
  slot_factors_at offset word gap = [].
Proof.
  intro away. unfold slot_factors_at.
  assert (filter
    (fun entry => slot_has_shape (snd entry) && (fst entry =? gap))
    (slot_shapes_at offset word) = []) as empty.
  { rewrite <- (filter_false (slot_shapes_at offset word)). apply filter_ext_in.
    intros [i shape] inside. cbn [fst snd].
    pose proof (slot_shapes_bounds _ _ _ _ inside) as bounds.
    rewrite (proj2 (Nat.eqb_neq i gap)) by lia. apply Bool.andb_false_r. }
  now rewrite empty.
Qed.

Definition outer_gap_image hole arity gap :=
  if gap <=? hole then gap else gap + arity - 1.

Lemma slot_factors_host_left left right X gap :
  gap <= length (slot_inputs left) ->
  slot_factors (left ++ slot_input X :: right) gap = slot_factors_at 0 left gap.
Proof.
  intro boundary. unfold slot_factors. fold (slot_factors_at 0 (left ++ slot_input X :: right) gap).
  rewrite slot_factors_at_app.
  change (slot_factors_at 0 left gap ++ slot_factors_at (S (length (slot_inputs left))) right gap = slot_factors_at 0 left gap).
  rewrite (slot_factors_at_empty (S (length (slot_inputs left))) right gap) by (left; lia). now rewrite app_nil_r.
Qed.

Lemma slot_factors_host_right left right X gap :
  length (slot_inputs left) < gap ->
  slot_factors (left ++ slot_input X :: right) gap =
    slot_factors_at (S (length (slot_inputs left))) right gap.
Proof.
  intro boundary. unfold slot_factors. fold (slot_factors_at 0 (left ++ slot_input X :: right) gap).
  rewrite slot_factors_at_app.
  change (slot_factors_at 0 left gap ++ slot_factors_at (S (length (slot_inputs left))) right gap = slot_factors_at (S (length (slot_inputs left))) right gap).
  rewrite (slot_factors_at_empty 0 left gap) by (right; simpl; lia). reflexivity.
Qed.

Lemma slot_factors_host_right_shift left right inner gap :
  length (slot_inputs left) < gap ->
  slot_factors_at (length (slot_inputs left) + length (slot_inputs inner)) right
    (outer_gap_image (length (slot_inputs left)) (length (slot_inputs inner)) gap) =
  slot_factors_at (S (length (slot_inputs left))) right gap.
Proof.
  intro boundary. unfold outer_gap_image. rewrite (proj2 (Nat.leb_gt _ _) boundary).
  set (h := length (slot_inputs left)) in *. set (a := length (slot_inputs inner)).
  pose proof (slot_factors_at_shift (h+a) 0 right (gap-S h)) as shifted.
  pose proof (slot_factors_at_shift (S h) 0 right (gap-S h)) as original.
  rewrite !Nat.add_0_r in shifted, original.
  replace (gap+a-1) with (h+a+(gap-S h)) by lia.
  rewrite shifted, <- original. replace (S h + (gap - S h)) with gap by lia. reflexivity.
Qed.

Lemma slot_factors_composite left inner right gap :
  slot_factors (left ++ inner ++ right) gap =
    slot_factors_at 0 left gap ++
    slot_factors_at (length (slot_inputs left)) inner gap ++
    slot_factors_at (length (slot_inputs left) + length (slot_inputs inner)) right gap.
Proof.
  unfold slot_factors. fold (slot_factors_at 0 (left ++ inner ++ right) gap).
  now rewrite !slot_factors_at_app.
Qed.

Lemma slot_insert_factors_shift left inner gap :
  slot_factors_at (length (slot_inputs left)) inner (length (slot_inputs left) + gap) =
  slot_factors inner gap.
Proof.
  pose proof (slot_factors_at_shift (length (slot_inputs left)) 0 inner gap) as same.
  now rewrite Nat.add_0_r in same.
Qed.

Theorem slot_outer_factors_in_composite insert old new left right og :
  slot_word old = left ++ slot_input (root insert) :: right ->
  slot_word new = left ++ slot_word insert ++ right ->
  let ng := outer_gap_image (length (slot_inputs left)) (length (tree_inputs insert)) og in
  {prefix : list slot_item & {suffix : list slot_item |
    slot_factors (slot_word new) ng =
      prefix ++ slot_factors (slot_word old) og ++ suffix}}.
Proof.
  intros old_word new_word ng. unfold ng.
  rewrite new_word, old_word, slot_factors_composite, <- slot_inputs_exact.
  destruct (og <=? length (slot_inputs left)) eqn:side.
  - apply Nat.leb_le in side. rewrite slot_factors_host_left by assumption.
    unfold outer_gap_image. rewrite (proj2 (Nat.leb_le _ _) side).
    eexists [], _. reflexivity.
  - apply Nat.leb_gt in side. rewrite slot_factors_host_right by assumption.
    rewrite slot_factors_host_right_shift by assumption.
    set (g := outer_gap_image (length (slot_inputs left)) (length (slot_inputs (slot_word insert))) og).
    exists (slot_factors_at 0 left g ++ slot_factors_at (length (slot_inputs left)) (slot_word insert) g), [].
    now rewrite app_nil_r, <- app_assoc.
Qed.

Theorem slot_inner_factors_in_composite insert old new left right ig :
  slot_word old = left ++ slot_input (root insert) :: right ->
  slot_word new = left ++ slot_word insert ++ right ->
  {prefix : list slot_item & {suffix : list slot_item |
    slot_factors (slot_word new) (length (slot_inputs left) + ig) =
      prefix ++ slot_factors (slot_word insert) ig ++ suffix}}.
Proof.
  intros _ new_word.
  rewrite new_word, slot_factors_composite, slot_insert_factors_shift.
  now eexists _, _.
Qed.

Theorem slot_neighbour_factors_in_composite insert old new left right og ig :
  slot_word old = left ++ slot_input (root insert) :: right ->
  slot_word new = left ++ slot_word insert ++ right ->
  slot_neighbouring_gaps (length (slot_inputs left)) (length (tree_inputs insert)) og ig ->
  let ng := length (slot_inputs left) + ig in
  (og = length (slot_inputs left) /\ exists suffix,
    slot_factors (slot_word new) ng =
      slot_factors (slot_word old) og ++ slot_factors (slot_word insert) ig ++ suffix) \/
  (og = S (length (slot_inputs left)) /\ exists prefix,
    slot_factors (slot_word new) ng =
      prefix ++ slot_factors (slot_word insert) ig ++ slot_factors (slot_word old) og).
Proof.
  intros old_word new_word neighbouring ng. unfold ng.
  rewrite new_word, old_word, slot_factors_composite, slot_insert_factors_shift.
  destruct neighbouring as [[-> ->]|[-> ->]].
  - left. split; [reflexivity|]. rewrite Nat.add_0_r.
    rewrite slot_factors_host_left by lia. now eexists.
  - right. split; [reflexivity|]. rewrite slot_factors_host_right by lia.
    rewrite <- slot_inputs_exact.
    pose proof (slot_factors_host_right_shift left right (slot_word insert)
      (S (length (slot_inputs left))) ltac:(lia)) as shifted.
    unfold outer_gap_image in shifted.
    rewrite (proj2 (Nat.leb_gt _ _) (Nat.lt_succ_diag_r _)) in shifted.
    replace (S (length (slot_inputs left)) + length (slot_inputs (slot_word insert)) - 1)
      with (length (slot_inputs left) + length (slot_inputs (slot_word insert))) in shifted by lia.
    rewrite shifted. now eexists.
Qed.

Definition slot_factors_left_neighbour_suffix insert old new left right
    (old_word : slot_word old = left ++ slot_input (root insert) :: right)
    (new_word : slot_word new = left ++ slot_word insert ++ right) :
    {suffix : list slot_item |
       slot_factors (slot_word new) (length (slot_inputs left)) =
       slot_factors (slot_word old) (length (slot_inputs left)) ++
       slot_factors (slot_word insert) 0 ++ suffix}.
Proof.
  rewrite new_word, old_word, slot_factors_composite, slot_factors_host_left by lia.
  pose proof (slot_insert_factors_shift left (slot_word insert) 0) as shifted.
  rewrite Nat.add_0_r in shifted. rewrite shifted. now eexists.
Defined.

Definition slot_factors_right_neighbour_prefix insert old new left right
    (old_word : slot_word old = left ++ slot_input (root insert) :: right)
    (new_word : slot_word new = left ++ slot_word insert ++ right) :
    {prefix : list slot_item |
       slot_factors (slot_word new) (length (slot_inputs left) + length (tree_inputs insert)) =
       prefix ++ slot_factors (slot_word insert) (length (tree_inputs insert)) ++
       slot_factors (slot_word old) (S (length (slot_inputs left)))}.
Proof.
  rewrite new_word, old_word, slot_factors_composite, slot_insert_factors_shift.
  rewrite slot_factors_host_right by lia.
  rewrite <- slot_inputs_exact.
  pose proof (slot_factors_host_right_shift left right (slot_word insert)
    (S (length (slot_inputs left))) ltac:(lia)) as shifted.
  unfold outer_gap_image in shifted.
  rewrite (proj2 (Nat.leb_gt _ _) (Nat.lt_succ_diag_r _)) in shifted.
  replace (S (length (slot_inputs left)) + length (slot_inputs (slot_word insert)) - 1)
    with (length (slot_inputs left) + length (slot_inputs (slot_word insert))) in shifted by lia.
  rewrite shifted. now eexists.
Defined.
