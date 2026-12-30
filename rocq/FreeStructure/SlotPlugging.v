From Stdlib Require Import Arith.PeanoNat Lists.List Lia.
From CaTTExp.Kernel Require Import Coherence.
From CaTTExp.FreeStructure Require Import PlanarPieces SlotGeometry SlotLabels.
Import ListNotations.

Record slot_context insert old new := {
  slot_context_plug : slot_plug insert old new;
  slot_context_left : list slot_item;
  slot_context_right : list slot_item;
  slot_context_old_word : slot_word old =
    slot_context_left ++ slot_input (root insert) :: slot_context_right;
  slot_context_new_word : slot_word new =
    slot_context_left ++ slot_word insert ++ slot_context_right;
}.

Arguments slot_context_plug {insert old new} _.
Arguments slot_context_left {insert old new} _.
Arguments slot_context_right {insert old new} _.
Arguments slot_context_old_word {insert old new} _.
Arguments slot_context_new_word {insert old new} _.

Definition outer_image {insert old new} (slot : slot_context insert old new) og :=
  outer_gap_image (length (slot_inputs (slot_context_left slot))) (length (tree_inputs insert)) og.

Definition inner_image {insert old new} (slot : slot_context insert old new) ig :=
  length (slot_inputs (slot_context_left slot)) + ig.

Local Lemma slot_descriptor_factors T g :
  map vertex_slot_descriptor (gap_factors T g) = slot_factors (slot_word T) g.
Proof. symmetry. apply slot_factors_exact. Qed.

Definition outer_vertex_layout insert old new (slot : slot_context insert old new) og :
    vertex_slot_layout (gap_factors old og) (gap_factors new (outer_image slot og)).
Proof.
  destruct (slot_outer_factors_in_composite insert old new _ _ og
    (slot_context_old_word slot) (slot_context_new_word slot)) as [prefix [suffix exact_order]].
  apply (vertex_slot_layout_block _ _ prefix suffix).
  now rewrite !slot_descriptor_factors.
Defined.

Definition inner_vertex_layout insert old new (slot : slot_context insert old new) ig :
    vertex_slot_layout (gap_factors insert ig) (gap_factors new (inner_image slot ig)).
Proof.
  destruct (slot_inner_factors_in_composite insert old new _ _ ig
    (slot_context_old_word slot) (slot_context_new_word slot)) as [prefix [suffix exact_order]].
  apply (vertex_slot_layout_block _ _ prefix suffix).
  now rewrite !slot_descriptor_factors.
Defined.

Definition left_neighbour_vertex_layout insert old new (slot : slot_context insert old new) :
    let h := length (slot_inputs (slot_context_left slot)) in
    vertex_slot_layout (gap_factors old h ++ gap_factors insert 0) (gap_factors new h).
Proof.
  intro h.
  destruct (slot_factors_left_neighbour_suffix insert old new _ _
    (slot_context_old_word slot) (slot_context_new_word slot)) as [suffix exact_order].
  apply (vertex_slot_layout_block _ _ [] suffix).
  rewrite map_app, !slot_descriptor_factors. cbn [app]. now rewrite <- app_assoc.
Defined.

Definition right_neighbour_vertex_layout insert old new (slot : slot_context insert old new) :
    let h := length (slot_inputs (slot_context_left slot)) in
    let a := length (tree_inputs insert) in
    vertex_slot_layout (gap_factors insert a ++ gap_factors old (S h)) (gap_factors new (h + a)).
Proof.
  intros h a.
  destruct (slot_factors_right_neighbour_prefix insert old new _ _
    (slot_context_old_word slot) (slot_context_new_word slot)) as [prefix exact_order].
  apply (vertex_slot_layout_block _ _ prefix []).
  rewrite map_app, !slot_descriptor_factors. now rewrite app_nil_r.
Defined.

Definition slot_plug_outer D insert old new ityped otyped ntyped
    (slot : slot_context insert old new) ig og ib ob nb n
    (x : piece_cells D old otyped og ob n) (y : piece_cells D insert ityped ig ib 0)
    outer_distinct inner_distinct distinct :
    piece_cells D new ntyped (outer_image slot og) nb n :=
  plug_piece_outer_cell D insert old new ityped otyped ntyped ig og _ ib ob nb n x y
    (slot_context_plug slot) outer_distinct inner_distinct distinct
    (outer_vertex_layout insert old new slot og).

Definition slot_plug_inner D insert old new ityped otyped ntyped
    (slot : slot_context insert old new) ig og ib ob nb n
    (x : piece_cells D old otyped og ob 0) (y : piece_cells D insert ityped ig ib n)
    outer_distinct inner_distinct distinct :
    piece_cells D new ntyped (inner_image slot ig) nb n :=
  plug_piece_inner_cell D insert old new ityped otyped ntyped ig og _ ib ob nb n x y
    (slot_context_plug slot) outer_distinct inner_distinct distinct
    (inner_vertex_layout insert old new slot ig).

Definition slot_plug_left_neighbour D insert old new ityped otyped ntyped
    (slot : slot_context insert old new) ib ob nb n m :
    let h := length (slot_inputs (slot_context_left slot)) in
    piece_cells D old otyped h ob n -> piece_cells D insert ityped 0 ib m ->
    NoDup (tree_vars old) -> NoDup (tree_vars insert) -> NoDup (tree_vars new) ->
    piece_cells D new ntyped h nb (n + m) :=
  let h := length (slot_inputs (slot_context_left slot)) in
  fun x y outer_distinct inner_distinct distinct =>
  plug_piece_by_vertex_layout D insert old new ityped otyped ntyped 0 h h ib ob nb n m x y
    (slot_context_plug slot) outer_distinct inner_distinct distinct
    (left_neighbour_vertex_layout insert old new slot).

Definition slot_plug_right_neighbour D insert old new ityped otyped ntyped
    (slot : slot_context insert old new) ib ob nb n m :
    let h := length (slot_inputs (slot_context_left slot)) in
    let a := length (tree_inputs insert) in
    piece_cells D old otyped (S h) ob n -> piece_cells D insert ityped a ib m ->
    NoDup (tree_vars old) -> NoDup (tree_vars insert) -> NoDup (tree_vars new) ->
    piece_cells D new ntyped (h + a) nb (m + n) :=
  let h := length (slot_inputs (slot_context_left slot)) in
  let a := length (tree_inputs insert) in
  fun x y outer_distinct inner_distinct distinct =>
  plug_piece_by_reversed_vertex_layout D insert old new ityped otyped ntyped a (S h) (h+a) ib ob nb n m x y
    (slot_context_plug slot) outer_distinct inner_distinct distinct
    (right_neighbour_vertex_layout insert old new slot).

Fixpoint find_slot_input X (word : list slot_item) :
    option (list slot_item * list slot_item) :=
  match word with
  | [] => None
  | item :: rest =>
    let tail := fun '(pre, post) => (item :: pre, post) in
    match item with
    | slot_input Y => if Nat.eqb X Y then Some ([], rest)
                      else option_map tail (find_slot_input X rest)
    | slot_shape _ _ _ _ => option_map tail (find_slot_input X rest)
    end
  end.

Lemma find_slot_input_exact X left right :
  ~ In X (slot_inputs left) ->
  find_slot_input X (left ++ slot_input X :: right) = Some (left, right).
Proof.
  induction left as [|[Y|P g Y ins] left IH]; intro fresh.
  - cbn [app find_slot_input]. now rewrite Nat.eqb_refl.
  - assert (different : Nat.eqb X Y = false).
    { apply Nat.eqb_neq. intros ->. apply fresh. now left. }
    cbn [app find_slot_input]. rewrite different, IH.
    + reflexivity.
    + intro inside. apply fresh. now right.
  - cbn [app find_slot_input]. now rewrite IH.
Qed.

Lemma tree_inputs_remainder T :
  exists rest, Permutation (tree_vars T) (tree_inputs T ++ rest).
Proof.
  induction T as [X|P g Y Ts IH] using nested_tree_ind.
  - exists []. reflexivity.
  - assert (forest : exists rest, Permutation (flat_map tree_vars Ts) (flat_map tree_inputs Ts ++ rest)).
    { induction IH as [|T Ts [head head_order] _ [tail tail_order]].
      - exists []. reflexivity.
      - exists (head ++ tail). cbn [flat_map].
        etransitivity; [exact (Permutation_app head_order tail_order)|].
        rewrite <- !app_assoc. apply Permutation_app_head, Permutation_app_swap_app. }
    destruct forest as [rest order].
    exists ((Y :: globe_vars P) ++ rest).
    change (Permutation ((Y :: globe_vars P) ++ flat_map tree_vars Ts)
      (flat_map tree_inputs Ts ++ (Y :: globe_vars P) ++ rest)).
    etransitivity; [exact (Permutation_app_head (Y :: globe_vars P) order)|].
    apply Permutation_app_swap_app.
Qed.

Definition slot_context_of_plug insert old new
    (plug : slot_plug insert old new) (distinct : NoDup (tree_vars old)) :
    slot_context insert old new.
Proof.
  assert (reported : exists left right,
    find_slot_input (root insert) (slot_word old) = Some (left, right) /\
    slot_word old = left ++ slot_input (root insert) :: right /\
    slot_word new = left ++ slot_word insert ++ right).
  { destruct (slot_plug_word insert old new plug) as (left & right & old_word & new_word).
    exists left, right. split; [|now split]. rewrite old_word. apply find_slot_input_exact.
    destruct (tree_inputs_remainder old) as [discarded order].
    pose proof (NoDup_app_remove_r _ discarded (Permutation_NoDup order distinct)) as inputs.
    rewrite <- slot_inputs_exact, old_word in inputs.
    unfold slot_inputs in inputs. rewrite flat_map_app in inputs. cbn [flat_map app] in inputs.
    intro inside. exact (NoDup_remove_2 (slot_inputs left) (slot_inputs right) (root insert)
      inputs (in_or_app _ _ _ (or_introl inside))). }
  destruct (find_slot_input (root insert) (slot_word old)) as [[left right]|].
  - refine {| slot_context_plug := plug; slot_context_left := left; slot_context_right := right |}.
    all: destruct reported as (l & r & eq & old_word & new_word); inversion eq; subst; assumption.
  - exfalso. destruct reported as (? & ? & impossible & _). discriminate.
Defined.

Lemma slot_context_input_lengths insert old new (slot : slot_context insert old new) :
  let left := length (slot_inputs (slot_context_left slot)) in
  let right := length (slot_inputs (slot_context_right slot)) in
  length (tree_inputs old) = left + S right /\
  length (tree_inputs new) = left + length (tree_inputs insert) + right.
Proof.
  intros left right. unfold left, right.
  assert (inputs_app : forall x y, slot_inputs (x ++ y) = slot_inputs x ++ slot_inputs y)
    by (intros; apply flat_map_app).
  rewrite <- (slot_inputs_exact old), <- (slot_inputs_exact new).
  rewrite (slot_context_old_word slot), (slot_context_new_word slot), !inputs_app.
  rewrite slot_inputs_exact. cbn [slot_inputs flat_map app]. fold slot_inputs.
  rewrite !length_app. cbn [length].
  change (left + S right = left + S right /\
    left + (length (tree_inputs insert) + right) = left + length (tree_inputs insert) + right).
  lia.
Qed.

Lemma outer_image_bound insert old new (slot : slot_context insert old new) og :
  og <= length (tree_inputs old) -> outer_image slot og <= length (tree_inputs new).
Proof.
  intro bound. destruct (slot_context_input_lengths insert old new slot) as [outer combined].
  unfold outer_image, outer_gap_image.
  destruct (og <=? length (slot_inputs (slot_context_left slot))) eqn:before.
  - apply Nat.leb_le in before. lia.
  - apply Nat.leb_gt in before. lia.
Qed.

Lemma inner_image_bound insert old new (slot : slot_context insert old new) ig :
  ig <= length (tree_inputs insert) -> inner_image slot ig <= length (tree_inputs new).
Proof.
  intro bound. destruct (slot_context_input_lengths insert old new slot) as [_ combined].
  unfold inner_image. lia.
Qed.

Definition slot_neighbour_dimension insert old new (slot : slot_context insert old new) og n m :=
  if og <=? length (slot_inputs (slot_context_left slot)) then n + m else m + n.

Definition slot_plug_neighbours D insert old new ityped otyped ntyped
    (slot : slot_context insert old new) ig og ib ob n m
    (x : piece_cells D old otyped og ob n) (y : piece_cells D insert ityped ig ib m)
    (neighbours : slot_neighbouring_gaps (length (slot_inputs (slot_context_left slot)))
       (length (tree_inputs insert)) og ig)
    (outer_distinct : NoDup (tree_vars old)) (inner_distinct : NoDup (tree_vars insert))
    (distinct : NoDup (tree_vars new)) :
    piece_cells D new ntyped (inner_image slot ig) (inner_image_bound _ _ _ slot ig ib)
      (slot_neighbour_dimension _ _ _ slot og n m).
Proof.
  unfold slot_neighbour_dimension.
  destruct (og <=? length (slot_inputs (slot_context_left slot))) eqn:side.
  - apply Nat.leb_le in side.
    assert (ends : og = length (slot_inputs (slot_context_left slot)) /\ ig = 0)
      by (unfold slot_neighbouring_gaps in neighbours; lia).
    destruct ends as [-> ->].
    unfold piece_cells, inner_image. rewrite Nat.add_0_r.
    pose proof (inner_image_bound insert old new slot 0 ib) as bound.
    unfold inner_image in bound. rewrite Nat.add_0_r in bound.
    exact (slot_plug_left_neighbour D insert old new ityped otyped ntyped slot ib ob bound n m
      x y outer_distinct inner_distinct distinct).
  - apply Nat.leb_gt in side.
    assert (ends : og = S (length (slot_inputs (slot_context_left slot))) /\ ig = length (tree_inputs insert))
      by (unfold slot_neighbouring_gaps in neighbours; lia).
    destruct ends as [-> ->].
    exact (slot_plug_right_neighbour D insert old new ityped otyped ntyped slot ib ob
      (inner_image_bound _ _ _ slot _ ib) n m x y outer_distinct inner_distinct distinct).
Defined.
