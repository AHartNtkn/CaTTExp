(* Comparing geometric slot plugging and the kernel graft on labelled trees. *)
From Stdlib Require Import Arith.PeanoNat Lists.List Sorting.Permutation.
From CaTTExp.Kernel Require Import Coherence.
From CaTTExp.FreeStructure Require Import DirectedComplex Nu BasisTransport TensorTables PlanarPieces SlotGeometry SlotLabels SlotAtomLabels PlanarMaps.
From CaTTExp.Facts Require Import GraftBoundary GeneratorWord GeneratorGapUniqueness PieceGapLabels
  PlanarMapValues PlanarPlugImage.
Import ListNotations.

Local Lemma graft_relabel_forest_right label Ts :
  (forall T, In T Ts -> forall tail,
    graft (relabel label T) (map GE (tree_inputs T) ++ tail) = (relabel label T, tail)) ->
  forall tail, graft_forest (map (relabel label) Ts) (map GE (flat_map tree_inputs Ts) ++ tail) =
    (map (relabel label) Ts, tail).
Proof.
  induction Ts as [|T Ts IH]; intros preserve tail; [reflexivity|].
  cbn [map flat_map graft_forest]. rewrite map_app, <- app_assoc.
  rewrite (preserve T ltac:(now left)).
  rewrite IH; [reflexivity|intros R occurs; apply preserve; now right].
Qed.

Local Lemma graft_relabel_identity label T tail :
  graft (relabel label T) (map GE (tree_inputs T) ++ tail) = (relabel label T, tail).
Proof.
  revert tail. induction T as [X|P g Y Ts IH] using nested_tree_ind; intro tail.
  - reflexivity.
  - change ((let '(children, rest) := graft_forest (map (relabel label) Ts)
      (map GE (flat_map tree_inputs Ts) ++ tail) in (GN (label Y) children, rest)) =
      (GN (label Y) (map (relabel label) Ts), tail)).
    rewrite graft_relabel_forest_right; [reflexivity|].
    exact (proj1 (Forall_forall _ _) IH).
Qed.

Local Lemma graft_relabel_forest label Ts tail :
  graft_forest (map (relabel label) Ts) (map GE (flat_map tree_inputs Ts) ++ tail) =
    (map (relabel label) Ts, tail).
Proof. apply graft_relabel_forest_right. intros. apply graft_relabel_identity. Qed.

Local Lemma graft_relabel_vertex label insert Y pre old new post left right :
  (forall tail, graft (relabel label old) (map GE left ++ relabel label insert :: map GE right ++ tail) =
      (relabel label new, tail)) ->
  forall tail,
    graft (GN (label Y) (map (relabel label) (pre ++ old :: post)))
      (map GE (flat_map tree_inputs pre ++ left) ++ relabel label insert ::
        map GE (right ++ flat_map tree_inputs post) ++ tail) =
      (GN (label Y) (map (relabel label) (pre ++ new :: post)), tail).
Proof.
  intros at_child tail. rewrite !map_app. cbn [map].
  change ((let '(children, rest) := graft_forest (map (relabel label) pre ++
      relabel label old :: map (relabel label) post)
      ((map GE (flat_map tree_inputs pre) ++ map GE left) ++
        relabel label insert :: (map GE right ++ map GE (flat_map tree_inputs post)) ++ tail)
      in (GN (label Y) children, rest)) =
      (GN (label Y) (map (relabel label) pre ++ relabel label new :: map (relabel label) post), tail)).
  rewrite graft_forest_app, <- !app_assoc, graft_relabel_forest.
  cbn [graft_forest]. rewrite at_child, graft_relabel_forest. reflexivity.
Qed.

Theorem slot_plug_relabel insert old new :
  slot_plug insert old new -> exists left right,
  tree_inputs old = left ++ root insert :: right /\
  tree_inputs new = left ++ tree_inputs insert ++ right /\
  forall label tail,
    graft (relabel label old) (map GE left ++ relabel label insert :: map GE right ++ tail) =
      (relabel label new, tail).
Proof.
  induction 1 as [|P Y pre old new mid post plugged IH|P Y pre mid old new post plugged IH].
  - exists [], []. repeat split; try reflexivity; now rewrite app_nil_r.
  - destruct IH as (left & right & old_inputs & new_inputs & at_child).
    exists (flat_map tree_inputs pre ++ left), (right ++ flat_map tree_inputs (mid ++ post)).
    split.
    + cbn [tree_inputs]. rewrite flat_map_app. cbn [flat_map]. rewrite old_inputs.
      now rewrite <- !app_assoc.
    + split.
      * cbn [tree_inputs]. rewrite flat_map_app. cbn [flat_map]. rewrite new_inputs.
        now rewrite <- !app_assoc.
      * intros label tail. apply graft_relabel_vertex, at_child.
  - destruct IH as (left & right & old_inputs & new_inputs & at_child).
    exists (flat_map tree_inputs (pre ++ mid) ++ left), (right ++ flat_map tree_inputs post).
    rewrite app_assoc. split.
    + cbn [tree_inputs]. rewrite flat_map_app. cbn [flat_map]. rewrite old_inputs.
      now rewrite <- !app_assoc.
    + split.
      * cbn [tree_inputs]. rewrite !flat_map_app. cbn [flat_map]. rewrite new_inputs.
        now rewrite <- !app_assoc.
      * intros label tail. rewrite app_assoc. apply graft_relabel_vertex, at_child.
Qed.

Definition piece_kernel_row D T typed g bound n (x : piece_cells D T typed g bound n) i side :=
  piece_basis_chain D T typed g (fst x) (proj1_sig (snd x) i side).

Local Lemma combine_snd_exact {A B : Type} (vs : list A) (values : list B) :
  length vs = length values -> map snd (combine vs values) = values.
Proof.
  revert values. induction vs as [|a vs IH]; intros [|b bs] count; try discriminate;
    [reflexivity|]. cbn. f_equal. apply IH. now injection count.
Qed.

Theorem piece_point_kernel_label D T typed g bound (x : piece_cells D T typed g bound 0) :
  NoDup (tree_vars T) ->
  piece_kernel_row D T typed g bound 0 x 0 false =
    [relabel (piece_labels_at_root D T typed g bound x) T].
Proof.
  intro distinct.
  destruct (piece_zero_cell_basis D T typed g bound x) as (a & degree & top).
  set (labels := piece_labels_at_root D T typed g bound x).
  assert (typed_labels : zero_vertex_labels D T labels) by now apply piece_labels_at_root_zero.
  assert (realized : realizes_piece_labels D T typed g labels (fst x) a).
  { unfold realizes_piece_labels. split.
    - symmetry. now apply piece_point_fixed_labels_read.
    - pose proof (piece_point_labels_read D T typed g bound x distinct) as read.
      unfold piece_point_labels in read. rewrite top, !map_app in read.
      rewrite !combine_snd_exact in read.
      +
        rewrite (piece_point_fixed_labels_read D T typed g bound x distinct) in read.
        symmetry. now apply app_inv_head in read.
      + symmetry. exact (SlotAtomLabels.forall2_same_length _ _ _
          (zero_tensor_names_spec D _ _ a degree)).
      + symmetry. exact (SlotAtomLabels.forall2_same_length _ _ _
          (SlotLabels.fixed_basis_names_spec D _ _ (fst x))). }
  unfold piece_kernel_row. rewrite top. cbn [piece_basis_chain map]. f_equal.
  eapply generator_realization_unique_generator.
  - now apply piece_basis_generator_spec.
  - exists labels. split.
    + exact (proj1 (proj1 (zero_vertex_labels_iff D T labels) typed_labels)).
    + split; [now apply PlanarMapValues.zero_assignment_fits|now split].
Qed.

Local Lemma fixed_labels_read D vs typed labels selected :
  PieceGapLabels.fixed_basis_names D vs typed (fixed_basis_from_labels D vs typed labels selected) =
  map (fun V => labels (root V)) vs.
Proof.
  revert typed selected.
  induction vs as [|V vs IH]; intros typed selected; [reflexivity|].
  cbn [PieceGapLabels.fixed_basis_names fixed_basis_from_labels map fst snd proj1_sig].
  rewrite IH. destruct V; [exact (False_rect _ (Forall_inv typed))|].
  destruct (Forall_inv selected). reflexivity.
Qed.

Theorem piece_point_from_labels_kernel D T typed g bound labels active fixed :
  NoDup (tree_vars T) -> zero_vertex_labels D T labels ->
  piece_kernel_row D T typed g bound 0 (piece_point_from_labels D T typed g bound labels active fixed)
    0 false = [relabel labels T].
Proof.
  intros distinct valid.
  unfold piece_kernel_row, piece_point_from_labels. rewrite piece_zero_cell_top. cbn [piece_basis_chain map fst].
  f_equal. eapply generator_realization_unique_generator.
  - now apply piece_basis_generator_spec.
  - exists labels. split.
    + exact (proj1 (proj1 (zero_vertex_labels_iff D T labels) valid)).
    + split; [now apply PlanarMapValues.zero_assignment_fits|].
      split; [|reflexivity].
      unfold realizes_piece_labels, piece_component_from_labels, piece_basis_names.
      split.
      * cbn [piece_zero_cell fst]. apply fixed_labels_read.
      * apply SlotAtomLabels.zero_tensor_labels_read.
Qed.

Lemma plug_labels_read_insert insert old_label inner_label V :
  In V (tree_vertices insert) ->
  plug_word_labels (slot_word insert) old_label inner_label (root V) = inner_label (root V).
Proof.
  intro occurs. unfold plug_word_labels.
  assert (present : In (root V) (slot_roots (slot_word insert))).
  { apply (Permutation_in _ (Permutation_sym (slot_roots_exact insert))), in_map, occurs. }
  assert (tested : existsb (Nat.eqb (root V)) (slot_roots (slot_word insert)) = true).
  { apply existsb_exists. exists (root V). now rewrite Nat.eqb_refl. }
  now rewrite tested.
Qed.

Lemma plug_labels_read_host insert old new old_label inner_label V :
  slot_plug insert old new -> NoDup (tree_vars new) -> In V (tree_vertices old) ->
  plug_word_labels (slot_word insert) old_label inner_label (root V) = old_label (root V).
Proof.
  intros plugged distinct occurs.
  destruct (slot_plug_word insert old new plugged) as (left & right & before & after).
  assert (outside : In (root V) (slot_roots left ++ slot_roots right)).
  { pose proof (Permutation_in _ (Permutation_sym (slot_roots_exact old))
      (in_map root _ _ occurs)) as present.
    rewrite before, slot_roots_app in present. exact present. }
  assert (separate : NoDup ((slot_roots left ++ slot_roots right) ++ slot_roots (slot_word insert))).
  { pose proof (slot_roots_nodup new distinct) as all.
    rewrite after, !slot_roots_app in all.
    rewrite <- app_assoc. eapply Permutation_NoDup; [|exact all].
    apply Permutation_app_head, Permutation_app_comm. }
  unfold plug_word_labels.
  destruct (existsb (Nat.eqb (root V)) (slot_roots (slot_word insert))) eqn:found; [|reflexivity].
  apply existsb_exists in found as (Y & present & eqb). apply Nat.eqb_eq in eqb. subst Y.
  exfalso. exact (SlotLabels.slot_roots_disjoint _ _ _ separate outside present).
Qed.

Theorem plug_piece_points_kernel insert old new D ityped otyped ntyped ig og ng ib ob nb
    (x : piece_cells D old otyped og ob 0) (y : piece_cells D insert ityped ig ib 0)
    (plug : slot_plug insert old new) outer_distinct inner_distinct distinct :
  exists left right,
    tree_inputs old = left ++ root insert :: right /\
    tree_inputs new = left ++ tree_inputs insert ++ right /\
    piece_kernel_row D new ntyped ng nb 0
      (plug_piece_points D insert old new ityped otyped ntyped ig og ng ib ob nb x y
        plug outer_distinct inner_distinct distinct) 0 false =
    graft_slot_rows left right (piece_kernel_row D old otyped og ob 0 x 0 false)
      (piece_kernel_row D insert ityped ig ib 0 y 0 false).
Proof.
  destruct (slot_plug_relabel insert old new plug) as (left & right & old_inputs & new_inputs & graft).
  exists left, right. split; [exact old_inputs|]. split; [exact new_inputs|].
  rewrite (piece_point_kernel_label D old otyped og ob x outer_distinct),
    (piece_point_kernel_label D insert ityped ig ib y inner_distinct).
  unfold plug_piece_points, plug_points_from_labels. cbv zeta.
  rewrite piece_point_from_labels_kernel by
    (try assumption; apply (plug_planar_labels_zero D insert old new); try assumption;
      now apply piece_labels_at_root_zero).
  set (outer := piece_labels_at_root D old otyped og ob x).
  set (inner := piece_labels_at_root D insert ityped ig ib y).
  set (labels := plug_word_labels (slot_word insert) outer inner).
  assert (host : relabel labels old = relabel outer old).
  { apply relabel_agrees. intros V present. now apply (plug_labels_read_host insert old new). }
  assert (argument : relabel labels insert = relabel inner insert).
  { apply relabel_agrees. intros V present. now apply plug_labels_read_insert. }
  rewrite <- host, <- argument.
  cbn [graft_slot_rows flat_map map]. unfold graft_one_slot.
  specialize (graft labels []). rewrite app_nil_r in graft. now rewrite graft.
Qed.

Local Lemma tree_inputs_permutation T :
  exists rest, Permutation (tree_vars T) (tree_inputs T ++ rest).
Proof.
  induction T as [X|P g Y Ts IH] using nested_tree_ind.
  - exists []. reflexivity.
  - assert (children : exists rest, Permutation (flat_map tree_vars Ts)
      (flat_map tree_inputs Ts ++ rest)).
    { induction IH as [|R Rs (rest & same) _ (tail & tail_same)].
      - exists []. reflexivity.
      - exists (rest ++ tail). cbn [flat_map].
        etransitivity; [apply Permutation_app; eassumption|].
        rewrite <- !app_assoc. apply Permutation_app_head.
        symmetry. apply Permutation_app_swap_app. }
    destruct children as (rest & same).
    exists (Y :: globe_vars P ++ rest). cbn [tree_vars tree_inputs].
    change (Permutation ((Y :: globe_vars P) ++ flat_map tree_vars Ts)
      (flat_map tree_inputs Ts ++ (Y :: globe_vars P) ++ rest)).
    transitivity ((Y :: globe_vars P) ++ (flat_map tree_inputs Ts ++ rest)).
    + apply Permutation_app_head. exact same.
    + apply Permutation_app_swap_app.
Qed.

Theorem tree_inputs_nodup T :
  NoDup (tree_vars T) -> NoDup (tree_inputs T).
Proof.
  intros distinct. destruct (tree_inputs_permutation T) as (rest & order).
  apply (NoDup_app_remove_r _ rest), (Permutation_NoDup order distinct).
Qed.

Lemma unique_named_slot_split (X : nat) left right left' right' :
  NoDup (left ++ X :: right) ->
  left ++ X :: right = left' ++ X :: right' ->
  left = left' /\ right = right'.
Proof.
  revert left' right'. induction left as [|Y left IH]; intros [|Z left'] right' distinct same;
    cbn [app] in *.
  - injection same as ->. now split.
  - injection same as <- same.
    inversion distinct as [|? ? absent tail]. exfalso. apply absent.
    rewrite same. apply in_or_app. now right; left.
  - injection same as -> same.
    inversion distinct as [|? ? absent tail]. exfalso. apply absent.
    apply in_or_app. now right; left.
  - injection same as -> same. inversion distinct as [|? ? ? tail].
    destruct (IH left' right' tail same) as [-> ->]. now split.
Qed.

Theorem plug_piece_points_kernel_at_slot insert old new D ityped otyped ntyped ig og ng ib ob nb
    (x : piece_cells D old otyped og ob 0) (y : piece_cells D insert ityped ig ib 0)
    (plug : slot_plug insert old new) outer_distinct inner_distinct distinct left right :
  tree_inputs old = left ++ root insert :: right ->
  piece_kernel_row D new ntyped ng nb 0
    (plug_piece_points D insert old new ityped otyped ntyped ig og ng ib ob nb x y
      plug outer_distinct inner_distinct distinct) 0 false =
  graft_slot_rows left right (piece_kernel_row D old otyped og ob 0 x 0 false)
    (piece_kernel_row D insert ityped ig ib 0 y 0 false).
Proof.
  intro at_slot.
  destruct (plug_piece_points_kernel insert old new D ityped otyped ntyped ig og ng ib ob nb x y
    plug outer_distinct inner_distinct distinct) as (left' & right' & slot' & _ & same).
  pose proof (tree_inputs_nodup old outer_distinct) as distinct_inputs.
  rewrite at_slot in distinct_inputs, slot'.
  destruct (unique_named_slot_split (root insert) left right left' right' distinct_inputs slot')
    as [<- <-]. exact same.
Qed.

Section PointNaturality.
Context (D E : look) (insert old new insert' old' new' : tree)
  (ityped : planar D insert) (otyped : planar D old) (ntyped : planar D new)
  (ityped' : planar E insert') (otyped' : planar E old') (ntyped' : planar E new').
Context (ig og ng ig' og' ng' : nat)
  (ib : ig <= length (tree_inputs insert)) (ob : og <= length (tree_inputs old))
  (nb : ng <= length (tree_inputs new)) (ib' : ig' <= length (tree_inputs insert'))
  (ob' : og' <= length (tree_inputs old')) (nb' : ng' <= length (tree_inputs new')).
Context (x : piece_cells D old otyped og ob 0) (y : piece_cells D insert ityped ig ib 0)
  (x' : piece_cells E old' otyped' og' ob' 0) (y' : piece_cells E insert' ityped' ig' ib' 0).
Context (plug : slot_plug insert old new) (plug' : slot_plug insert' old' new').
Context (outer_distinct : NoDup (tree_vars old)) (inner_distinct : NoDup (tree_vars insert))
  (distinct : NoDup (tree_vars new)) (outer_distinct' : NoDup (tree_vars old'))
  (inner_distinct' : NoDup (tree_vars insert')) (distinct' : NoDup (tree_vars new')).
Local Abbreviation glued := (plug_piece_points D insert old new ityped otyped ntyped ig og ng ib ob nb
  x y plug outer_distinct inner_distinct distinct).
Local Abbreviation glued' := (plug_piece_points E insert' old' new' ityped' otyped' ntyped' ig' og' ng' ib' ob' nb'
  x' y' plug' outer_distinct' inner_distinct' distinct').

Theorem image_plug_piece_points rho v left right :
  tree_inputs old = left ++ root insert :: right ->
  tree_inputs old' = map rho left ++ root insert' :: map rho right ->
  Forall (fun H => ImageAssociativity.image_arity v H /\ leaves H = length left + S (length right))
    (piece_kernel_row D old otyped og ob 0 x 0 false) ->
  (forall X, In X (left ++ right) -> v X = [GE (rho X)]) ->
  Permutation (piece_kernel_row E old' otyped' og' ob' 0 x' 0 false)
    (flat_map (image v) (piece_kernel_row D old otyped og ob 0 x 0 false)) ->
  Permutation (piece_kernel_row E insert' ityped' ig' ib' 0 y' 0 false)
    (flat_map (image v) (piece_kernel_row D insert ityped ig ib 0 y 0 false)) ->
  Permutation (piece_kernel_row E new' ntyped' ng' nb' 0 glued' 0 false)
    (flat_map (image v) (piece_kernel_row D new ntyped ng nb 0 glued 0 false)).
Proof.
  intros source_slot target_slot arity fixed host_image insert_image.
  rewrite (plug_piece_points_kernel_at_slot insert old new D ityped otyped ntyped ig og ng ib ob nb
    x y plug outer_distinct inner_distinct distinct left right source_slot).
  rewrite (plug_piece_points_kernel_at_slot insert' old' new' E ityped' otyped' ntyped'
    ig' og' ng' ib' ob' nb' x' y' plug' outer_distinct' inner_distinct' distinct'
    (map rho left) (map rho right) target_slot).
  now apply image_graft_slot_rows_respects.
Qed.
End PointNaturality.

(* A coordinatewise graft law lifts to every row of the ordered tensor. *)
Local Lemma map_slot_product {A B C} left right (host : A -> gcell) (argument : B -> gcell)
    (output : C -> gcell) (f : A * B -> C) xs ys :
  (forall a b, output (f (a,b)) = graft_one_slot left right (host a) (argument b)) ->
  map output (map f (list_prod xs ys)) =
    graft_slot_rows left right (map host xs) (map argument ys).
Proof.
  intros basis. induction xs as [|a xs IH]; [reflexivity|].
  cbn [list_prod graft_slot_rows flat_map map].
  rewrite !map_app, IH, !map_map. f_equal. apply map_ext. intro b. apply basis.
Qed.

Theorem ordered_tensor_rows_graft K L M
    (host : dc_basis K -> gcell) (argument : dc_basis L -> gcell)
    (output : dc_basis M -> gcell) (f : dc_basis (tensor_complex K L) -> dc_basis M)
    left right (x : table K) (y : table L) i side :
  (forall a b, output (f (a,b)) = graft_one_slot left right (host a) (argument b)) ->
  map output (map_table (tensor_complex K L) M f (tensor_table K L x y) i side) =
    graft_slot_diagonal left right (fun j s => map host (x j s))
      (fun j s => map argument (y j s)) i side.
Proof.
  intro basis. unfold map_table, tensor_table, graft_slot_diagonal.
  induction (seq 0 (S i)) as [|j js IH]; [reflexivity|].
  cbn [flat_map]. rewrite !map_app.
  apply f_equal2; [apply map_slot_product, basis|exact IH].
Qed.

Local Lemma map_slot_product_insert_first {A B C} left right
    (host : A -> gcell) (argument : B -> gcell) (output : C -> gcell)
    (f : B * A -> C) xs ys :
  (forall a b, output (f (b,a)) = graft_one_slot left right (host a) (argument b)) ->
  Permutation (map output (map f (list_prod ys xs)))
    (graft_slot_rows left right (map host xs) (map argument ys)).
Proof.
  intro basis.
  assert (outer : map output (map f (list_prod ys xs)) =
    flat_map (fun b => map (fun a => graft_one_slot left right (host a) (argument b)) xs) ys).
  { induction ys as [|b ys IH]; [reflexivity|].
    cbn [list_prod flat_map]. rewrite !map_app, IH, !map_map.
    f_equal. apply map_ext. intro a. apply basis. }
  assert (inner : graft_slot_rows left right (map host xs) (map argument ys) =
    flat_map (fun a => map (fun b => graft_one_slot left right (host a) (argument b)) ys) xs).
  { unfold graft_slot_rows. rewrite BoundarySlots.flat_map_mapped.
    apply flat_map_ext. intro a. now rewrite map_map. }
  rewrite outer, inner.
  assert (singleton_map : forall (X : Type) (f : X -> gcell) zs,
    flat_map (fun z => [f z]) zs = map f zs).
  { intros X mapper zs. induction zs; cbn; congruence. }
  transitivity (flat_map (fun b => flat_map (fun a => [graft_one_slot left right (host a) (argument b)]) xs) ys).
  - apply Permutation_refl', flat_map_ext. intro b. symmetry. apply singleton_map.
  - transitivity (flat_map (fun a => flat_map (fun b => [graft_one_slot left right (host a) (argument b)]) ys) xs).
    + apply CartesianChoices.flat_map_swap_choices.
    + apply Permutation_refl', flat_map_ext. intro a. apply singleton_map.
Qed.

Theorem ordered_tensor_rows_graft_insert_first K L M
    (host : dc_basis K -> gcell) (argument : dc_basis L -> gcell)
    (output : dc_basis M -> gcell) (f : dc_basis (tensor_complex L K) -> dc_basis M)
    left right (x : table K) (y : table L) i side :
  (forall a b, output (f (b,a)) = graft_one_slot left right (host a) (argument b)) ->
  Permutation (map output (map_table (tensor_complex L K) M f (tensor_table L K y x) i side))
    (graft_slot_diagonal_insert_first left right (fun j s => map host (x j s))
      (fun j s => map argument (y j s)) i side).
Proof.
  intro basis. unfold map_table, tensor_table, graft_slot_diagonal_insert_first.
  induction (seq 0 (S i)) as [|j js IH]; [reflexivity|].
  cbn [flat_map]. rewrite !map_app.
  apply Permutation_app; [apply map_slot_product_insert_first, basis|exact IH].
Qed.
