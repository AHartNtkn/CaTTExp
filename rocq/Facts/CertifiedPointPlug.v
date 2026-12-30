From Stdlib Require Import Arith.PeanoNat Lists.List Sorting.Permutation.
From CaTTExp.Kernel Require Import Coherence.
From CaTTExp.FreeStructure Require Import PlanarPieces SlotGeometry PlanarMaps SlotLabels SlotPlugging SlotConnected.
From CaTTExp.Facts Require Import CoherenceDomain GeneratorWord PlanarCellImage MapPreservingImageAssignment ImageAssociativity PlanarMapSubstitution PlanarMapValues
  PlanarImageFunctor PlanarSemanticAction PlanarUniformAction ConnectedSlotImages PlanarPlugImage PlanarPlugRows.
Import ListNotations.

Local Lemma planar_leaf_objects D T :
  planar D T -> forall X, In X (tree_inputs T) -> D X = star.
Proof.
  induction T as [A|P g Y Ts IH] using nested_tree_ind.
  - intros typed X [<-|[]]. now inversion typed.
  - intros typed X inside. inversion typed as [|? ? ? ? _ _ _ children]; subst.
    apply in_flat_map in inside as (U & child & input).
    exact (proj1 (Forall_forall _ _) IH U child (proj1 (Forall_forall _ _) children U child) X input).
Qed.

Local Lemma cut_input_name (D : look) T S xs :
  connected_subtree S T -> Permutation (tree_vars T) xs -> incl (tree_inputs S) xs.
Proof.
  intros cut names X input.
  destruct (tree_inputs_remainder S) as [unused proof].
  apply (Permutation_in _ names), (proj2 (connected_subtree_properties D T S cut)).
  apply (Permutation_in _ (Permutation_sym proof)), in_or_app. now left.
Qed.

Local Lemma generator_input_length D xs :
  (forall G ins out, piece D xs G ins out -> leaves G = length ins) /\
  (forall Gs ins outs, pieces D xs Gs ins outs -> sum leaves Gs = length ins).
Proof.
  apply piece_pieces_ind.
  - reflexivity.
  - intros c Xs out Gs ins _ _ _ _ _ IH. exact IH.
  - reflexivity.
  - intros G Gs ins ins' X Xs _ IH _ IHs.
    change (leaves G + sum leaves Gs = length (ins ++ ins')). now rewrite length_app, IH, IHs.
Qed.

Definition planar_maps_glue D T insert old new
    (slot : slot_context insert old new)
    (outer : planar_map D T (tree_inputs old) (root old))
    (inner : planar_map D T (tree_inputs insert) (root insert))
    (composite : planar_map D T (tree_inputs new) (root new)) : Prop :=
  planar_map_chain D T _ _ composite =
  graft_slot_rows (slot_inputs (slot_context_left slot)) (slot_inputs (slot_context_right slot))
    (planar_map_chain D T _ _ outer) (planar_map_chain D T _ _ inner).

Section ConnectedPlug.
Context (D E : look) (T U insert old new insert' old' new' : tree)
  (ambient : planar D T) (target : planar E U)
  (ic : connected_subtree insert T) (oc : connected_subtree old T) (nc : connected_subtree new T)
  (ic' : connected_subtree insert' U) (oc' : connected_subtree old' U) (nc' : connected_subtree new' U)
  (xs ys : list nat) (names : Permutation (tree_vars T) xs) (names' : Permutation (tree_vars U) ys)
  (distinct : NoDup xs) (distinct' : NoDup ys)
  (rho : nat -> nat) (v : nat -> list gcell) (certified : planar_assignment D E xs ys rho v)
  (ig og ng : nat)
  (ib : ig <= length (tree_inputs insert)) (ob : og <= length (tree_inputs old)) (nb : ng <= length (tree_inputs new))
  (ib' : ig <= length (tree_inputs insert')) (ob' : og <= length (tree_inputs old')) (nb' : ng <= length (tree_inputs new'))
  (x : connected_piece_cells D T ambient old oc og ob 0)
  (y : connected_piece_cells D T ambient insert ic ig ib 0)
  (x' : connected_piece_cells E U target old' oc' og ob' 0)
  (y' : connected_piece_cells E U target insert' ic' ig ib' 0).

Local Abbreviation ityped := (proj1 (connected_subtree_properties D T insert ic) ambient).
Local Abbreviation otyped := (proj1 (connected_subtree_properties D T old oc) ambient).
Local Abbreviation ntyped := (proj1 (connected_subtree_properties D T new nc) ambient).
Local Abbreviation ityped' := (proj1 (connected_subtree_properties E U insert' ic') target).
Local Abbreviation otyped' := (proj1 (connected_subtree_properties E U old' oc') target).
Local Abbreviation ntyped' := (proj1 (connected_subtree_properties E U new' nc') target).
Local Abbreviation ambient_names := (Permutation_NoDup (Permutation_sym names) distinct).
Local Abbreviation target_names := (Permutation_NoDup (Permutation_sym names') distinct').

Definition connected_point_plug (slot : slot_context insert old new) :=
  plug_piece_points D insert old new ityped otyped ntyped ig og ng ib ob nb x y
    (slot_context_plug slot) (connected_subtree_nodup _ _ oc ambient_names)
    (connected_subtree_nodup _ _ ic ambient_names) (connected_subtree_nodup _ _ nc ambient_names).

Definition connected_target_point_plug (slot : slot_context insert' old' new') :=
  plug_piece_points E insert' old' new' ityped' otyped' ntyped' ig og ng ib' ob' nb' x' y'
    (slot_context_plug slot) (connected_subtree_nodup _ _ oc' target_names)
    (connected_subtree_nodup _ _ ic' target_names) (connected_subtree_nodup _ _ nc' target_names).

Theorem map_represents_connected_point_plug (slot : slot_context insert old new)
    (outer : planar_map D T (tree_inputs old) (root old))
    (inner : planar_map D T (tree_inputs insert) (root insert))
    (composite : planar_map D T (tree_inputs new) (root new)) :
  map_represents_piece_point D T old ambient oc og ob outer x ->
  map_represents_piece_point D T insert ambient ic ig ib inner y ->
  (map_represents_piece_point D T new ambient nc ng nb composite (connected_point_plug slot) <->
   planar_maps_glue D T insert old new slot outer inner composite).
Proof.
  intros outer_read inner_read. unfold map_represents_piece_point in *.
  unfold connected_point_plug.
  change (planar_map_chain D T (tree_inputs new) (root new) composite =
    piece_kernel_row D new ntyped ng nb 0
      (plug_piece_points D insert old new ityped otyped ntyped ig og ng ib ob nb x y
        (slot_context_plug slot) (connected_subtree_nodup _ _ oc ambient_names)
        (connected_subtree_nodup _ _ ic ambient_names) (connected_subtree_nodup _ _ nc ambient_names)) 0 false <->
    planar_maps_glue D T insert old new slot outer inner composite).
  rewrite (plug_piece_points_kernel_at_slot insert old new D ityped otyped ntyped ig og ng ib ob nb
    x y (slot_context_plug slot) (connected_subtree_nodup _ _ oc ambient_names)
    (connected_subtree_nodup _ _ ic ambient_names) (connected_subtree_nodup _ _ nc ambient_names)
    (slot_inputs (slot_context_left slot)) (slot_inputs (slot_context_right slot))
    (proj1 (slot_context_boundary_inputs insert old new slot))).
  change (planar_map_chain D T (tree_inputs old) (root old) outer =
    piece_kernel_row D old otyped og ob 0 x 0 false) in outer_read.
  change (planar_map_chain D T (tree_inputs insert) (root insert) inner =
    piece_kernel_row D insert ityped ig ib 0 y 0 false) in inner_read.
  unfold planar_maps_glue. now rewrite <- outer_read, <- inner_read.
Qed.

Theorem connected_map_plug_total_for_points (slot : slot_context insert old new)
    (outer : planar_map D T (tree_inputs old) (root old))
    (inner : planar_map D T (tree_inputs insert) (root insert)) :
  map_represents_piece_point D T old ambient oc og ob outer x ->
  map_represents_piece_point D T insert ambient ic ig ib inner y ->
  exists composite, planar_maps_glue D T insert old new slot outer inner composite /\
    forall other, planar_maps_glue D T insert old new slot outer inner other ->
      planar_map_equal D T (tree_inputs new) (root new) composite other.
Proof.
  intros outer_read inner_read.
  destruct (map_represents_piece_point_total D T new ambient nc ng nb xs names distinct
    (connected_point_plug slot)) as (composite & read & unique).
  exists composite. split.
  - now apply (proj1 (map_represents_connected_point_plug slot outer inner composite outer_read inner_read)).
  - intros other glued. apply unique.
    now apply (proj2 (map_represents_connected_point_plug slot outer inner other outer_read inner_read)).
Qed.

Theorem certified_connected_point_plug (source : slot_context insert old new)
    (destination : slot_context insert' old' new') :
  tree_inputs old' = map rho (tree_inputs old) -> root insert' = rho (root insert) ->
  planar_piece_action D E T U old old' ambient target oc oc' og ob ob' v 0 x x' ->
  planar_piece_action D E T U insert insert' ambient target ic ic' ig ib ib' v 0 y y' ->
  planar_piece_action D E T U new new' ambient target nc nc' ng nb nb' v 0
    (connected_point_plug source) (connected_target_point_plug destination).
Proof.
  intros out_inputs in_root host_acts insert_acts.
  set (left := slot_inputs (slot_context_left source)).
  set (right := slot_inputs (slot_context_right source)).
  pose proof (proj1 (slot_context_boundary_inputs insert old new source)) as source_split.
  change (tree_inputs old = left ++ root insert :: right) in source_split.
  assert (target_split : tree_inputs old' = map rho left ++ root insert' :: map rho right).
  { rewrite out_inputs, source_split, map_app. cbn [map]. now rewrite in_root. }
  pose proof (map_preserving_generators D xs E ys rho v (planar_assignment_maps D E xs ys rho v certified))
    as generators.
  assert (arity : Forall (fun H => image_arity v H /\ leaves H = length left + S (length right))
      (piece_kernel_row D old otyped og ob 0 x 0 false)).
  { destruct (piece_point_chain_sound D T old ambient oc xs names distinct og ob x)
      as (G & single & formed & degree).
    change (piece_kernel_row D old otyped og ob 0 x 0 false = [G]) in single.
    rewrite single. constructor; [|constructor]. split.
    - exact (proj1 (piece_has_image_arity D xs E ys rho v generators) _ _ _ formed).
    - pose proof (proj1 (generator_input_length D xs) _ _ _ formed) as count.
      now rewrite source_split, length_app in count. }
  assert (edges : forall X, In X (left ++ right) -> v X = [GE (rho X)]).
  { intros X unfilled. assert (input : In X (tree_inputs old)).
    { rewrite source_split. apply in_app_or in unfilled as [pre|post];
      apply in_or_app; [now left|right; now right]. }
    exact (proj2 (proj2 (generator_object_image D xs E ys rho v generators X
      (cut_input_name D T old xs oc names X input)
      (planar_leaf_objects D old otyped X input)))). }
  assert (at_zero : Permutation
    (piece_point_chain E U new' target nc' ng nb' (connected_target_point_plug destination))
    (flat_map (image v) (piece_point_chain D T new ambient nc ng nb (connected_point_plug source)))).
  { exact (image_plug_piece_points D E insert old new insert' old' new' ityped otyped ntyped
      ityped' otyped' ntyped' ig og ng ig og ng ib ob nb ib' ob' nb' x y x' y'
      (slot_context_plug source) (slot_context_plug destination)
      (connected_subtree_nodup _ _ oc ambient_names) (connected_subtree_nodup _ _ ic ambient_names)
      (connected_subtree_nodup _ _ nc ambient_names)
      (connected_subtree_nodup _ _ oc' target_names) (connected_subtree_nodup _ _ ic' target_names)
      (connected_subtree_nodup _ _ nc' target_names)
      rho v left right source_split target_split arity edges (host_acts 0 false) (insert_acts 0 false)). }
  intros [|i] side.
  - etransitivity; [apply piece_point_row_permutation|].
    etransitivity; [exact at_zero|].
    apply Permutation_flat_map. symmetry. apply piece_point_row_permutation.
  - rewrite !piece_point_positive_row_empty. reflexivity.
Qed.
Theorem certified_connected_point_plug_at_image_cuts (source : slot_context insert old new) :
  tree_inputs old' = map rho (tree_inputs old) ->
  tree_inputs insert' = map rho (tree_inputs insert) ->
  tree_inputs new' = map rho (tree_inputs new) ->
  root old' = rho (root old) -> root insert' = rho (root insert) -> root new' = rho (root new) ->
  planar_piece_action D E T U old old' ambient target oc oc' og ob ob' v 0 x x' ->
  planar_piece_action D E T U insert insert' ambient target ic ic' ig ib ib' v 0 y y' ->
  exists destination : slot_context insert' old' new',
    slot_input_index destination = slot_input_index source /\
    planar_piece_action D E T U new new' ambient target nc nc' ng nb nb' v 0
      (connected_point_plug source) (connected_target_point_plug destination).
Proof.
  intros old_inputs insert_inputs new_inputs old_root insert_root new_root outer inner.
  destruct (corresponding_slot_of_image_cuts E U rho insert old new insert' old' new' source
    target target_names oc' ic' nc' old_inputs insert_inputs new_inputs old_root insert_root new_root)
    as (destination & index).
  exists destination. split; [exact index|].
  now apply certified_connected_point_plug.
Qed.
End ConnectedPlug.

Local Lemma split_profiles {A} (left left' : list A) X X' right right' :
  length left = length left' -> left ++ X :: right = left' ++ X' :: right' ->
  left = left' /\ right = right'.
Proof.
  revert left'. induction left as [|x left IH]; intros [|y left'] count same; try discriminate.
  - now inversion same.
  - cbn [app] in same. injection same as -> rest.
    destruct (IH left' (Nat.succ_inj _ _ count) rest) as [-> ->]. now split.
Qed.

Theorem certified_connected_map_plug D E T U insert old new insert' old' new'
    (ambient : planar D T) (oc : connected_subtree old T) (oc' : connected_subtree old' U)
    xs ys (names : Permutation (tree_vars T) xs) (target_names : NoDup (tree_vars U))
    rho v (certified : planar_assignment D E xs ys rho v)
    (source : slot_context insert old new) (destination : slot_context insert' old' new')
    (old_inputs : tree_inputs old' = map rho (tree_inputs old))
    (inner_inputs : tree_inputs insert' = map rho (tree_inputs insert))
    (new_inputs : tree_inputs new' = map rho (tree_inputs new))
    (old_root : root old' = rho (root old)) (inner_root : root insert' = rho (root insert))
    (new_root : root new' = rho (root new))
    (f : planar_map D T (tree_inputs old) (root old))
    (g : planar_map D T (tree_inputs insert) (root insert))
    (h : planar_map D T (tree_inputs new) (root new))
    (f' : planar_map E U (tree_inputs old') (root old'))
    (g' : planar_map E U (tree_inputs insert') (root insert'))
    (h' : planar_map E U (tree_inputs new') (root new')) :
  planar_maps_glue D T insert old new source f g h ->
  planar_maps_glue E U insert' old' new' destination f' g' h' ->
  planar_map_action D E T U rho v _ _ f (planar_map_at_profile E U old' _ _ old_inputs old_root f') ->
  planar_map_action D E T U rho v _ _ g (planar_map_at_profile E U insert' _ _ inner_inputs inner_root g') ->
  planar_map_action D E T U rho v _ _ h (planar_map_at_profile E U new' _ _ new_inputs new_root h').
Proof.
  intros glued glued' host_image inner_image.
  unfold planar_map_action in *. rewrite planar_map_at_profile_chain in *.
  set (left := slot_inputs (slot_context_left source)). set (right := slot_inputs (slot_context_right source)).
  set (left' := slot_inputs (slot_context_left destination)). set (right' := slot_inputs (slot_context_right destination)).
  pose proof (proj1 (slot_context_boundary_inputs insert old new source)) as source_split.
  change (tree_inputs old = left ++ root insert :: right) in source_split.
  pose proof (proj1 (slot_context_boundary_inputs insert' old' new' destination)) as target_split.
  change (tree_inputs old' = left' ++ root insert' :: right') in target_split.
  pose proof (slot_context_same_input_index rho insert old new insert' old' new' source destination
    old_inputs inner_root (tree_inputs_nodup old' (connected_subtree_nodup _ _ oc' target_names))) as at_index.
  change (length left' = length left) in at_index.
  assert (target_parts : left' = map rho left /\ right' = map rho right).
  { apply (split_profiles _ _ (root insert') (rho (root insert))).
    - now rewrite length_map.
    - rewrite <- target_split, old_inputs, source_split, map_app. reflexivity. }
  destruct target_parts as [target_left target_right].
  pose proof (map_preserving_generators D xs E ys rho v (planar_assignment_maps D E xs ys rho v certified))
    as generators.
  assert (arity : Forall (fun H => image_arity v H /\ leaves H = length left + S (length right))
    (planar_map_chain D T _ _ f)).
  { destruct (planar_map_chain_sound D T ambient xs names _ _ f) as (G & single & formed & _).
    rewrite single. constructor; [|constructor]. split.
    - exact (proj1 (piece_has_image_arity D xs E ys rho v generators) _ _ _ formed).
    - pose proof (proj1 (generator_input_length D xs) _ _ _ formed) as width.
      now rewrite source_split, length_app in width. }
  assert (edges : forall X, In X (left ++ right) -> v X = [GE (rho X)]).
  { intros X unfilled. assert (input : In X (tree_inputs old)).
    { rewrite source_split. apply in_app_or in unfilled as [pre|post];
      apply in_or_app; [now left|right; now right]. }
    exact (proj2 (proj2 (generator_object_image D xs E ys rho v generators X
      (cut_input_name D T old xs oc names X input)
      (planar_leaf_objects D old (proj1 (connected_subtree_properties D T old oc) ambient) X input)))). }
  assert (naturality : Permutation (planar_map_chain E U _ _ h')
    (flat_map (image v) (planar_map_chain D T _ _ h))).
  { unfold planar_maps_glue in glued, glued'. fold left right in glued. fold left' right' in glued'.
    rewrite glued, glued', target_left, target_right.
    now apply image_graft_slot_rows_respects; try rewrite host_image; try rewrite inner_image. }
  unfold planar_map_chain in naturality. symmetry. now apply Permutation_length_1_inv in naturality.
Qed.

Theorem connected_map_plug_total D T insert old new
    (ambient : planar D T) (ic : connected_subtree insert T) (oc : connected_subtree old T)
    (nc : connected_subtree new T) xs (names : Permutation (tree_vars T) xs) (distinct : NoDup xs)
    (slot : slot_context insert old new)
    (outer : planar_map D T (tree_inputs old) (root old))
    (inner : planar_map D T (tree_inputs insert) (root insert)) :
  exists composite, planar_maps_glue D T insert old new slot outer inner composite /\
    forall other, planar_maps_glue D T insert old new slot outer inner other ->
      planar_map_equal D T (tree_inputs new) (root new) composite other.
Proof.
  destruct (semantic_map_as_piece_point D T old ambient oc xs names distinct 0 (Nat.le_0_l _) outer)
    as (x & from_outer).
  destruct (semantic_map_as_piece_point D T insert ambient ic xs names distinct 0 (Nat.le_0_l _) inner)
    as (y & from_inner).
  eapply (connected_map_plug_total_for_points D T insert old new ambient ic oc nc xs names distinct
    0 0 0 (Nat.le_0_l _) (Nat.le_0_l _) (Nat.le_0_l _) x y slot outer inner);
    [exact (eq_sym from_outer)|exact (eq_sym from_inner)].
Qed.

Theorem certified_connected_map_plug_at_image_cuts D E T U insert old new insert' old' new'
    (ambient : planar D T) (target : planar E U)
    (oc : connected_subtree old T)
    (ic' : connected_subtree insert' U) (oc' : connected_subtree old' U)
    (nc' : connected_subtree new' U) xs ys
    (names : Permutation (tree_vars T) xs) (names' : Permutation (tree_vars U) ys) (nodup' : NoDup ys)
    rho v (certified : planar_assignment D E xs ys rho v)
    (source : slot_context insert old new)
    (old_inputs : tree_inputs old' = map rho (tree_inputs old))
    (inner_inputs : tree_inputs insert' = map rho (tree_inputs insert))
    (new_inputs : tree_inputs new' = map rho (tree_inputs new))
    (old_root : root old' = rho (root old)) (inner_root : root insert' = rho (root insert))
    (new_root : root new' = rho (root new))
    (f : planar_map D T (tree_inputs old) (root old))
    (g : planar_map D T (tree_inputs insert) (root insert))
    (h : planar_map D T (tree_inputs new) (root new))
    (f' : planar_map E U (tree_inputs old') (root old'))
    (g' : planar_map E U (tree_inputs insert') (root insert')) :
  planar_maps_glue D T insert old new source f g h ->
  planar_map_action D E T U rho v _ _ f (planar_map_at_profile E U old' _ _ old_inputs old_root f') ->
  planar_map_action D E T U rho v _ _ g (planar_map_at_profile E U insert' _ _ inner_inputs inner_root g') ->
  exists (destination : slot_context insert' old' new') (h' : planar_map E U (tree_inputs new') (root new')),
    slot_input_index destination = slot_input_index source /\
    planar_maps_glue E U insert' old' new' destination f' g' h' /\
    planar_map_action D E T U rho v _ _ h (planar_map_at_profile E U new' _ _ new_inputs new_root h').
Proof.
  intros glued outer_action inner_action.
  pose proof (Permutation_NoDup (Permutation_sym names') nodup') as target_names.
  destruct (corresponding_slot_of_image_cuts E U rho insert old new insert' old' new' source
    target target_names oc' ic' nc' old_inputs inner_inputs new_inputs old_root inner_root new_root)
    as (destination & same_index).
  destruct (connected_map_plug_total E U insert' old' new' target ic' oc' nc' ys names' nodup'
    destination f' g') as (h' & plugged' & _).
  exists destination, h'. repeat split; try assumption.
  exact (certified_connected_map_plug D E T U insert old new insert' old' new'
    ambient oc oc' xs ys names target_names rho v certified source destination
    old_inputs inner_inputs new_inputs old_root inner_root new_root
    f g h f' g' h' glued plugged' outer_action inner_action).
Qed.
