(* Certified component chain maps tensor to an action on arbitrary Gray cells. *)
From Stdlib Require Import Lists.List Sorting.Permutation.
From CaTTExp.Kernel Require Import Coherence.
From CaTTExp.FreeStructure Require Import DirectedComplex Nu PositiveTransport PositiveTensorTransport
  PlanarPieces NuStrictMaps SlotGeometry SlotPlugging SlotGrayAction.
From CaTTExp.Facts Require Import KernelPieces PlanarImageRows GeneratorGapUniqueness PlanarSemanticAction
  PlanarZeroConnectivity PlanarPositiveAction PlanarGrayPlugRows PlanarPlugRows PlanarPlugImage ImageAssociativity PlanarCellImage MapPreservingImageAssignment.
Import ListNotations.

Section Certificate.
Context (D E : look) (T U S V : tree) (ambient : planar D T) (target : planar E U)
  (cut : connected_subtree S T) (cut' : connected_subtree V U).
Context (xs ys : list nat) (names : Permutation (tree_vars T) xs)
  (names' : Permutation (tree_vars U) ys) (distinct : NoDup xs) (distinct' : NoDup ys).
Context (rho : nat -> nat) (v : nat -> list gcell) (assignment : planar_assignment D E xs ys rho v).
Context (inputs : tree_inputs V = map rho (tree_inputs S)) (output : root V = rho (root S)).
Context (g : nat) (bound : g <= length (tree_inputs S)) (bound' : g <= length (tree_inputs V)).
Local Abbreviation typed := (proj1 (connected_subtree_properties D T S cut) ambient).
Local Abbreviation typed' := (proj1 (connected_subtree_properties E U V cut') target).
Local Abbreviation K := (piece_complex D S typed g).
Local Abbreviation L := (piece_complex E V typed' g).

Theorem certified_piece_chain_action (c : piece_components D S typed g) :
  exists c' (f : dc_basis K -> list (dc_basis L)), positive_chain_map K L f /\
    forall a, map (piece_basis_generator E V typed' g c') (f a) =
      image v (piece_basis_generator D S typed g c a).
Proof.
  destruct (certified_piece_basis_localized D E T U S V ambient target cut cut' xs ys names names'
    distinct distinct' rho v assignment inputs output g bound bound' c) as (c' & localized).
  exists c', (planar_positive_basis_action D E T U S V ambient target cut cut' v g c c').
  split.
  - exact (planar_positive_basis_action_is_chain_map D E T U S V ambient target cut cut' xs ys
      names names' distinct distinct' rho v assignment g c c' localized).
  - intro a. pose proof (planar_positive_basis_action_kernel_rows D E T U S V ambient target cut cut'
      ys names' distinct' v g c c' localized [a]) as row.
    unfold piece_basis_chain in row. cbn [flat_map map] in row. now rewrite !app_nil_r in row.
Qed.
End Certificate.

Local Lemma map_named_pairs {A B C D} (f : A -> C) (g : B -> D) xs ys :
  map (fun p => (f (fst p),g (snd p))) (list_prod xs ys) = list_prod (map f xs) (map g ys).
Proof.
  induction xs as [|a xs IH]; [reflexivity|].
  cbn [list_prod map]. rewrite map_app, IH, !map_map. reflexivity.
Qed.

Theorem positive_tensor_kernel_pairs K L M N f g preserves_f preserves_g n
    (x : nu (tensor_complex K L) n)
    (host : dc_basis K -> gcell) (argument : dc_basis L -> gcell)
    (host' : dc_basis M -> gcell) (argument' : dc_basis N -> gcell) v :
  (forall a, map host' (f a) = image v (host a)) ->
  (forall b, map argument' (g b) = image v (argument b)) ->
  forall i side,
    map (fun p => (host' (fst p),argument' (snd p)))
      (proj1_sig (positive_tensor_transport K L M N f g preserves_f preserves_g n x) i side) =
    image_gray_pairs v (map (fun p => (host (fst p),argument (snd p))) (proj1_sig x i side)).
Proof.
  intros image_host image_argument i side.
  unfold image_gray_pairs, positive_tensor_transport, positive_transport_nu, positive_map_table.
  cbn [proj1_sig].
  induction (proj1_sig x i side) as [|[a b] rest IH]; [reflexivity|].
  cbn [flat_map map]. rewrite map_app.
  apply f_equal2; [|exact IH]. unfold positive_tensor_map. cbn [tensor_complex dc_basis fst snd].
  now rewrite map_named_pairs, image_host, image_argument.
Qed.

Local Lemma swap_named_product {A B} (xs : list A) (ys : list B) :
  Permutation (map (fun p => (snd p,fst p)) (list_prod xs ys)) (list_prod ys xs).
Proof.
  assert (first : map (fun p => (snd p,fst p)) (list_prod xs ys) =
    flat_map (fun x => flat_map (fun y => [(y,x)]) ys) xs).
  { induction xs as [|x xs IH]; [reflexivity|].
    cbn [list_prod flat_map]. rewrite map_app, map_map, IH.
    reflexivity. }
  assert (second : list_prod ys xs = flat_map (fun y => flat_map (fun x => [(y,x)]) xs) ys).
  { clear first. induction ys as [|y ys IH]; [reflexivity|].
    cbn [list_prod flat_map]. rewrite IH. reflexivity. }
  rewrite first, second. apply CartesianChoices.flat_map_swap_choices.
Qed.

Lemma image_gray_pairs_swap v pairs :
  Permutation (map (fun p => (snd p,fst p)) (image_gray_pairs v pairs))
    (image_gray_pairs v (map (fun p => (snd p,fst p)) pairs)).
Proof.
  induction pairs as [|[a b] pairs IH]; [reflexivity|].
  unfold image_gray_pairs in *. cbn [map flat_map fst snd].
  rewrite map_app. now apply Permutation_app; [apply swap_named_product|].
Qed.

Theorem positive_tensor_kernel_pairs_insert_first K L M N f g preserves_f preserves_g n
    (x : nu (tensor_complex L K) n)
    (host : dc_basis K -> gcell) (argument : dc_basis L -> gcell)
    (host' : dc_basis M -> gcell) (argument' : dc_basis N -> gcell) v :
  (forall a, map host' (f a) = image v (host a)) ->
  (forall b, map argument' (g b) = image v (argument b)) ->
  forall i side,
    Permutation (map (fun p => (host' (snd p),argument' (fst p)))
      (proj1_sig (positive_tensor_transport L K N M g f preserves_g preserves_f n x) i side))
    (image_gray_pairs v (map (fun p => (host (snd p),argument (fst p))) (proj1_sig x i side))).
Proof.
  intros image_host image_argument i side.
  pose proof (positive_tensor_kernel_pairs L K N M g f preserves_g preserves_f n x
    argument host argument' host' v image_argument image_host i side) as pairs.
  pose proof (image_gray_pairs_swap v (map (fun p => (argument (fst p),host (snd p)))
    (proj1_sig x i side))) as swap.
  rewrite <- pairs, !map_map in swap. exact swap.
Qed.

Section GraySlots.
Context (D E : look) (insert old new insert' old' new' : tree)
  (it : planar D insert) (ot : planar D old) (nt : planar D new)
  (it' : planar E insert') (ot' : planar E old') (nt' : planar E new').
Context (slot : slot_context insert old new) (slot' : slot_context insert' old' new').
Context (outer_distinct : NoDup (tree_vars old)) (inner_distinct : NoDup (tree_vars insert))
  (distinct : NoDup (tree_vars new)) (outer_distinct' : NoDup (tree_vars old'))
  (inner_distinct' : NoDup (tree_vars insert')) (distinct' : NoDup (tree_vars new')).
Context (rho : nat -> nat) (v : nat -> list gcell) (left right : list nat).
Context (source_slot : tree_inputs old = left ++ root insert :: right)
  (target_slot : tree_inputs old' = map rho left ++ root insert' :: map rho right)
  (fixed : forall X, In X (left ++ right) -> v X = [GE (rho X)]).

Local Abbreviation h := (length (slot_inputs (slot_context_left slot))).
Local Abbreviation h' := (length (slot_inputs (slot_context_left slot'))).
Local Abbreviation a := (length (tree_inputs insert)).
Local Abbreviation a' := (length (tree_inputs insert')).

Section HostFirst.
Context (ib : 0 <= length (tree_inputs insert)) (ob : h <= length (tree_inputs old))
  (nb : h <= length (tree_inputs new)) (ib' : 0 <= length (tree_inputs insert'))
  (ob' : h' <= length (tree_inputs old')) (nb' : h' <= length (tree_inputs new')).
Context (outer : piece_components D old ot h) (inner : piece_components D insert it 0)
  (outer' : piece_components E old' ot' h') (inner' : piece_components E insert' it' 0).
Local Abbreviation K := (piece_complex D old ot h).
Local Abbreviation L := (piece_complex D insert it 0).
Local Abbreviation M := (piece_complex E old' ot' h').
Local Abbreviation N := (piece_complex E insert' it' 0).
Context (f : dc_basis K -> list (dc_basis M)) (g : dc_basis L -> list (dc_basis N))
  (cf : positive_chain_map K M f) (cg : positive_chain_map L N g).
Context (n : nat) (z : nu (tensor_complex K L) n).
Local Definition z' := positive_tensor_transport K L M N f g cf cg n z.
Local Abbreviation host := (piece_basis_generator D old ot h outer).
Local Abbreviation argument := (piece_basis_generator D insert it 0 inner).
Local Abbreviation host' := (piece_basis_generator E old' ot' h' outer').
Local Abbreviation argument' := (piece_basis_generator E insert' it' 0 inner').

Theorem positive_tensor_slot_gray_left_natural :
  (forall k, map host' (f k) = image v (host k)) ->
  (forall l, map argument' (g l) = image v (argument l)) ->
  (forall k, image_arity v (host k) /\ leaves (host k) = length left + Datatypes.S (length right)) ->
  forall i side,
  Permutation (piece_kernel_row E new' nt' h' nb' n
      (strict_action (slot_gray_left_neighbour E insert' old' new' it' ot' nt' slot' ib' ob'
        outer_distinct' inner_distinct' distinct') n ((outer',inner'),z')) i side)
    (flat_map (image v) (piece_kernel_row D new nt h nb n
      (strict_action (slot_gray_left_neighbour D insert old new it ot nt slot ib ob
        outer_distinct inner_distinct distinct) n ((outer,inner),z)) i side)).
Proof.
  intros image_f image_g arity i side.
  rewrite (slot_gray_left_rows D insert old new it ot nt slot ib ob outer_distinct inner_distinct
    distinct nb n outer inner z left right i side source_slot).
  rewrite (slot_gray_left_rows E insert' old' new' it' ot' nt' slot' ib' ob' outer_distinct' inner_distinct'
    distinct' nb' n outer' inner' z' (map rho left) (map rho right) i side target_slot).
  assert (formed : Forall (fun p => image_arity v (fst p) /\
    leaves (fst p) = length left + Datatypes.S (length right))
    (map (fun p => (host (fst p),argument (snd p))) (proj1_sig z i side))).
  { apply Forall_map, Forall_forall. intros [k l] _. apply arity. }
  pose proof (positive_tensor_kernel_pairs K L M N f g cf cg n z host argument host' argument' v
    image_f image_g i side) as pairs.
  assert (packed : Permutation
    (map (fun p => (host' (fst p),argument' (snd p)))
      (proj1_sig (positive_tensor_transport K L M N f g cf cg n z) i side))
    (image_gray_pairs v (map (fun p => (host (fst p),argument (snd p))) (proj1_sig z i side)))).
  { rewrite pairs. reflexivity. }
  pose proof (image_gray_pair_graft_respects rho v left right _ _ formed fixed packed) as commute.
  rewrite !map_map in commute. exact commute.
Qed.
End HostFirst.
Section InsertFirst.
Context (ib : a <= length (tree_inputs insert)) (ob : S h <= length (tree_inputs old))
  (nb : h+a <= length (tree_inputs new)) (ib' : a' <= length (tree_inputs insert'))
  (ob' : S h' <= length (tree_inputs old')) (nb' : h'+a' <= length (tree_inputs new')).
Context (outer : piece_components D old ot (S h)) (inner : piece_components D insert it a)
  (outer' : piece_components E old' ot' (S h')) (inner' : piece_components E insert' it' a').
Local Abbreviation K := (piece_complex D old ot (S h)).
Local Abbreviation L := (piece_complex D insert it a).
Local Abbreviation M := (piece_complex E old' ot' (S h')).
Local Abbreviation N := (piece_complex E insert' it' a').
Context (f : dc_basis K -> list (dc_basis M)) (g : dc_basis L -> list (dc_basis N))
  (cf : positive_chain_map K M f) (cg : positive_chain_map L N g).
Context (n : nat) (z : nu (tensor_complex L K) n).
Local Definition z_target := positive_tensor_transport L K N M g f cg cf n z.
Local Abbreviation host := (piece_basis_generator D old ot (S h) outer).
Local Abbreviation argument := (piece_basis_generator D insert it a inner).
Local Abbreviation host' := (piece_basis_generator E old' ot' (S h') outer').
Local Abbreviation argument' := (piece_basis_generator E insert' it' a' inner').

Theorem positive_tensor_slot_gray_right_natural :
  (forall k, map host' (f k) = image v (host k)) ->
  (forall l, map argument' (g l) = image v (argument l)) ->
  (forall k, image_arity v (host k) /\ leaves (host k) = length left + Datatypes.S (length right)) ->
  forall i side,
  Permutation (piece_kernel_row E new' nt' (h'+a') nb' n
      (strict_action (slot_gray_right_neighbour E insert' old' new' it' ot' nt' slot' ib' ob'
        outer_distinct' inner_distinct' distinct') n ((inner',outer'),z_target)) i side)
    (flat_map (image v) (piece_kernel_row D new nt (h+a) nb n
      (strict_action (slot_gray_right_neighbour D insert old new it ot nt slot ib ob
        outer_distinct inner_distinct distinct) n ((inner,outer),z)) i side)).
Proof.
  intros image_f image_g arity i side.
  rewrite (slot_gray_right_rows D insert old new it ot nt slot ib ob outer_distinct inner_distinct
    distinct nb n outer inner z left right i side source_slot).
  rewrite (slot_gray_right_rows E insert' old' new' it' ot' nt' slot' ib' ob' outer_distinct' inner_distinct'
    distinct' nb' n outer' inner' z_target (map rho left) (map rho right) i side target_slot).
  assert (formed : Forall (fun p => image_arity v (fst p) /\
    leaves (fst p) = length left + Datatypes.S (length right))
    (map (fun p => (host (snd p),argument (fst p))) (proj1_sig z i side))).
  { apply Forall_map, Forall_forall. intros [k l] _. apply arity. }
  pose proof (positive_tensor_kernel_pairs_insert_first K L M N f g cf cg n z host argument host' argument' v
    image_f image_g i side) as pairs.
  pose proof (image_gray_pair_graft_respects rho v left right _ _ formed fixed
    pairs) as commute.
  cbn [id] in commute. rewrite !map_map in commute. exact commute.
Qed.
End InsertFirst.
End GraySlots.

Section CertifiedTensor.
Context (D E : look) (T U S R S' R' : tree)
  (ambient : planar D T) (target : planar E U)
  (cut_S : connected_subtree S T) (cut_R : connected_subtree R T)
  (cut_S' : connected_subtree S' U) (cut_R' : connected_subtree R' U).
Context (xs ys : list nat) (names : Permutation (tree_vars T) xs)
  (names' : Permutation (tree_vars U) ys) (distinct : NoDup xs) (distinct' : NoDup ys).
Context (rho : nat -> nat) (v : nat -> list gcell) (assignment : planar_assignment D E xs ys rho v).
Context (ins_S : tree_inputs S' = map rho (tree_inputs S)) (out_S : root S' = rho (root S))
  (ins_R : tree_inputs R' = map rho (tree_inputs R)) (out_R : root R' = rho (root R)).
Context (g h : nat)
  (bound_S : g <= length (tree_inputs S)) (bound_S' : g <= length (tree_inputs S'))
  (bound_R : h <= length (tree_inputs R)) (bound_R' : h <= length (tree_inputs R')).
Local Abbreviation st := (proj1 (connected_subtree_properties D T S cut_S) ambient).
Local Abbreviation rt := (proj1 (connected_subtree_properties D T R cut_R) ambient).
Local Abbreviation st' := (proj1 (connected_subtree_properties E U S' cut_S') target).
Local Abbreviation rt' := (proj1 (connected_subtree_properties E U R' cut_R') target).
Local Abbreviation K := (piece_complex D S st g).
Local Abbreviation L := (piece_complex D R rt h).
Local Abbreviation M := (piece_complex E S' st' g).
Local Abbreviation N := (piece_complex E R' rt' h).

Theorem certified_tensor_action_exists
    (outer : piece_components D S st g) (inner : piece_components D R rt h) :
  exists (outer' : piece_components E S' st' g) (inner' : piece_components E R' rt' h)
    (f : dc_basis K -> list (dc_basis M)) (k : dc_basis L -> list (dc_basis N))
    (cf : positive_chain_map K M f) (ck : positive_chain_map L N k),
    (forall a, map (piece_basis_generator E S' st' g outer') (f a) =
        image v (piece_basis_generator D S st g outer a)) /\
    (forall b, map (piece_basis_generator E R' rt' h inner') (k b) =
        image v (piece_basis_generator D R rt h inner b)) /\
    forall n (z : nu (tensor_complex K L) n) i side,
      map (fun p => (piece_basis_generator E S' st' g outer' (fst p),
                     piece_basis_generator E R' rt' h inner' (snd p)))
        (proj1_sig (positive_tensor_transport K L M N f k cf ck n z) i side) =
      image_gray_pairs v (map (fun p => (piece_basis_generator D S st g outer (fst p),
        piece_basis_generator D R rt h inner (snd p))) (proj1_sig z i side)).
Proof.
  destruct (certified_piece_chain_action D E T U S S' ambient target cut_S cut_S' xs ys names names'
    distinct distinct' rho v assignment ins_S out_S g bound_S bound_S' outer) as (outer' & f & cf & hf).
  destruct (certified_piece_chain_action D E T U R R' ambient target cut_R cut_R' xs ys names names'
    distinct distinct' rho v assignment ins_R out_R h bound_R bound_R' inner) as (inner' & k & ck & hk).
  exists outer', inner', f, k, cf, ck. split; [exact hf|]. split; [exact hk|].
  intros n z i side. now apply positive_tensor_kernel_pairs.
Qed.
End CertifiedTensor.

Theorem certified_host_basis_arity D E T S (ambient : planar D T) (cut : connected_subtree S T)
    xs ys (names : Permutation (tree_vars T) xs) (distinct : NoDup xs)
    rho v (assignment : planar_assignment D E xs ys rho v) g
    (component : piece_components D S (proj1 (connected_subtree_properties D T S cut) ambient) g)
    left right X :
  tree_inputs S = left ++ X :: right ->
  forall k : dc_basis (piece_complex D S (proj1 (connected_subtree_properties D T S cut) ambient) g),
    let G := piece_basis_generator D S (proj1 (connected_subtree_properties D T S cut) ambient) g
      component k in
    image_arity v G /\ leaves G = length left + Datatypes.S (length right).
Proof.
  intros inputs k G.
  assert (formed : piece D xs G (tree_inputs S) (root S)).
  { assert (exists c b, generator_realizes_piece D S
      (proj1 (connected_subtree_properties D T S cut) ambient) g G c b) as witness.
    { exists component, k. apply piece_basis_generator_spec.
      exact (connected_subtree_survivors_nodup S T xs cut names distinct). }
    exact (proj1 (proj2 (connected_piece_generator_realization D xs T S ambient
      (proj1 (connected_subtree_properties D T S cut) ambient) g G names distinct cut) witness)). }
  split.
  - exact (proj1 (piece_has_image_arity D xs E ys rho v
      (map_preserving_generators D xs E ys rho v (planar_assignment_maps D E xs ys rho v assignment)))
      _ _ _ formed).
  - rewrite (proj1 (PlanarCellImage.piece_leaf_count D xs) _ _ _ formed), inputs, length_app. reflexivity.
Qed.

Theorem certified_host_edge_images D E T S (ambient : planar D T) (cut : connected_subtree S T)
    xs ys (names : Permutation (tree_vars T) xs)
    rho v (assignment : planar_assignment D E xs ys rho v) left right X :
  tree_inputs S = left ++ X :: right ->
  forall Y, In Y (left ++ right) -> v Y = [GE (rho Y)].
Proof.
  intros at_slot Y occurs.
  assert (input : In Y (tree_inputs S)).
  { rewrite at_slot. apply in_app_or in occurs. apply in_or_app.
    destruct occurs; [now left|now right; right]. }
  assert (known : In Y xs).
  { apply (Permutation_in Y names), (proj2 (connected_subtree_properties D T S cut)).
    now apply tree_inputs_declared. }
  assert (object : D Y = star).
  { apply (proj1 (Forall_forall _ _) (planar_piece_inputs_are_objects D S
      (proj1 (connected_subtree_properties D T S cut) ambient))).
    exact input. }
  destruct (generator_object_image D xs E ys rho v
    (map_preserving_generators D xs E ys rho v (planar_assignment_maps D E xs ys rho v assignment))
    Y known object) as (_ & _ & read). exact read.
Qed.
