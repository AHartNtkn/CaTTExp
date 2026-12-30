(* A connected source component has a single target component. *)
From Stdlib Require Import Lists.List Sorting.Permutation.
From CaTTExp.Kernel Require Import Coherence.
From CaTTExp.FreeStructure Require Import DirectedComplex Nu BasisAtoms PlanarPieces PlanarComplexOrder.
From CaTTExp.Facts Require Import GeneratorGapUniqueness PlanarImageRows PlanarImageFunctor
  PlanarSemanticAction.
Import ListNotations.

Definition zero_points_connected (K : directed_complex) : Prop :=
  forall P : nu K 0 -> Prop,
    (forall x y, nu_equal K 0 x y -> P x -> P y) ->
    (forall z : nu K 1, P (nu_face K 1 0 false z) <-> P (nu_face K 1 0 true z)) ->
    forall x y, P x -> P y.

Section Localization.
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
Context (component : piece_components D S typed g).
Local Abbreviation points' := (connected_piece_cells E U target V cut' g bound' 0).
Local Abbreviation acts := (planar_piece_action D E T U S V ambient target cut cut' g bound bound' v).
Local Abbreviation total := (certified_action_on_piece D E T U S V ambient target cut cut'
  xs ys names names' distinct distinct' rho v assignment inputs output g bound bound').
Local Abbreviation unique := (planar_piece_action_single_valued D E T U S V ambient target cut cut'
  g bound bound' v ys names' distinct').

Theorem localized_images_of_source_points component' :
  zero_points_connected K ->
  forall p q, acts 0 (component,p) q -> fst q = component' ->
  forall x, exists y : points', acts 0 (component,x) y /\ fst y = component'.
Proof.
  intros connected p q acted fixed x.
  set (P := fun x : nu K 0 => exists y : points', acts 0 (component,x) y /\ fst y = component').
  refine (connected P _ _ p x _); [| |now exists q].
  - intros a b same (y & image & component_y).
    exists y. split; [|exact component_y].
    eapply planar_piece_action_extensional; [| |exact image].
    + split; [reflexivity|exact same].
    + split; [reflexivity|apply table_eq_refl].
  - intros edge. destruct (total 1 (component,edge)) as (edge' & image_edge).
    pose proof (planar_piece_action_faces D E T U S V ambient target cut cut' g bound bound' v
      1 0 false (component,edge) edge' image_edge) as source.
    pose proof (planar_piece_action_faces D E T U S V ambient target cut cut' g bound bound' v
      1 0 true (component,edge) edge' image_edge) as destination.
    split; intros (y & image & component_y).
    + exists (planar_piece_face E U V target cut' g bound' 1 0 true edge').
      split; [exact destination|].
      destruct (unique _ _ _ _ source image) as [same _].
      now transitivity (fst y).
    + exists (planar_piece_face E U V target cut' g bound' 1 0 false edge').
      split; [exact source|].
      destruct (unique _ _ _ _ destination image) as [same _].
      now transitivity (fst y).
Qed.

Theorem localized_images_of_source_basis component' :
  zero_points_connected K ->
  forall p q, acts 0 (component,p) q -> fst q = component' ->
  forall a : dc_basis K, exists bs,
    Forall2 (fun b G => generator_realizes_piece E V typed' g G component' b)
      bs (image v (piece_basis_generator D S typed g component a)).
Proof.
  intros connected p q point_action fixed a.
  assert (distinct_S : NoDup (tree_vars S)).
  { exact (connected_subtree_survivors_nodup S T xs cut names distinct). }
  destruct (piece_complex_unital_basis D S typed g distinct_S a) as (rows & atom).
  set (x := exist (nu_cell K (dc_degree a)) rows (atom_cell K a rows atom)).
  destruct (image_piece_cell_at_cut D E T U S ambient target cut xs ys names names' distinct distinct'
    g bound rho v (planar_assignment_maps D E xs ys rho v assignment)
    (planar_assignment_boundary D E xs ys rho v assignment) _ (component,x) V cut' bound' inputs output)
    as (y & exact_rows).
  assert (acted : acts _ (component,x) y) by (intros i side; rewrite exact_rows; reflexivity).
  destruct (localized_images_of_source_points component' connected p q point_action fixed
    (nu_face K (dc_degree a) 0 false x)) as (y0 & zero_acted & zero_fixed).
  pose proof (planar_piece_action_faces D E T U S V ambient target cut cut'
    g bound bound' v (dc_degree a) 0 false (component,x) y acted) as face_acted.
  destruct (unique _ _ _ _ face_acted zero_acted) as [components _].
  change (fst y = fst y0) in components. rewrite zero_fixed in components.
  exists (proj1_sig (snd y) (dc_degree a) false).
  pose proof (PlanarImageRows.semantic_row_relation E U V target cut' ys names' distinct'
    g bound' _ y (dc_degree a) false) as related.
  rewrite exact_rows in related.
  unfold image_piece_row, semantic_piece_row in related. cbn [fst snd] in related.
  unfold x in related. cbn [proj1_sig] in related.
  rewrite (atom_top K a rows atom false) in related.
  cbn [piece_basis_chain map flat_map] in related. rewrite app_nil_r, components in related.
  exact related.
Qed.
End Localization.
