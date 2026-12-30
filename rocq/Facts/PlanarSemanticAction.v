(* A certified assignment acts on every map and cell of a named planar piece. *)
From Stdlib Require Import Lists.List Sorting.Permutation.
From CaTTExp.Kernel Require Import Coherence.
From CaTTExp.FreeStructure Require Import DirectedComplex Nu PlanarMaps PlanarPieces PlanarComplexOrder.
From CaTTExp.Facts Require Import GeneratorWord GeneratorGapUniqueness ImageAssociativity PlanarCellImage KernelPieces PlanarMapSubstitution PlanarMapValues
  TypedPieceFillers PlanarImageRows PlanarImageFunctor
  MapPreservingImageAssignment ImageNodeBoundary.
Import ListNotations.

Record planar_assignment D E xs ys rho v : Prop := {
  planar_assignment_maps : map_preserving_generator_image_assignment D xs E ys rho v;
  planar_assignment_boundary : forall c, In c xs -> local_name_image_boundary D E v c
}.

Section Action.
Context (D E : look) (T U S V : tree)
  (ambient : planar D T) (target : planar E U)
  (cut : connected_subtree S T) (cut' : connected_subtree V U).
Context (xs ys : list nat) (names : Permutation (tree_vars T) xs)
  (names' : Permutation (tree_vars U) ys) (distinct : NoDup xs) (distinct' : NoDup ys).
Context (rho : nat -> nat) (v : nat -> list gcell) (certified : planar_assignment D E xs ys rho v).
Context (inputs : tree_inputs V = map rho (tree_inputs S)) (output : root V = rho (root S)).
Context (g : nat) (bound : g <= length (tree_inputs S)) (bound' : g <= length (tree_inputs V)).
Local Abbreviation cells := (connected_piece_cells D T ambient S cut g bound).
Local Abbreviation cells' := (connected_piece_cells E U target V cut' g bound').
Local Abbreviation acts := (planar_piece_action D E T U S V ambient target cut cut' g bound bound' v).
Local Abbreviation typed := (proj1 (connected_subtree_properties D T S cut) ambient).
Local Abbreviation typed' := (proj1 (connected_subtree_properties E U V cut') target).
Local Abbreviation maps := (planar_assignment_maps D E xs ys rho v certified).
Local Abbreviation boundaries := (planar_assignment_boundary D E xs ys rho v certified).

Theorem certified_action_on_piece n (x : cells n) : exists y : cells' n, acts n x y.
Proof.
  destruct (image_piece_cell_at_cut D E T U S ambient target cut xs ys names names'
    distinct distinct' g bound rho v maps boundaries n x V cut' bound' inputs output)
    as (y & exact_rows).
  exists y. intros i side. rewrite exact_rows. reflexivity.
Qed.

Theorem certified_action_functional n (x : cells n) :
  exists y : cells' n, acts n x y /\
  forall z : cells' n, acts n x z -> piece_cell_equal E V typed' g bound' n y z.
Proof.
  destruct (certified_action_on_piece n x) as (y & acted).
  exists y. split; [exact acted|].
  intros z other. eapply planar_piece_action_single_valued; eassumption.
Qed.

Theorem certified_action_compose n k below (x z : cells n) (y w : cells' n)
    (source_match : planar_piece_matches D T S ambient cut g bound n k x z) :
  acts n x y -> acts n z w ->
  exists target_match : planar_piece_matches E U V target cut' g bound' n k y w,
    acts n (planar_piece_compose D T S ambient cut g bound n k below x z source_match)
      (planar_piece_compose E U V target cut' g bound' n k below y w target_match).
Proof.
  intros first second.
  assert (matching : planar_piece_matches E U V target cut' g bound' n k y w).
  { eapply planar_piece_action_matching; eassumption. }
  exists matching. now apply planar_piece_action_composition.
Qed.
End Action.

Theorem certified_action_target_cut_unique U V W ys
    (names : Permutation (tree_vars U) ys) (distinct : NoDup ys)
    (v_cut : connected_subtree V U) (w_cut : connected_subtree W U)
    (inputs : tree_inputs V = tree_inputs W) (output : root V = root W) : V = W.
Proof.
  apply (connected_subtree_inputs_unique U V W); try assumption.
  now apply (Permutation_NoDup (Permutation_sym names)).
Qed.

Definition planar_edge_map D T X (cut : connected_subtree (Edge X) T) :
    planar_map D T [X] X.
Proof.
  refine {| planar_map_tree := Edge X; planar_map_connected := cut;
    planar_map_inputs := eq_refl; planar_map_output := eq_refl;
    planar_map_labels := fun a => a |}.
  intros V occurrence. inversion occurrence.
Defined.

Definition planar_map_action D E T U rho v ins out
    (f : planar_map D T ins out) (h : planar_map E U (map rho ins) (rho out)) : Prop :=
  planar_map_chain E U (map rho ins) (rho out) h =
    flat_map (image v) (planar_map_chain D T ins out f).

Theorem certified_map_action_functional D E T U
    (ambient : planar D T) (target : planar E U) xs ys
    (names : Permutation (tree_vars T) xs) (names' : Permutation (tree_vars U) ys)
    (distinct' : NoDup ys) rho v (certified : planar_assignment D E xs ys rho v)
    ins out (f : planar_map D T ins out) :
  exists h, planar_map_action D E T U rho v ins out f h /\
    forall h', planar_map_action D E T U rho v ins out f h' ->
      planar_map_equal E U (map rho ins) (rho out) h h'.
Proof.
  pose proof (planar_map_chain_sound D T ambient xs names ins out f) as source.
  pose proof (map_image_preserves D E xs ys rho v
    (map_preserving_maps D xs E ys rho v (planar_assignment_maps D E xs ys rho v certified))
    ins out _ source) as formed.
  destruct (planar_map_chain_complete E U target ys names' distinct' _ _ _ formed) as (h & read).
  exists h. split; [exact read|].
  intros h' other. apply (planar_map_chain_equal E U ys names' distinct').
  now rewrite read, other.
Qed.

Theorem certified_map_action_edge D E T U xs ys rho v
    (certified : planar_assignment D E xs ys rho v) X
    (known : In X xs) (object : D X = star)
    (source_edge : connected_subtree (Edge X) T)
    (target_edge : connected_subtree (Edge (rho X)) U) :
  planar_map_action D E T U rho v [X] X (planar_edge_map D T X source_edge)
    (planar_edge_map E U (rho X) target_edge).
Proof.
  destruct (generator_object_image D xs E ys rho v
    (map_preserving_generators D xs E ys rho v (planar_assignment_maps D E xs ys rho v certified))
    X known object) as (_ & _ & value).
  unfold planar_map_action. cbn [planar_map_chain planar_edge_map planar_map_labels planar_map_tree
    relabel flat_map image]. now rewrite value.
Qed.

Theorem certified_assignment_compose D E F xs ys zs rho sigma v w :
  pasting D xs ->
  planar_assignment D E xs ys rho v -> planar_assignment E F ys zs sigma w ->
  planar_assignment D F xs zs (fun a => sigma (rho a)) (compose_image_assignment w v).
Proof.
  intros source [first first_boundary] [second second_boundary]. constructor.
  - now apply (map_preserving_generator_image_assignment_compose D E F xs ys zs rho sigma v w).
  - eapply (local_name_image_boundary_composite D E F xs ys zs rho sigma v w);
      try apply map_preserving_generators; eassumption.
Qed.

Lemma planar_declared_object_edge D T xs X :
  planar D T -> Permutation (tree_vars T) xs -> NoDup xs ->
  In X xs -> D X = star -> connected_subtree (Edge X) T.
Proof.
  intros ambient names distinct declared object.
  assert (piece_X : piece D xs (GE X) [X] X) by now constructor.
  destruct (proj1 (kernel_piece_iff_connected_labels D xs T (GE X) [X] X ambient names distinct)
    piece_X) as (S & connected & _ & _ & labels).
  now inversion labels; subst.
Qed.

Theorem certified_assignment_sends_edges D E T U xs ys rho v
    (target : planar E U) (names' : Permutation (tree_vars U) ys) (distinct' : NoDup ys)
    (certified : planar_assignment D E xs ys rho v) X
    (known : In X xs) (object : D X = star)
    (source_edge : connected_subtree (Edge X) T) :
  exists target_edge : connected_subtree (Edge (rho X)) U,
    planar_map_action D E T U rho v [X] X (planar_edge_map D T X source_edge)
      (planar_edge_map E U (rho X) target_edge).
Proof.
  destruct (generator_object_image D xs E ys rho v
    (map_preserving_generators D xs E ys rho v (planar_assignment_maps D E xs ys rho v certified))
    X known object) as (declared & object' & _).
  exists (planar_declared_object_edge E U ys (rho X) target names' distinct' declared object').
  now apply (certified_map_action_edge D E T U xs ys rho v).
Qed.

Theorem certified_assignment_acts D E T U S
    (ambient : planar D T) (target : planar E U) (cut : connected_subtree S T)
    xs ys (names : Permutation (tree_vars T) xs) (names' : Permutation (tree_vars U) ys)
    (distinct : NoDup xs) (distinct' : NoDup ys)
    rho v (certified : planar_assignment D E xs ys rho v) g bound n
    (x : connected_piece_cells D T ambient S cut g bound n) :
  exists V (cut' : connected_subtree V U) (bound' : g <= length (tree_inputs V)),
    tree_inputs V = map rho (tree_inputs S) /\ root V = rho (root S) /\
    exists y, planar_piece_action D E T U S V ambient target cut cut' g bound bound' v n x y.
Proof.
  destruct (image_piece_cell_exists D E T U S ambient target cut xs ys names names' distinct
    distinct' g bound rho v (planar_assignment_maps D E xs ys rho v certified)
    (planar_assignment_boundary D E xs ys rho v certified) n x)
    as (V & cut' & bound' & inputs & output & y & exact_rows).
  exists V, cut', bound'. split; [exact inputs|]. split; [exact output|].
  exists y. intros i side. rewrite exact_rows. reflexivity.
Qed.
