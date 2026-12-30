(* Degree-zero declarations are maps and give the same seed in every gap. *)
From Stdlib Require Import Arith.PeanoNat Lia Lists.List Sorting.Permutation.
From CaTTExp.Kernel Require Import Coherence.
From CaTTExp.FreeStructure Require Import DirectedComplex BasisAtoms GlobeComplex Nu PlanarPieces PlanarMaps
  PlanarComplexOrder NuStrictMaps SlotPointUnits.
From CaTTExp.Facts Require Import KernelPieces TreeEnumeration GeneratorGapUniqueness PlanarMapValues PlanarImageRows
  PlanarImageFunctor PlanarSemanticAction PlanarUniformAction PlanarSemanticDiagram
  PlanarDeclarationRows PlanarDeclarationAtom PlanarStructureMaps.
Import ListNotations.

Section Seeds.
Context (D E : look) (T U : tree) (ambient : planar D T) (target : planar E U).
Context (distinct : NoDup (tree_vars T)) (distinct' : NoDup (tree_vars U)).
Context (rho : nat -> nat) (rows : nat -> nat -> bool -> list gcell).
Local Abbreviation structure_map := (planar_structure_map D E T U ambient target distinct' rho).
Local Abbreviation map_action := (structure_map_maps D E T U ambient target distinct' rho).
Local Abbreviation piece_action := (structure_map_pieces D E T U ambient target distinct' rho).
Local Abbreviation typed cut := (proj1 (connected_subtree_properties D T _ cut) ambient).
Local Abbreviation typed' cut := (proj1 (connected_subtree_properties E U _ cut) target).

Record extends_planar_diagram (F : structure_map) : Prop := {
  extends_map_declarations : forall c ins out f f',
    In c (tree_vars T) -> D c = maps (map var ins) (var out) ->
    planar_map_chain D T ins out f = [GN c (map GE ins)] ->
    map_action F ins out f f' ->
    planar_map_chain E U (map rho ins) (rho out) f' = rows c 0 false;
  extends_cell_declarations : forall S V cut cut' g bound bound' n
    (x : connected_piece_cells D T ambient S cut g bound n)
    (y : connected_piece_cells E U target V cut' g bound' n) c,
    tree_inputs V = map rho (tree_inputs S) -> root V = rho (root S) ->
    In c (tree_vars T) ->
    base_of (view (D c)) = Some (map var (tree_inputs S), var (root S)) ->
    all_to (D c) -> 0 < n -> n = levels (D c) ->
    (forall i side, Permutation (semantic_piece_row D T S ambient cut g bound n x i side)
      (declaration_rows (D c) c (tree_inputs S) i side)) ->
    piece_action F S V cut cut' g bound bound' n x y ->
    forall i side, Permutation (semantic_piece_row E U V target cut' g bound' n y i side) (rows c i side)
}.

Theorem structure_maps_agree_on_edges (F G : structure_map) X V
    (cut : connected_subtree (Edge X) T) (cut' : connected_subtree V U)
    (inputs : tree_inputs V = map rho (tree_inputs (Edge X))) (output : root V = rho (root (Edge X)))
    g bound bound' (x : connected_piece_cells D T ambient (Edge X) cut g bound 0)
    (y z : connected_piece_cells E U target V cut' g bound' 0) :
  piece_action F (Edge X) V cut cut' g bound bound' 0 x y ->
  piece_action G (Edge X) V cut cut' g bound bound' 0 x z ->
  piece_cell_equal E V (typed' cut') g bound' 0 y z.
Proof.
  intros _ _.
  assert (declared : In X (tree_vars T)).
  { apply (proj2 (connected_subtree_properties D T (Edge X) cut)). now left. }
  pose proof (planar_root D (Edge X) (typed cut)) as object.
  destruct (structure_map_objects D E T U ambient target distinct' rho F X declared object)
    as (image_declared & image_object).
  pose proof (planar_declared_object_edge E U (tree_vars U) (rho X) target
    (Permutation_refl _) distinct' image_declared image_object) as edge'.
  assert (same : V = Edge (rho X)).
  { eapply (connected_subtree_inputs_unique U V (Edge (rho X))); eassumption. }
  subst V. apply edge_points_unique.
Qed.

Section Corolla.
Context (F G : structure_map) (extends_F : extends_planar_diagram F) (extends_G : extends_planar_diagram G).
Context (P : globe) (pivot X : nat) (ins : list nat).
Local Definition corolla := Vertex P pivot X (map Edge ins).
Context (cut : connected_subtree corolla T).
Local Lemma corolla_inputs : tree_inputs corolla = ins.
Proof.
  unfold corolla. cbn [tree_inputs]. clear -ins. induction ins as [|A tail IH]; [reflexivity|].
  cbn [map tree_inputs flat_map]. now rewrite IH.
Qed.

Local Lemma corolla_globular : globular D pivot (maps (map var ins) (var X)) P.
Proof.
  pose proof (typed cut) as corolla_typed.
  unfold corolla in corolla_typed.
  inversion corolla_typed as [|? ? ? ? _ _ globe _]; subst.
  now rewrite map_map in globe.
Qed.

Local Lemma corolla_declared c : In c (globe_vars P) -> In c (tree_vars T).
Proof.
  intro local. apply (proj2 (connected_subtree_properties D T corolla cut)).
  cbn [corolla tree_vars]. right. apply in_or_app. now left.
Qed.

Context (V : tree) (cut' : connected_subtree V U)
    (inputs : tree_inputs V = map rho (tree_inputs corolla)) (output : root V = rho (root corolla)).
Section Zero.
Context (g : nat) (bound : g <= length (tree_inputs corolla)) (bound' : g <= length (tree_inputs V)).

Local Lemma zero_corolla_atom_agreement
    (x : connected_piece_cells D T ambient corolla cut g bound 0)
    (y z : connected_piece_cells E U target V cut' g bound' 0)
    (a : dc_basis (piece_complex D corolla (typed cut) g)) :
  dc_degree a = 0 ->
  basis_atom (piece_complex D corolla (typed cut) g) a (proj1_sig (snd x)) ->
  piece_action F corolla V cut cut' g bound bound' 0 x y ->
  piece_action G corolla V cut cut' g bound bound' 0 x z ->
  piece_cell_equal E V (typed' cut') g bound' 0 y z.
Proof.
  intros zero atom first second.
  pose proof (connected_subtree_nodup corolla T cut distinct) as unique.
  destruct (corolla_basis_declaration D P pivot X ins corolla_globular (typed cut) unique g (fst x) a)
    as (c & local & name & degree & _).
  change (dc_degree a = levels (D c)) in degree.
  change (piece_basis_generator D corolla (typed cut) g (fst x) a = GN c (map GE ins)) in name.
  destruct (globular_local_faces D pivot (maps (map var ins) (var X)) P corolla_globular c local)
    as [declaration | (A & l & r & declaration & _)].
  2: rewrite zero, declaration in degree; discriminate.
  destruct (map_represents_piece_point_total D T corolla ambient cut g bound (tree_vars T)
    (Permutation_refl _) distinct x) as (f & represents & _).
  assert (source_chain : planar_map_chain D T (tree_inputs corolla) (root corolla) f =
    [GN c (map GE (tree_inputs corolla))]).
  { unfold map_represents_piece_point in represents. rewrite represents.
    unfold piece_point_chain, piece_basis_chain.
    pose proof (atom_top _ _ _ atom false) as top. rewrite zero in top.
    now rewrite top, corolla_inputs, <- name. }
  destruct (structure_map_maps_total D E T U ambient target distinct' rho F _ _ f) as (f' & image_f).
  destruct (structure_map_maps_total D E T U ambient target distinct' rho G _ _ f) as (f'' & image_g).
  assert (source_type : D c = maps (map var (tree_inputs corolla)) (var (root corolla))).
  { rewrite corolla_inputs. exact declaration. }
  pose proof (extends_map_declarations F extends_F c _ _ f f' (corolla_declared c local)
    source_type source_chain image_f) as image_f_chain.
  pose proof (extends_map_declarations G extends_G c _ _ f f'' (corolla_declared c local)
    source_type source_chain image_g) as image_g_chain.
  pose proof (structure_map_points D E T U ambient target distinct' rho F corolla V cut cut' inputs output
    g bound bound' x y f f' represents image_f first) as y_represents.
  pose proof (structure_map_points D E T U ambient target distinct' rho G corolla V cut cut' inputs output
    g bound bound' x z f f'' represents image_g second) as z_represents.
  unfold map_represents_piece_point in y_represents, z_represents.
  rewrite map_to_piece_profile_chain, image_f_chain in y_represents.
  rewrite map_to_piece_profile_chain, image_g_chain in z_represents.
  apply (proj2 (piece_point_chain_equal E U V target cut' (tree_vars U) (Permutation_refl _) distinct'
    g bound' y z)).
  now rewrite <- y_represents, <- z_represents.
Qed.

End Zero.

Theorem structure_maps_agree_on_corolla_atoms g bound bound' n
    (x : connected_piece_cells D T ambient corolla cut g bound n)
    (y z : connected_piece_cells E U target V cut' g bound' n)
    (a : dc_basis (piece_complex D corolla (typed cut) g)) :
  dc_degree a = n ->
  basis_atom (piece_complex D corolla (typed cut) g) a (proj1_sig (snd x)) ->
  piece_action F corolla V cut cut' g bound bound' n x y ->
  piece_action G corolla V cut cut' g bound bound' n x z ->
  piece_cell_equal E V (typed' cut') g bound' n y z.
Proof.
  intros degree atom first second.
  destruct n as [|n].
  - exact (zero_corolla_atom_agreement g bound bound' x y z a degree atom first second).
  - assert (positive : 0 < dc_degree a) by lia.
    pose proof (connected_subtree_nodup corolla T cut distinct) as unique.
    pose proof (local_corolla_positive_basis_gap D P pivot X ins corolla_globular (typed cut) unique g (fst x) a positive)
      as at_pivot.
    subst g.
    destruct (local_corolla_atom_classification D T ambient (tree_vars T) (Permutation_refl _)
      distinct P pivot X ins corolla_globular cut (fst x) a (proj1_sig (snd x)) atom)
      as (c & local & declared_degree & canonical & component & _ & table & canonical_rows).
    change (dc_degree a = levels (D c)) in declared_degree.
    assert (source_rows : forall i side,
      Permutation (semantic_piece_row D T corolla ambient cut pivot bound (S n) x i side)
        (declaration_rows (D c) c (tree_inputs corolla) i side)).
    { intros i side. rewrite corolla_inputs, <- canonical_rows.
      unfold semantic_piece_row, piece_basis_chain. rewrite component.
      apply Permutation_map.
      apply (proj1 (positive_chain_equiv (piece_basis_eq_dec D corolla (typed cut) pivot) _ _)).
      intro test. exact (table i side test). }
    assert (base : base_of (view (D c)) = Some (map var (tree_inputs corolla), var (root corolla))).
    { rewrite corolla_inputs. exact (proj1 (globe_bases D pivot) _ P corolla_globular c local). }
    pose proof (proj1 (KernelPieces.globe_labels_directed D pivot) _ P corolla_globular I c local) as directed.
    assert (dimension : S n = levels (D c)) by lia.
    apply (semantic_piece_rows_determine_cell E U V target cut' (tree_vars U) (Permutation_refl _) distinct').
    intros i side. transitivity (rows c i side).
    + exact (extends_cell_declarations F extends_F corolla V cut cut' pivot bound bound' _ x y c inputs output
        (corolla_declared c local) base directed (Nat.lt_0_succ n) dimension source_rows first i side).
    + symmetry.
      exact (extends_cell_declarations G extends_G corolla V cut cut' pivot bound bound' _ x z c inputs output
        (corolla_declared c local) base directed (Nat.lt_0_succ n) dimension source_rows second i side).
Qed.

End Corolla.
End Seeds.
