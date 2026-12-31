From Stdlib Require Import Lists.List Arith.PeanoNat Arith.Peano_dec Sorting.Permutation.
From CaTTExp.Kernel Require Import Coherence.
From CaTTExp.FreeStructure Require Import DirectedComplex BasisAtoms Nu PlanarPieces PlanarMaps
  NuStrictMaps SlotGeometry SlotPlugging SlotConnected SlotGrayAction SlotGeneration SlotGeneratedAtoms
  SlotGeneratedPoints SlotSubcuts.
From CaTTExp.Facts Require Import PlanarStructureMapFacts.
From CaTTExp.Facts Require Import ConnectedSlotImages PlanarStructureMaps PlanarTypingProofs PlanarUniformAction PlanarMapValues PlanarImageFunctor.
Import ListNotations.
Local Open Scope nat_scope.

Section Uniqueness.
Context (D E : look) (T U : tree) (ambient : planar D T) (target : planar E U)
  (distinct : NoDup (tree_vars T)) (distinct' : NoDup (tree_vars U)) (rho : nat -> nat).
Context (F G : planar_structure_map D E T U ambient target distinct' rho).
Local Abbreviation reads := (structure_map_pieces D E T U ambient target distinct' rho).
Local Abbreviation strict := (structure_map_pieces_strict D E T U ambient target distinct' rho).
Local Abbreviation aligned M := (piece_action_at_gaps D E T U ambient target (reads M)).
Local Abbreviation typed cut := (proj1 (connected_subtree_properties D T _ cut) ambient).
Local Abbreviation typed' cut := (proj1 (connected_subtree_properties E U _ cut) target).
Local Abbreviation cells cut := (connected_piece_cells D T ambient _ cut).
Local Abbreviation cells' cut := (connected_piece_cells E U target _ cut).

Definition common_piece_image_at S V cut cut' g g' bound bound' same n
    (x : cells cut g bound n) : Prop :=
  exists y : cells' cut' g' bound' n,
    aligned F S V cut cut' g g' bound bound' same n x y /\
    aligned G S V cut cut' g g' bound bound' same n x y.

Definition common_piece_image S cut g bound n (x : cells cut g bound n) : Prop :=
  forall V (cut' : connected_subtree V U),
    tree_inputs V = map rho (tree_inputs S) -> root V = rho (root S) ->
    forall g' bound' (same : g = g'),
      common_piece_image_at S V cut cut' g g' bound bound' same n x.

Local Lemma common_image_transport S V cut cut' g g' g'' bound bound' bound'' same same' n
    (x : cells cut g bound n) :
  common_piece_image_at S V cut cut' g g' bound bound' same n x ->
  common_piece_image_at S V cut cut' g g'' bound bound'' same' n x.
Proof.
  destruct same, same'. replace bound'' with bound' by apply Peano_dec.le_unique. exact (fun image => image).
Qed.

Local Lemma aligned_relation_strict M S V cut cut'
    (inputs : tree_inputs V = map rho (tree_inputs S)) (output : root V = rho (root S)) g g' bound bound' same :
  strict_component_relation (aligned M S V cut cut' g g' bound bound' same).
Proof. destruct same. exact (strict M S V cut cut' inputs output g bound bound'). Qed.

Theorem common_image_from_agreement S (cut : connected_subtree S T) g bound n
    (x : cells cut g bound n) :
  (forall V (cut' : connected_subtree V U) bound' y z,
    reads F S V cut cut' g bound bound' n x y ->
    reads G S V cut cut' g bound bound' n x z ->
    tree_inputs V = map rho (tree_inputs S) -> root V = rho (root S) ->
    component_equal y z) ->
  common_piece_image S cut g bound n x.
Proof.
  intros agree V cut' inputs output g' bound' same. destruct same.
  pose proof (strict F S V cut cut' inputs output g bound bound') as strict_F.
  pose proof (strict G S V cut cut' inputs output g bound bound') as strict_G.
  destruct (rel_total strict_F n x) as (y & F_y).
  destruct (rel_total strict_G n x) as (z & G_z).
  assert (equal : component_equal y z) by (eapply (agree V cut'); eassumption).
  exists y. split; [exact F_y|].
  eapply (rel_respects strict_G); [split; [reflexivity|apply table_eq_refl]| |exact G_z].
  destruct equal as [components tables]. split; [symmetry; exact components|now apply table_eq_sym].
Qed.

Local Lemma common_image_agreement S V cut cut'
    (inputs : tree_inputs V = map rho (tree_inputs S)) (output : root V = rho (root S)) g bound bound' n
    (x : cells cut g bound n) y z :
  common_piece_image S cut g bound n x ->
  reads F S V cut cut' g bound bound' n x y ->
  reads G S V cut cut' g bound bound' n x z ->
  component_equal y z.
Proof.
  intros common F_y G_z. destruct (common V cut' inputs output g bound' eq_refl) as (u & F_u & G_u).
  destruct (rel_single_valued (strict F S V cut cut' inputs output g bound bound') n x y u F_y F_u) as [yc yr].
  destruct (rel_single_valued (strict G S V cut cut' inputs output g bound bound') n x u z G_u G_z) as [zc zr].
  split; [congruence|eapply table_eq_trans; eassumption].
Qed.

Section Seeds.
Context (edge_seeds : forall X (cut : connected_subtree (Edge X) T) g bound
    (x : cells cut g bound 0), common_piece_image (Edge X) cut g bound 0 x).
Context (corolla_seeds : forall P pivot Y ins
    (cut : connected_subtree (Vertex P pivot Y (map Edge ins)) T) g bound n
    (x : cells cut g bound n) a,
    dc_degree a = n ->
    basis_atom (piece_complex D _ (typed cut) g) a (proj1_sig (snd x)) ->
    common_piece_image (Vertex P pivot Y (map Edge ins)) cut g bound n x).

Local Lemma common_image_equal S cut g bound n (x y : cells cut g bound n) :
  component_equal x y ->
  common_piece_image S cut g bound n x -> common_piece_image S cut g bound n y.
Proof.
  intros equal image V cut' inputs output g' bound' same.
  destruct (image V cut' inputs output g' bound' same) as (z & F_z & G_z).
  exists z. split.
  - eapply (rel_respects (aligned_relation_strict F S V cut cut' inputs output g g' bound bound' same));
      [exact equal|now split; [|apply table_eq_refl]|exact F_z].
  - eapply (rel_respects (aligned_relation_strict G S V cut cut' inputs output g g' bound bound' same));
      [exact equal|now split; [|apply table_eq_refl]|exact G_z].
Qed.

Local Lemma common_image_graft insert old new ic oc nc (slot : slot_context insert old new)
    od id nd og ob n (x : cells oc og ob n) ig ib m (y : cells ic ig ib m)
    ng nb k (z : cells nc ng nb k) :
  common_piece_image old oc og ob n x ->
  common_piece_image insert ic ig ib m y ->
  geometric_atom_graft D insert old new (typed ic) (typed oc) (typed nc) slot od id nd
    og ob n x ig ib m y ng nb k z ->
  common_piece_image new nc ng nb k z.
Proof.
  intros img_x img_y graft new' nc' ni nr ng' nb' output_gap.
  destruct (structure_map_cut_total D E T U ambient target distinct' rho F old oc)
    as (old' & oc' & oi & orr).
  destruct (structure_map_cut_total D E T U ambient target distinct' rho F insert ic)
    as (insert' & ic' & ii & ir).
  destruct (corresponding_slot_of_image_cuts E U rho insert old new insert' old' new' slot
    target distinct' oc' ic' nc' oi ii ni orr ir nr) as (slot' & index).
  pose proof (eq_sym index) as at_slot.
  pose (width := eq_sym (eq_trans (f_equal (@length nat) ii) (length_map rho (tree_inputs insert)))).
  pose proof (structure_map_plugs D E T U ambient target distinct' rho F
    insert old new insert' old' new' ic oc nc ic' oc' nc' ii oi ni ir orr nr
    slot slot' at_slot od id nd) as (F_outer & F_inner & F_left & F_right).
  pose proof (structure_map_plugs D E T U ambient target distinct' rho G
    insert old new insert' old' new' ic oc nc ic' oc' nc' ii oi ni ir orr nr
    slot slot' at_slot od id nd) as (G_outer & G_inner & G_left & G_right).
  destruct graft as [og ob n x ig ib y nb|og ob x ig ib m y nb|
    ob n x ib m y nb|ob n x ib m y nb].
  - assert (ob' : og <= length (tree_inputs old')) by now rewrite oi, length_map.
    assert (ib' : ig <= length (tree_inputs insert')) by now rewrite ii, length_map.
    pose proof (outer_image_bound _ _ _ slot' og ob') as out_bound.
    destruct (img_x old' oc' oi orr og ob' eq_refl) as (x' & fx & gx).
    destruct (img_y insert' ic' ii ir ig ib' eq_refl) as (y' & fy & gy).
    eapply common_image_transport.
    eexists. split; [exact (F_outer og ob ob' ig ib ib' nb out_bound n x y x' y' fx fy)|
      exact (G_outer og ob ob' ig ib ib' nb out_bound n x y x' y' gx gy)].
  - assert (ob' : og <= length (tree_inputs old')) by now rewrite oi, length_map.
    assert (ib' : ig <= length (tree_inputs insert')) by now rewrite ii, length_map.
    pose proof (inner_image_bound _ _ _ slot' ig ib') as out_bound.
    destruct (img_x old' oc' oi orr og ob' eq_refl) as (x' & fx & gx).
    destruct (img_y insert' ic' ii ir ig ib' eq_refl) as (y' & fy & gy).
    eapply common_image_transport.
    eexists. split; [exact (F_inner og ob ob' ig ib ib' nb out_bound m x y x' y' fx fy)|
      exact (G_inner og ob ob' ig ib ib' nb out_bound m x y x' y' gx gy)].
  - assert (ob' : slot_input_index slot' <= length (tree_inputs old')) by now rewrite index, oi, length_map.
    assert (ib' : 0 <= length (tree_inputs insert')) by apply Nat.le_0_l.
    assert (out_bound : slot_input_index slot' <= length (tree_inputs new')) by now rewrite index, ni, length_map.
    destruct (img_x old' oc' oi orr _ ob' at_slot) as (x' & fx & gx).
    destruct (img_y insert' ic' ii ir 0 ib' eq_refl) as (y' & fy & gy).
    destruct (F_left ob ob' ib ib' nb out_bound) as (HF & _ & tensor_F & glue_F).
    destruct (G_left ob ob' ib ib' nb out_bound) as (HG & _ & tensor_G & glue_G).
    pose proof (glue_F _ _ _ (tensor_F n m x y x' y' fx fy)) as F_result.
    pose proof (glue_G _ _ _ (tensor_G n m x y x' y' gx gy)) as G_result.
    eapply common_image_transport.
    eexists. split; [exact F_result|exact G_result].
  - assert (ob' : S (slot_input_index slot') <= length (tree_inputs old')) by now rewrite index, oi, length_map.
    assert (ib' : length (tree_inputs insert') <= length (tree_inputs insert')) by apply Nat.le_refl.
    assert (out_bound : slot_input_index slot' + length (tree_inputs insert') <= length (tree_inputs new'))
      by now rewrite index, <- width, ni, length_map.
    destruct (img_x old' oc' oi orr _ ob' (f_equal S at_slot)) as (x' & fx & gx).
    destruct (img_y insert' ic' ii ir _ ib' width) as (y' & fy & gy).
    destruct (F_right ob ob' ib ib' nb out_bound) as (HF & _ & tensor_F & glue_F).
    destruct (G_right ob ob' ib ib' nb out_bound) as (HG & _ & tensor_G & glue_G).
    pose proof (glue_F _ _ _ (tensor_F m n y x y' x' fy fx)) as F_result.
    pose proof (glue_G _ _ _ (tensor_G m n y x y' x' gy gx)) as G_result.
    eapply common_image_transport.
    eexists. split; [exact F_result|exact G_result].
Qed.

Local Definition align_piece_typing S p q g bound n (same_typing : p = q)
    (x : piece_cells D S p g bound n) : piece_cells D S q g bound n :=
  match same_typing with eq_refl => x end.

Local Theorem generated_common_image S p g bound n (x : piece_cells D S p g bound n) :
  slot_generated D S p g bound n x ->
  forall (cut : connected_subtree S T) (same_typing : p = typed cut),
    common_piece_image S cut g bound n (align_piece_typing S p (typed cut) g bound n same_typing x).
Proof.
  intro gen.
  induction gen as [X p g b x|P pivot Y ins p g b n x a degree atom|
    insert old new it ot nt slot od id nd og ob n x ig ib m y ng nb k z
      built_x IH_x built_y IH_y graft|
    S p g bound n x y built IH equal]; intros cut typing.
  - subst p. apply edge_seeds.
  - subst p. eapply corolla_seeds; eassumption.
  - subst nt.
    destruct (slot_plug_connected_sources insert old new T (slot_context_plug slot) cut) as (oc & ic).
    assert (old_typing : ot = typed oc) by apply planar_proof_unique.
    assert (insert_typing : it = typed ic) by apply planar_proof_unique.
    subst ot it.
    eapply (common_image_graft insert old new ic oc cut slot od id nd);
      [apply (IH_x oc eq_refl)|apply (IH_y ic eq_refl)|exact graft].
  - subst p. eapply common_image_equal; [exact equal|apply (IH cut eq_refl)].
Qed.

Theorem planar_structure_maps_agree_on_piece_cells S V cut cut'
    (inputs : tree_inputs V = map rho (tree_inputs S)) (output : root V = rho (root S)) g bound bound' n
    (x : cells cut g bound n) y z :
  reads F S V cut cut' g bound bound' n x y ->
  reads G S V cut cut' g bound bound' n x z ->
  component_equal y z.
Proof.
  apply (connected_piece_strict_relations_agree D T ambient S cut g bound
    (reads F S V cut cut' g bound bound') (reads G S V cut cut' g bound bound')
    (strict F S V cut cut' inputs output g bound bound') (strict G S V cut cut' inputs output g bound bound')
    (tree_vars T) (Permutation_refl _) distinct).
  intros parts basis rows atom fy gz F_acts G_acts.
  eapply (common_image_agreement S V cut cut' inputs output g bound bound' _ _ _ _); [|exact F_acts|exact G_acts].
  exact (generated_common_image S (typed cut) g bound _ _
    (every_piece_atom_generated D S (typed cut) g bound basis rows parts atom
      (connected_subtree_nodup S T cut distinct)) cut eq_refl).
Qed.

Theorem planar_structure_maps_agree_on_maps ins out (f : planar_map D T ins out)
    (h k : planar_map E U (map rho ins) (rho out)) :
  structure_map_maps D E T U ambient target distinct' rho F ins out f h ->
  structure_map_maps D E T U ambient target distinct' rho G ins out f k ->
  planar_map_equal E U (map rho ins) (rho out) h k.
Proof.
  destruct f as [S cut si so label zero]. subst ins out.
  intros F_f G_f.
  pose (f := Build_planar_map D T (tree_inputs S) (root S) S cut eq_refl eq_refl label zero).
  pose proof (Nat.le_0_l (length (tree_inputs S))) as bound.
  destruct (piece_point_represents_map_total D T S ambient cut 0 bound
    (tree_vars T) (Permutation_refl _) distinct f) as (p & represents & _).
  destruct (structure_map_cut_total D E T U ambient target distinct' rho F S cut)
    as (V & cut' & inputs & output).
  pose proof (Nat.le_0_l (length (tree_inputs V))) as bound'.
  destruct (rel_total (strict F S V cut cut' inputs output 0 bound bound') 0 p) as (y & F_y).
  destruct (rel_total (strict G S V cut cut' inputs output 0 bound bound') 0 p) as (z & G_z).
  pose proof (planar_structure_maps_agree_on_piece_cells S V cut cut' inputs output 0 bound bound' 0
    p y z F_y G_z) as same.
  pose proof (structure_map_points D E T U ambient target distinct' rho F S V cut cut'
    inputs output 0 bound bound' p y f h represents F_f F_y) as h_rep.
  pose proof (structure_map_points D E T U ambient target distinct' rho G S V cut cut'
    inputs output 0 bound bound' p z f k represents G_f G_z) as k_rep.
  unfold map_represents_piece_point in h_rep, k_rep.
  rewrite map_to_piece_profile_chain in h_rep, k_rep.
  apply (proj2 (planar_map_chain_equal E U (tree_vars U) (Permutation_refl _) distinct' _ _ h k)).
  rewrite h_rep, k_rep.
  exact (semantic_rows_respect_piece_equal E U V target cut' 0 bound' 0 y z same 0 false).
Qed.
End Seeds.
End Uniqueness.
