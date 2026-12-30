From Stdlib Require Import Arith.PeanoNat Lists.List Sorting.Permutation ZArith.BinInt ZArith.Znat Lia.
From CaTTExp.Kernel Require Import Coherence.
From CaTTExp.FreeStructure Require Import DirectedComplex Nu BasisAtoms ComplexOrder NuGeneration
  PlanarPieces PlanarComplexOrder TensorAtoms TensorComposition TensorTables.

Definition component_cells (A : Type) K n := (A * nu K n)%type.
Definition component_equal {A K n} (x y : component_cells A K n) :=
  fst x = fst y /\ nu_equal K n (snd x) (snd y).

Record strict_component_map (A : Type) K (B : Type) L := {
  strict_action : forall n, component_cells A K n -> component_cells B L n;
  strict_respects : forall n x y, component_equal x y ->
    component_equal (strict_action n x) (strict_action n y);
  strict_faces : forall n k s (x : component_cells A K n), (k <= n)%nat ->
    component_equal (strict_action k (fst x, nu_face K n k s (snd x)))
      (fst (strict_action n x), nu_face L n k s (snd (strict_action n x)));
  strict_identities : forall n (x : component_cells A K n),
    component_equal (strict_action (S n) (fst x, nu_identity K n (snd x)))
      (fst (strict_action n x), nu_identity L n (snd (strict_action n x)));
  strict_composition : forall n k (below : (k < n)%nat) a (x y : nu K n)
    (matching : matches K k (proj1_sig x) (proj1_sig y)),
    let fx := strict_action n (a, x) in
    let fy := strict_action n (a, y) in
    let composite := strict_action n (a, nu_compose K n k below x y matching) in
    fst composite = fst fx /\ fst fx = fst fy /\
    matches L k (proj1_sig (snd fx)) (proj1_sig (snd fy)) /\
    table_eq L (proj1_sig (snd composite))
      (compose L k (proj1_sig (snd fx)) (proj1_sig (snd fy)))
}.
Arguments strict_action {A K B L} _ _ _.
Arguments strict_respects {A K B L} _ _ _ _ _.
Arguments strict_identities {A K B L} _ _ _.
Arguments strict_composition {A K B L} _ _ _ _ _ _ _ _.

Local Lemma component_equal_sym A K n (x y : component_cells A K n) :
  component_equal x y -> component_equal y x.
Proof. intros [component rows]. split; [symmetry; exact component|now apply table_eq_sym]. Qed.

Local Lemma component_equal_trans A K n (x y z : component_cells A K n) :
  component_equal x y -> component_equal y z -> component_equal x z.
Proof. intros [a b] [c d]. split; [congruence|eapply table_eq_trans; eassumption]. Qed.

(* A relational graph gives a strict map without choosing representatives
   of the target cells modulo component_equal. *)
Definition component_relation (A : Type) K (B : Type) L :=
  forall n, component_cells A K n -> component_cells B L n -> Prop.

Record strict_component_relation {A K B L} (R : component_relation A K B L) : Prop := {
  rel_total : forall n x, exists y, R n x y;
  rel_single_valued : forall n x y z, R n x y -> R n x z -> component_equal y z;
  rel_respects : forall n x x' y y', component_equal x x' -> component_equal y y' ->
    R n x y -> R n x' y';
  rel_faces : forall n k s x y, (k <= n)%nat -> R n x y ->
    R k (fst x, nu_face K n k s (snd x)) (fst y, nu_face L n k s (snd y));
  rel_identities : forall n x y, R n x y ->
    R (S n) (fst x, nu_identity K n (snd x)) (fst y, nu_identity L n (snd y));
  rel_composition : forall n k (below : (k < n)%nat) a (x y : nu K n)
    (meeting : matches K k (proj1_sig x) (proj1_sig y)) u v,
    R n (a,x) u -> R n (a,y) v ->
    exists match_uv : matches L k (proj1_sig (snd u)) (proj1_sig (snd v)),
      fst u = fst v /\
      R n (a, nu_compose K n k below x y meeting)
        (fst u, nu_compose L n k below (snd u) (snd v) match_uv)
}.
Arguments rel_total {A K B L R} _ _ _.
Arguments rel_single_valued {A K B L R} _ _ _ _ _ _ _.
Arguments rel_respects {A K B L R} _ _ _ _ _ _ _ _ _.
Arguments rel_identities {A K B L R} _ _ _ _ _.
Arguments rel_composition {A K B L R} _ _ _ _ _ _ _ _ _ _ _ _.

Local Lemma component_equal_refl A K n (x : component_cells A K n) : component_equal x x.
Proof. split; [reflexivity|apply table_eq_refl]. Qed.

Definition strict_map_graph {A K B L} (F : strict_component_map A K B L)
    : component_relation A K B L :=
  fun n x y => component_equal (strict_action F n x) y.

Theorem strict_map_graph_strict A K B L (F : strict_component_map A K B L) :
  strict_component_relation (strict_map_graph F).
Proof.
  constructor; unfold strict_map_graph.
  - intros n x. exists (strict_action F n x). apply component_equal_refl.
  - intros n x y z same_y same_z.
    exact (component_equal_trans _ _ _ _ _ _ (component_equal_sym _ _ _ _ _ same_y) same_z).
  - intros n x x' y y' same_x same_y original.
    eapply component_equal_trans; [apply component_equal_sym, strict_respects; exact same_x|].
    eapply component_equal_trans; eassumption.
  - intros n k s x y below [component rows].
    eapply component_equal_trans; [apply strict_faces; exact below|].
    split; [exact component|now apply face_respects].
  - intros n x y equal.
    eapply component_equal_trans; [apply strict_identities|exact equal].
  - intros n k below a x y meeting u v [components_u rows_u] [components_v rows_v].
    destruct (strict_composition F n k below a x y meeting)
      as (same_composite & same_parts & matched & rows_composite).
    assert (match_uv : matches L k (proj1_sig (snd u)) (proj1_sig (snd v))).
    { unfold matches in *.
      eapply table_eq_trans; [apply table_eq_sym, face_respects; exact rows_u|].
      eapply table_eq_trans; [exact matched|now apply face_respects]. }
    exists match_uv. split.
    + exact (eq_trans (eq_sym components_u) (eq_trans same_parts components_v)).
    + split; [exact (eq_trans same_composite components_u)|].
      eapply table_eq_trans; [exact rows_composite|].
      now apply compose_respects.
Qed.

Section RelationExtensionality.
Context {A B : Type} {K L : directed_complex}
  (F G : component_relation A K B L)
  (strict_F : strict_component_relation F) (strict_G : strict_component_relation G).
Context (on_atoms : forall a b x (atom : basis_atom K b x) y z,
  F (dc_degree b) (a, exist _ x (atom_cell _ _ _ atom)) y ->
  G (dc_degree b) (a, exist _ x (atom_cell _ _ _ atom)) z ->
  component_equal y z).

Local Lemma relation_promoted_atom_agreement n a b x (atom : basis_atom K b x)
   (bound : (dc_degree b <= n)%nat) (cell : nu_cell K n x) y z :
  F n (a, exist _ x cell) y -> G n (a, exist _ x cell) z -> component_equal y z.
Proof.
  revert cell y z. induction bound as [|n bound IH]; intros cell y z left right.
  - eapply (on_atoms a b x atom).
    + eapply (rel_respects strict_F); [|apply component_equal_refl|exact left].
      split; [reflexivity|apply table_eq_refl].
    + eapply (rel_respects strict_G); [|apply component_equal_refl|exact right].
      split; [reflexivity|apply table_eq_refl].
  - assert (previous : nu_cell K n x).
    { constructor; try solve [eapply nu_grade; eassumption |
        eapply nu_augment; eassumption | eapply nu_boundary; eassumption].
      - intro f. destruct (Nat.eq_dec (dc_degree b) n) as [same|different].
        + rewrite <- same. exact (nu_top _ _ _ (atom_cell _ _ _ atom) f).
        + unfold row. rewrite !(nu_truncate _ _ _ (atom_cell _ _ _ atom)) by lia. reflexivity.
      - intros i s higher. apply (nu_truncate _ _ _ (atom_cell _ _ _ atom)). lia. }
    destruct (rel_total strict_F n (a, exist _ x previous)) as (y' & F_y').
    destruct (rel_total strict_G n (a, exist _ x previous)) as (z' & G_z').
    pose proof (rel_identities strict_F _ _ _ F_y') as F_id.
    pose proof (rel_identities strict_G _ _ _ G_z') as G_id.
    assert (same_input : component_equal (a, nu_identity K n (exist _ x previous))
      (a, exist _ x cell)) by (split; [reflexivity|apply table_eq_refl]).
    eapply component_equal_trans.
    + eapply (rel_single_valued strict_F); [exact left|].
      eapply (rel_respects strict_F); [exact same_input|apply component_equal_refl|exact F_id].
    + eapply component_equal_trans with (y := (fst z', nu_identity L n (snd z'))).
      * destruct (IH previous y' z' F_y' G_z') as [same_component same_table].
        now split.
      * eapply (rel_single_valued strict_G); [|exact right].
        eapply (rel_respects strict_G); [exact same_input|apply component_equal_refl|exact G_id].
Qed.

Theorem strict_component_relations_agree decide :
  unital_basis K -> strongly_loop_free K decide ->
  forall n x y z, F n x y -> G n x z -> component_equal y z.
Proof.
  intros unital strong n [a [x cell]].
  set (P := fun t => forall (c : nu_cell K n t) y z,
    F n (a, exist _ t c) y -> G n (a, exist _ t c) z -> component_equal y z).
  apply (nu_atom_induction_strong K decide n P unital strong); try exact cell.
  - intros t u equal property valid y z left right.
    assert (valid_t : nu_cell K n t).
    { assert (perm : forall i s, Permutation (t i s) (u i s)).
      { intros i s. apply (Permutation_count_occ decide). intro b.
        specialize (equal i s (fun c => if decide c b then 1%Z else 0%Z)).
        unfold row in equal. rewrite !evaluate_positive_occ in equal. lia. }
      constructor.
      - intros i s. exact (Permutation_Forall (Permutation_sym (perm i s)) (nu_grade _ _ _ valid i s)).
      - intros s. rewrite equal. apply (nu_augment _ _ _ valid).
      - intros i s f. rewrite !equal. apply (nu_boundary _ _ _ valid).
      - intros f. rewrite !equal. apply (nu_top _ _ _ valid).
      - intros i s higher. apply Permutation_nil. apply Permutation_sym.
        rewrite <- (nu_truncate _ _ _ valid i s higher). apply perm. }
    assert (same : component_equal (a, exist _ u valid) (a, exist _ t valid_t)).
    { split; [reflexivity|now apply table_eq_sym]. }
    eapply (property valid_t y z).
    + eapply (rel_respects strict_F); [exact same|apply component_equal_refl|exact left].
    + eapply (rel_respects strict_G); [exact same|apply component_equal_refl|exact right].
  - intros b t bound atom valid. exact (relation_promoted_atom_agreement n a b t atom bound valid).
  - intros k y z below cy cz matching agree_y agree_z valid f g F_comp G_comp.
    set (Y := exist (nu_cell K n) y cy).
    set (Z := exist (nu_cell K n) z cz).
    destruct (rel_total strict_F n (a,Y)) as (fy & F_y).
    destruct (rel_total strict_F n (a,Z)) as (fz & F_z).
    destruct (rel_total strict_G n (a,Y)) as (gy & G_y).
    destruct (rel_total strict_G n (a,Z)) as (gz & G_z).
    destruct (rel_composition strict_F n k below a Y Z matching fy fz F_y F_z) as (fm & _ & F_composed).
    destruct (rel_composition strict_G n k below a Y Z matching gy gz G_y G_z) as (gm & _ & G_composed).
    assert (same_input : component_equal (a, nu_compose K n k below Y Z matching)
      (a, exist _ (compose K k y z) valid)) by (split; [reflexivity|apply table_eq_refl]).
    destruct (agree_y cy fy gy F_y G_y) as [yc yr].
    destruct (agree_z cz fz gz F_z G_z) as [_ zr].
    eapply component_equal_trans.
    + eapply (rel_single_valued strict_F); [exact F_comp|].
      eapply (rel_respects strict_F); [exact same_input|apply component_equal_refl|exact F_composed].
    + eapply component_equal_trans with
        (y := (fst gy, nu_compose L n k below (snd gy) (snd gz) gm)).
      * split; [exact yc|now apply compose_respects].
      * eapply (rel_single_valued strict_G); [|exact G_comp].
        eapply (rel_respects strict_G); [exact same_input|apply component_equal_refl|exact G_composed].
Qed.
End RelationExtensionality.

Theorem strict_component_maps_agree {A B : Type} {K L : directed_complex}
    (F G : strict_component_map A K B L)
    (on_atoms : forall a b x (atom : basis_atom K b x),
      component_equal (strict_action F (dc_degree b) (a, exist _ x (atom_cell _ _ _ atom)))
                      (strict_action G (dc_degree b) (a, exist _ x (atom_cell _ _ _ atom)))) decide :
  unital_basis K -> strongly_loop_free K decide ->
  forall n x, component_equal (strict_action F n x) (strict_action G n x).
Proof.
  intros unital strong n x.
  refine (strict_component_relations_agree (strict_map_graph F) (strict_map_graph G)
    (strict_map_graph_strict A K B L F) (strict_map_graph_strict A K B L G) _ decide unital strong n x
    (strict_action F n x) (strict_action G n x) _ _).
  - intros a b t atom u v left right.
    eapply component_equal_trans; [apply component_equal_sym; exact left|].
    eapply component_equal_trans; [apply on_atoms|exact right].
  - apply component_equal_refl.
  - apply component_equal_refl.
Qed.

Definition component_tensor {A B K L} n m (x : component_cells A K n)
    (y : component_cells B L m) : component_cells (A * B) (tensor_complex K L) (n+m) :=
  ((fst x, fst y), nu_tensor K L n m (snd x) (snd y)).

Definition strict_tensor_extension {A B C D K L M N}
    (F : component_relation A K C M) (G : component_relation B L D N)
    (H : component_relation (A * B) (tensor_complex K L) (C * D) (tensor_complex M N)) : Prop :=
  forall n m x y u v, F n x u -> G m y v ->
    H (n+m)%nat (component_tensor n m x y) (component_tensor n m u v).

Theorem strict_tensor_extensions_agree {A B C D K L M N}
    (F : component_relation A K C M) (G : component_relation B L D N)
    (H J : component_relation (A * B) (tensor_complex K L) (C * D) (tensor_complex M N))
    (strict_F : strict_component_relation F) (strict_G : strict_component_relation G)
    (strict_H : strict_component_relation H) (strict_J : strict_component_relation J)
    decide :
  unital_basis K -> unital_basis L ->
  strongly_loop_free (tensor_complex K L) decide ->
  strict_tensor_extension F G H -> strict_tensor_extension F G J ->
  forall n x y z, H n x y -> J n x z -> component_equal y z.
Proof.
  intros unital_K unital_L strong extends_H extends_J.
  refine (strict_component_relations_agree H J strict_H strict_J _ decide
    (tensor_unital_basis K L unital_K unital_L) strong).
  intros [a b] [k l] t atom y z H_y J_z.
  destruct (unital_K k) as (s & atom_k).
  destruct (unital_L l) as (r & atom_l).
  set (x := (a, exist (nu_cell K (dc_degree k)) s (atom_cell K k s atom_k))).
  set (w := (b, exist (nu_cell L (dc_degree l)) r (atom_cell L l r atom_l))).
  destruct (rel_total strict_F _ x) as (u & F_u).
  destruct (rel_total strict_G _ w) as (v & G_v).
  pose proof (extends_H _ _ x w u v F_u G_v) as H_tensor.
  pose proof (extends_J _ _ x w u v F_u G_v) as J_tensor.
  assert (same : component_equal (component_tensor (dc_degree k) (dc_degree l) x w)
    ((a,b), exist _ t (atom_cell _ _ _ atom))).
  { split; [reflexivity|]. unfold nu_equal.
    change (table_eq (tensor_complex K L) (tensor_table K L s r) t).
    eapply basis_atom_unique; [exact decide|apply tensor_basis_atom; eassumption|exact atom]. }
  eapply component_equal_trans.
  - eapply (rel_single_valued strict_H); [exact H_y|].
    eapply (rel_respects strict_H); [exact same|apply component_equal_refl|exact H_tensor].
  - eapply (rel_single_valued strict_J); [|exact J_z].
    eapply (rel_respects strict_J); [exact same|apply component_equal_refl|exact J_tensor].
Qed.

Section ConnectedPieces.
Context D T (typed : planar D T) S (connected : connected_subtree S T) g
  (bound : (g <= length (tree_inputs S))%nat).
Local Abbreviation piece_typed := (proj1 (connected_subtree_properties D T S connected) typed).
Local Abbreviation K := (piece_complex D S piece_typed g).
Local Abbreviation A := (piece_components D S piece_typed g).
Context {B : Type} {L : directed_complex} (F G : strict_component_map A K B L).

Theorem connected_piece_strict_maps_agree xs
    (survivors : Permutation (tree_vars T) xs) :
  NoDup xs ->
  (forall a b x (atom : basis_atom K b x),
    component_equal (strict_action F (dc_degree b) (a, exist _ x (atom_cell _ _ _ atom)))
                    (strict_action G (dc_degree b) (a, exist _ x (atom_cell _ _ _ atom)))) ->
  forall n (x : connected_piece_cells D T typed S connected g bound n),
    component_equal (strict_action F n x) (strict_action G n x).
Proof.
  intros distinct generators.
  apply (strict_component_maps_agree F G generators (piece_basis_eq_dec D S piece_typed g)).
  - exact (connected_piece_complex_unital_basis D T typed S connected g xs survivors distinct).
  - exact (connected_piece_complex_strongly_loop_free D T typed S connected g xs survivors distinct).
Qed.

End ConnectedPieces.

Section ConnectedPieceRelations.
Context D T (typed : planar D T) S (connected : connected_subtree S T) g
  (bound : (g <= length (tree_inputs S))%nat).
Local Abbreviation piece_typed := (proj1 (connected_subtree_properties D T S connected) typed).
Local Abbreviation K := (piece_complex D S piece_typed g).
Local Abbreviation A := (piece_components D S piece_typed g).
Context {B : Type} {L : directed_complex} (F G : component_relation A K B L)
  (strict_F : strict_component_relation F) (strict_G : strict_component_relation G).

Theorem connected_piece_strict_relations_agree xs
    (survivors : Permutation (tree_vars T) xs) :
  NoDup xs ->
  (forall a b x (atom : basis_atom K b x) y z,
    F (dc_degree b) (a, exist _ x (atom_cell _ _ _ atom)) y ->
    G (dc_degree b) (a, exist _ x (atom_cell _ _ _ atom)) z ->
    component_equal y z) ->
  forall n (x : connected_piece_cells D T typed S connected g bound n) y z,
    F n x y -> G n x z -> component_equal y z.
Proof.
  intros distinct atoms.
  exact (strict_component_relations_agree F G strict_F strict_G atoms
    (piece_basis_eq_dec D S piece_typed g)
    (connected_piece_complex_unital_basis D T typed S connected g xs survivors distinct)
    (connected_piece_complex_strongly_loop_free D T typed S connected g xs survivors distinct)).
Qed.
End ConnectedPieceRelations.
