(* Component certificates recover the intrinsic planar piece relations. *)
From Stdlib Require Import Lists.List Sorting.Permutation.
From CaTTExp.Kernel Require Import Coherence.
From CaTTExp.FreeStructure Require Import DirectedComplex Nu NuStrictMaps PositiveTransport
  StrictPositiveRelations PlanarPieces SlotLabels.
From CaTTExp.Facts Require Import GeneratorGapUniqueness PlanarImageRows PlanarImageFunctor PlanarSemanticAction
  PlanarPositivePlugImage CertifiedGrayTensorAction CertifiedConnectedGrayPlug.
Import ListNotations.

Section Pieces.
Context (D E : look) (T U S V : tree) (ambient : planar D T) (target : planar E U)
  (cut : connected_subtree S T) (cut' : connected_subtree V U).
Context (xs ys : list nat) (names : Permutation (tree_vars T) xs)
  (names' : Permutation (tree_vars U) ys) (distinct : NoDup xs) (distinct' : NoDup ys).
Context (rho : nat -> nat) (v : nat -> list gcell) (certified : planar_assignment D E xs ys rho v).
Context (inputs : tree_inputs V = map rho (tree_inputs S)) (output : root V = rho (root S)).
Context (g g' : nat) (bound : g <= length (tree_inputs S)) (bound' : g' <= length (tree_inputs V)).
Context (aligned : g = g').
Local Abbreviation st := (proj1 (connected_subtree_properties D T S cut) ambient).
Local Abbreviation vt := (proj1 (connected_subtree_properties E U V cut') target).
Local Abbreviation A := (piece_components D S st g).
Local Abbreviation B := (piece_components E V vt g').
Local Abbreviation K := (piece_complex D S st g).
Local Abbreviation L := (piece_complex E V vt g').
Local Definition row_action n (x : component_cells A K n) (y : component_cells B L n) :=
  plug_rows_are_images v (semantic_piece_row D T S ambient cut g bound n x)
    (semantic_piece_row E U V target cut' g' bound' n y).

Definition semantic_positive_certificate : positive_component_certificate A K B L :=
  fun a b f => forall k,
    map (piece_basis_generator E V vt g' b) (f k) =
      image v (piece_basis_generator D S st g a k).

Theorem semantic_positive_certificate_total a :
  exists b f, positive_chain_map K L f /\ semantic_positive_certificate a b f.
Proof.
  unfold semantic_positive_certificate. subst g'. exact (certified_piece_chain_action D E T U S V ambient target cut cut'
    xs ys names names' distinct distinct' rho v certified inputs output g bound bound' a).
Qed.

Local Lemma positive_certificate_reads n a b f preserves (x : nu K n) :
  semantic_positive_certificate a b f ->
  row_action n (a,x) (b, positive_transport_nu K L f preserves n x).
Proof.
  apply (positive_transport_realizes_piece_action D E T U S V ambient target cut cut'
    g g' bound bound' v n a b f preserves x).
Qed.

Local Lemma generator_read_injective c (a b : dc_basis L) :
  piece_basis_generator E V vt g' c a = piece_basis_generator E V vt g' c b -> a = b.
Proof.
  intros same.
  assert (distinct_V : NoDup (tree_vars V)).
  { exact (connected_subtree_survivors_nodup V U ys cut' names' distinct'). }
  pose proof (piece_basis_generator_spec E V vt g' c a distinct_V) as read_a.
  pose proof (piece_basis_generator_spec E V vt g' c b distinct_V) as read_b.
  rewrite same in read_a.
  exact (proj2 (generator_realization_unique_pair E V vt g' _ c a c b read_a read_b)).
Qed.

Theorem semantic_positive_certificate_unique a b b' f k :
  positive_chain_map K L f -> positive_chain_map K L k ->
  semantic_positive_certificate a b f -> semantic_positive_certificate a b' k ->
  b = b' /\ forall c, f c = k c.
Proof.
  intros cf ck first second.
  set (reference := snd (piece_reference_point D S st g bound a)).
  pose proof (positive_certificate_reads 0 a b f cf reference first) as u.
  pose proof (positive_certificate_reads 0 a b' k ck reference second) as w.
  assert (same : b = b').
  { exact (proj1 (piece_rows_commuting_square_unique D E T U S V ambient target cut cut'
      ys names' distinct' g g' bound bound' v _ _ _ _ u w)). }
  split; [exact same|].
  subst b'. intros c.
  assert (same_row : map (piece_basis_generator E V vt g' b) (f c) =
    map (piece_basis_generator E V vt g' b) (k c)).
  { now rewrite first, second. }
  revert same_row. generalize (f c), (k c).
  induction l as [|p ps IH]; intros [|q qs] equal; try discriminate; [reflexivity|].
  injection equal as head tail. f_equal; [now apply (generator_read_injective b)|now apply IH].
Qed.

Theorem semantic_positive_relation_strict :
  strict_component_relation (positive_component_relation semantic_positive_certificate).
Proof.
  apply positive_component_relation_strict.
  - exact semantic_positive_certificate_total.
  - exact semantic_positive_certificate_unique.
Qed.

Theorem semantic_positive_relation_iff n (x : component_cells A K n) (y : component_cells B L n) :
  positive_component_relation semantic_positive_certificate n x y <-> row_action n x y.
Proof.
  destruct x as [a x]. split.
  - intros (b & f & cf & cert & graph).
    intros i side.
    transitivity (semantic_piece_row E U V target cut' g' bound' n
      (b, positive_transport_nu K L f cf n x) i side).
    + symmetry. eapply semantic_rows_respect_piece_equal. exact graph.
    + exact (positive_certificate_reads n a b f cf x cert i side).
  - intros acted.
    destruct (semantic_positive_certificate_total a) as (b & f & cf & cert).
    exists b, f, cf. split; [exact cert|].
    pose proof (positive_certificate_reads n a b f cf x cert) as chosen.
    exact (piece_rows_commuting_square_unique D E T U S V ambient target cut cut'
      ys names' distinct' g g' bound bound' v n (a,x) _ _ chosen acted).
Qed.
End Pieces.
