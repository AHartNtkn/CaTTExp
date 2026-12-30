(* The identity case of Theorem 10.1 for planar pieces and their kernel chains. *)
From Stdlib Require Import Lists.List Sorting.Permutation Arith.PeanoNat.
From CaTTExp.Kernel Require Import Coherence.
From CaTTExp.FreeStructure Require Import DirectedComplex Nu PlanarPieces PlanarComplexOrder.
From CaTTExp.Facts Require Import CellChecks ChainCorrespondence
  GeneratorGapUniqueness GeneratorWord KernelPieces PieceFillers.
Import ListNotations.

Local Lemma chain_identity D xs g Xs Z k a b :
  NoDup xs -> pasting D xs ->
  Forall (fun X => In X xs) Xs -> In Z xs ->
  Permutation a b ->
  exactly_one (is_cell D xs g Xs Z (S k) a b) [].
Proof.
  intros distinct pasted inputs output equal. split.
  - exact (conj inputs (conj output (conj (Forall_nil _) equal))).
  - intros z (_ & _ & allowed & balance).
    enough (z = []) by now subst z.
    apply (positive_chain_zero_boundary D xs g Xs Z k z distinct pasted allowed).
    apply Permutation_app_inv_r with (l := a).
    eapply Permutation_trans; [exact balance|].
    apply Permutation_app_head. now symmetry.
Qed.

Section ConnectedPiece.
Context (D : look) (T cut : tree) (ambient : planar D T) (connected : connected_subtree cut T).
Context (xs : list nat) (names : Permutation (tree_vars T) xs) (distinct : NoDup xs).
Context (g : nat) (valid_gap : g <= length (tree_inputs cut)).

Local Abbreviation typed := (proj1 (connected_subtree_properties D T cut connected) ambient).
Local Abbreviation K := (piece_complex D cut typed g).
Local Abbreviation cells := (connected_piece_cells D T ambient cut connected g valid_gap).

Local Definition realizes component basis G :=
  generator_realizes_piece D cut typed g G component basis.

Section ChainRepresentatives.
Context (component : piece_components D cut typed g) (k : nat) (x y : nu K k)
  (a b : list gcell).
Context (source : Forall2 (realizes component) (proj1_sig x k false) a)
  (target : Forall2 (realizes component) (proj1_sig y k false) b).
Context (equal_values : nu_equal K k x y).

Local Lemma equal_value_chains : Permutation a b.
Proof.
  assert (basis_unique : forall basis basis' G,
    realizes component basis G -> realizes component basis' G -> basis = basis').
  { intros basis basis' G left right.
    exact (proj2 (generator_realization_unique_pair D cut typed g G component basis
      component basis' left right)). }
  assert (generator_unique : forall basis G G',
    realizes component basis G -> realizes component basis G' -> G = G').
  { intros basis G G'. exact (generator_realization_unique_generator D cut typed g G G'
      component basis). }
  apply (proj1 (related_chain_permutation_iff (realizes component) basis_unique generator_unique
    _ _ _ _ source target)).
  apply (positive_chain_equiv (piece_basis_eq_dec D cut typed g)).
  exact (equal_values k false).
Qed.

Local Lemma tree_declared : incl (tree_vars cut) xs.
Proof.
  intros X belongs. apply (Permutation_in X names).
  exact (proj2 (connected_subtree_properties D T cut connected) X belongs).
Qed.

Local Lemma unique_empty_chain :
  exactly_one (is_cell D xs g (tree_inputs cut) (root cut) (S k) a b) [].
Proof.
  apply chain_identity.
  - exact distinct.
  - now exists T.
  - apply Forall_forall. intros X belongs. apply tree_declared.
    now apply tree_inputs_declared.
  - apply tree_declared, root_declared.
  - exact equal_value_chains.
Qed.

Local Abbreviation left_cell := ((component, x) : cells k).
Local Abbreviation right_cell := ((component, y) : cells k).
Local Abbreviation identity := ((component, nu_identity K k x) : cells (S k)).
Local Abbreviation fills := (piece_cell_filler D cut typed g valid_gap k left_cell right_cell).

Local Lemma connected_piece_identity_from_chains :
  fills identity /\
  forall w : cells (S k), fills w ->
    piece_cell_equal D cut typed g valid_gap (S k) w identity.
Proof.
  assert (identity_fills : fills identity).
  { split; [reflexivity|]. split; [reflexivity|].
    split.
    - exact (face_top K k _ false (proj2_sig x)).
    - eapply table_eq_trans; [exact (face_top K k _ true (proj2_sig x))|exact equal_values]. }
  split; [exact identity_fills|].
  assert (parallel : parallel_below K k (proj1_sig x) (proj1_sig y)).
  { intros i s f _. exact (equal_values i s f). }
  destruct (proj2 (connected_piece_unique_filler_iff D T cut ambient connected xs names
    distinct g valid_gap component k x y a b source target []) (conj parallel unique_empty_chain))
    as (chosen & _ & _ & unique).
  intros w filling.
  destruct (unique w filling) as [w_component w_table].
  destruct (unique identity identity_fills) as [identity_component identity_table].
  split; [congruence|].
  eapply table_eq_trans; [apply table_eq_sym; exact w_table|exact identity_table].
Qed.

(* When the endpoints of a directed type have these values, the kernel's
   witness is the empty top chain of the identity just proved. *)
Theorem equal_piece_values_the_cell A t u :
  base_of (view A) = Some (map var (tree_inputs cut), var (root cut)) ->
  levels A = k ->
  value_of D xs t a -> value_of D xs u b ->
  the_cell D xs (cell To g A t u) [].
Proof.
  intros base dimension left_value right_value.
  eapply one_cell; [exact base|exact left_value|exact right_value|].
  rewrite dimension. exact unique_empty_chain.
Qed.
End ChainRepresentatives.

Theorem connected_piece_identity k (x y : cells k) :
  piece_cell_equal D cut typed g valid_gap k x y ->
  let identity : cells (S k) := (fst x, nu_identity K k (snd x)) in
  piece_cell_filler D cut typed g valid_gap k x y identity /\
  forall w : cells (S k), piece_cell_filler D cut typed g valid_gap k x y w ->
    piece_cell_equal D cut typed g valid_gap (S k) w identity.
Proof.
  destruct x as [component x], y as [other y].
  intros [same_components equal]. cbn [fst] in same_components. subst other.
  pose proof (connected_subtree_survivors_nodup cut T xs connected names distinct) as cut_distinct.
  pose proof (piece_basis_chain_spec D cut typed g component
    (proj1_sig x k false) cut_distinct) as source.
  pose proof (piece_basis_chain_spec D cut typed g component
    (proj1_sig y k false) cut_distinct) as target.
  exact (connected_piece_identity_from_chains component k x y _ _ source target equal).
Qed.
(* The geometric identity and the named kernel witness use the same endpoints. *)
Theorem connected_piece_identity_the_cell k (x y : cells k) A t u :
  piece_cell_equal D cut typed g valid_gap k x y ->
  base_of (view A) = Some (map var (tree_inputs cut), var (root cut)) ->
  levels A = k ->
  value_of D xs t (PlanarRowReadout.kernel_top D T cut ambient connected g valid_gap k x) ->
  value_of D xs u (PlanarRowReadout.kernel_top D T cut ambient connected g valid_gap k y) ->
  let identity : cells (S k) := (fst x, nu_identity K k (snd x)) in
  piece_cell_filler D cut typed g valid_gap k x y identity /\
  (forall w : cells (S k), piece_cell_filler D cut typed g valid_gap k x y w ->
    piece_cell_equal D cut typed g valid_gap (S k) w identity) /\
  PlanarRowReadout.kernel_top D T cut ambient connected g valid_gap (S k) identity = [] /\
  the_cell D xs (cell To g A t u) [].
Proof.
  intros equal base dimension source_value target_value.
  destruct (connected_piece_identity k x y equal) as [fills unique].
  split; [exact fills|]. split; [exact unique|].
  split.
  - unfold PlanarRowReadout.kernel_top, nu_identity. cbn [fst snd proj1_sig].
    destruct (proj2_sig (snd x)) as [_ _ _ _ above].
    rewrite above by apply Nat.lt_succ_diag_r.
    reflexivity.
  - destruct x as [component x], y as [other y].
    destruct equal as [same equal]. cbn [fst] in same. subst other.
    apply (equal_piece_values_the_cell component k x y _ _
      (PieceFillers.kernel_top_spec D T cut ambient connected xs names distinct g valid_gap k (component, x))
      (PieceFillers.kernel_top_spec D T cut ambient connected xs names distinct g valid_gap k (component, y))
      equal A t u base dimension source_value target_value).
Qed.
End ConnectedPiece.

(* At the object level the identity is the single-edge map, of degree zero. *)
Theorem object_identity_the_cell D xs X :
  NoDup xs -> pasting D xs -> In X xs -> D X = star ->
  the_cell D xs (maps [var X] (var X)) [GE X].
Proof.
  intros distinct (T & ambient & names) declared object.
  assert (edge : piece D xs (GE X) [X] X) by now constructor.
  destruct (proj1 (kernel_piece_iff_connected_labels D xs T (GE X) [X] X
    ambient names distinct) edge) as (cut & connected & _ & _ & labels).
  inversion labels; subst.
  apply (one_map D xs [X] X [GE X]). split.
  - now exists (GE X).
  - intros z (G & -> & formed & _).
    apply (proj1 (piece_on_connected_subtree D xs T (Edge X) G ambient names distinct connected))
      in formed.
    inversion formed. reflexivity.
Qed.
