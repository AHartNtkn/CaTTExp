(* Kernel chains and actual ν fillers of a connected planar piece. *)
From Stdlib Require Import Bool.Bool Lists.List Sorting.Permutation.
From CaTTExp.Kernel Require Import Coherence.
From CaTTExp.Checker Require Import Decide.
From CaTTExp.FreeStructure Require Import DirectedComplex Nu ChainFillers PlanarPieces PlanarComplexOrder.
From CaTTExp.Facts Require Import CellChecks ChainCorrespondence GeneratorGapUniqueness KernelPieces.
From CaTTExp.Facts Require Import KernelChainBridge PieceBoundary.
From CaTTExp.FreeStructure Require Export PlanarRowReadout.
Import ListNotations.

Section ConnectedPieceFillers.
Context (D : look) (T cut : tree) (ambient : planar D T) (connected : connected_subtree cut T).
Context (xs : list nat) (survivors : Permutation (tree_vars T) xs) (distinct : NoDup xs).
Context (g : nat) (valid_gap : g <= length (tree_inputs cut)).

Local Abbreviation typed := (proj1 (connected_subtree_properties D T cut connected) ambient).
Local Abbreviation K := (piece_complex D cut typed g).
Local Abbreviation components := (piece_components D cut typed g).
Local Abbreviation cells := (connected_piece_cells D T ambient cut connected g valid_gap).

Local Definition realizes (component : components) (a : dc_basis K) G :=
  generator_realizes_piece D cut typed g G component a.

Local Lemma piece_distinct : NoDup (tree_vars cut).
Proof. exact (connected_subtree_survivors_nodup cut T xs connected survivors distinct). Qed.

Local Lemma piece_declared : incl (tree_vars cut) xs.
Proof.
  intros name occurs. apply (Permutation_in name survivors).
  exact (proj2 (connected_subtree_properties D T cut connected) name occurs).
Qed.

Local Lemma component_boundary component b G :
  realizes component b G -> generator_boundary_matches D K (realizes component) b G.
Proof.
  intro realized.
  destruct (piece_boundary_occurrences D cut typed g G component b piece_distinct realized)
    as (faces & permuted & paired).
  eapply occurrence_matching_boundary;
    [exact (piece_basis_eq_dec D cut typed g)|exact permuted|].
  eapply Forall2_impl; [|exact paired]. now intros [sign H] [c coefficient].
Qed.

Local Lemma component_shape component b G :
  realizes component b G -> piece D xs G (tree_inputs cut) (root cut) /\ stands D g 0 G.
Proof.
  intro realized.
  apply (proj2 (connected_piece_generator_realization D xs T cut ambient typed g G
    survivors distinct connected)).
  now exists component, b.
Qed.

Local Lemma component_grade component b G : realizes component b G -> dc_degree b = degree D G.
Proof.
  intro realized.
  exact (proj2 (proj2 (generator_realization_facts D cut typed g G component b realized))).
Qed.

Local Lemma basis_unique component b b' G :
  realizes component b G -> realizes component b' G -> b = b'.
Proof.
  intros left right.
  exact (proj2 (generator_realization_unique_pair D cut typed g G component b component b' left right)).
Qed.

Local Lemma generator_unique component b G G' :
  realizes component b G -> realizes component b G' -> G = G'.
Proof. apply generator_realization_unique_generator. Qed.

Context (component : components) (k : nat) (x y : nu K k) (a b : list gcell).
Context (source : Forall2 (realizes component) (proj1_sig x k false) a)
  (target : Forall2 (realizes component) (proj1_sig y k false) b).

Local Abbreviation forms := (is_cell D xs g (tree_inputs cut) (root cut) (S k) a b).
Local Abbreviation common_rows := (parallel_below K k (proj1_sig x) (proj1_sig y)).
Local Abbreviation left_cell := ((component, x) : cells k).
Local Abbreviation right_cell := ((component, y) : cells k).
Local Abbreviation fills := (piece_cell_filler D cut typed g valid_gap k left_cell right_cell).
Local Definition top_of (w : cells (S k)) := (proj1_sig (snd w) (S k) false).

Local Lemma fixed_chain_bridge c z :
  Forall2 (realizes component) c z ->
  ((exists w : nu K (S k), nu_filler K k x y w /\ proj1_sig w (S k) false = c) <->
   common_rows /\ forms z).
Proof.
  intro related.
  eapply related_kernel_filler_iff;
    [exact (piece_basis_eq_dec D cut typed g)|apply basis_unique|apply generator_unique|
     apply component_boundary|apply component_shape|apply component_grade| | |
     exact source|exact target|exact related].
  - apply Forall_forall. intros name occurs. apply piece_declared. now apply tree_inputs_declared.
  - apply piece_declared, root_declared.
Qed.

Local Lemma solution_in_component z : forms z ->
  exists bs, Forall2 (realizes component) bs z.
Proof.
  intro formed.
  eapply (kernel_solution_stays_in_component D xs g (tree_inputs cut) (root cut) k K
    realizes (piece_components_eq_dec D cut typed g));
    [| |apply component_boundary|exact distinct| |exact source|exact target|exact formed].
  - intros G [shape [_ in_gap]].
    exact (proj1 (connected_piece_generator_realization D xs T cut ambient typed g G
      survivors distinct connected) (conj shape in_gap)).
  - intros c c' b' b'' G left right.
    exact (proj1 (generator_realization_unique_pair D cut typed g G c b' c' b'' left right)).
  - exists T. now split.
Qed.

Theorem connected_piece_filler_iff z :
  (exists w : cells (S k), fills w /\ Forall2 (realizes component) (top_of w) z) <->
  common_rows /\ forms z.
Proof.
  split.
  - intros ([c w] & (_ & _ & filling) & related).
    apply (proj1 (fixed_chain_bridge _ _ related)).
    exists w. now split.
  - intros [parallel formed].
    destruct (solution_in_component z formed) as (bs & related).
    destruct (proj2 (fixed_chain_bridge bs z related) (conj parallel formed))
      as (w & filling & top).
    exists (component,w). split.
    + split; [reflexivity|]. split; [reflexivity|exact filling].
    + unfold top_of. cbn [snd]. now rewrite top.
Qed.

Local Lemma filler_realizes_chain w :
  fills w -> exists z, Forall2 (realizes component) (top_of w) z /\ forms z.
Proof.
  intros filling.
  set (z := piece_basis_chain D cut typed g component (top_of w)).
  assert (related : Forall2 (realizes component) (top_of w) z) by
    (apply piece_basis_chain_spec; exact piece_distinct).
  exists z. split; [exact related|].
  apply (proj1 (connected_piece_filler_iff z)). now exists w.
Qed.

Local Lemma related_fillers_equal w w' z z' :
  fills w -> fills w' ->
  Forall2 (realizes component) (top_of w) z ->
  Forall2 (realizes component) (top_of w') z' ->
  (piece_cell_equal D cut typed g valid_gap (S k) w w' <-> Permutation z z').
Proof.
  intros [w_fixed [_ w_fill]] [w'_fixed [_ w'_fill]] related related'.
  unfold piece_cell_equal. rewrite (nu_fillers_equal_iff_top_permutation K (piece_basis_eq_dec D cut typed g)
    k x y (snd w) (snd w') w_fill w'_fill).
  rewrite (related_chain_permutation_iff (realizes component) (basis_unique component)
    (generator_unique component) _ _ _ _ related related').
  split; [now intros [_ same]|].
  intro same. split; [now rewrite w_fixed, w'_fixed|exact same].
Qed.

Theorem connected_piece_unique_filler_iff z :
  (exists w : cells (S k), fills w /\ Forall2 (realizes component) (top_of w) z /\
    forall w', fills w' -> piece_cell_equal D cut typed g valid_gap (S k) w w') <->
  common_rows /\ exactly_one forms z.
Proof.
  split.
  - intros (w & filling & related & unique).
    destruct (proj1 (connected_piece_filler_iff z) ltac:(now exists w)) as [parallel formed].
    split; [exact parallel|]. split; [exact formed|].
    intros z' other.
    destruct (proj2 (connected_piece_filler_iff z') (conj parallel other))
      as (w' & filled & related').
    apply (proj1 (related_fillers_equal w w' z z' filling filled related related')).
    now apply unique.
  - intros [parallel [formed unique]].
    destruct (proj2 (connected_piece_filler_iff z) (conj parallel formed))
      as (w & filling & related).
    exists w. split; [exact filling|]. split; [exact related|].
    intros w' filled.
    destruct (filler_realizes_chain w' filled) as (z' & related' & other).
    apply (proj2 (related_fillers_equal w w' z z' filling filled related related')).
    now apply unique.
Qed.

Local Abbreviation check_parallel :=
  (parallel_below_b K (piece_basis_eq_dec D cut typed g) k (proj1_sig x) (proj1_sig y)).

Local Definition has_filler_from_chains_b : bool :=
  check_parallel &&
    match find_cells D xs g (tree_inputs cut) (root cut) (S k) a b with
    | [] => false
    | _ :: _ => true
    end.

Local Lemma has_filler_from_chains_b_spec :
  has_filler_from_chains_b = true <-> exists w : cells (S k), fills w.
Proof.
  assert (parallel_spec : check_parallel = true <-> common_rows).
  { apply parallel_below_b_spec. }
  assert (search_spec :
    (match find_cells D xs g (tree_inputs cut) (root cut) (S k) a b with
     | [] => false
     | _ :: _ => true
     end) = true <-> exists z, forms z).
  { rewrite <- find_cells_nonempty.
    - destruct (find_cells D xs g (tree_inputs cut) (root cut) (S k) a b);
        split; congruence.
    - exact distinct.
    - exists T. now split. }
  unfold has_filler_from_chains_b. rewrite andb_true_iff, parallel_spec, search_spec.
  split.
  - intros [parallel [z formed]].
    destruct (proj2 (connected_piece_filler_iff z) (conj parallel formed))
      as (w & filling & _).
    now exists w.
  - intros [w filling]. split.
    + apply (nu_filler_parallel K k x y (snd w)). exact (proj2 (proj2 filling)).
    + destruct (filler_realizes_chain w filling) as (z & _ & formed). now exists z.
Qed.

Local Definition has_unique_filler_from_chains_b : bool :=
  check_parallel &&
    match find_cell D xs g (tree_inputs cut) (root cut) (S k) a b with
    | Some _ => true
    | None => false
    end.

Local Lemma has_unique_filler_from_chains_b_spec :
  has_unique_filler_from_chains_b = true <->
  exists w : cells (S k), fills w /\
    forall w', fills w' -> piece_cell_equal D cut typed g valid_gap (S k) w w'.
Proof.
  assert (pasted : pasting D xs) by (exists T; now split).
  unfold has_unique_filler_from_chains_b.
  rewrite andb_true_iff, parallel_below_b_spec.
  split.
  - intros [parallel accepted].
    destruct (find_cell D xs g (tree_inputs cut) (root cut) (S k) a b) as [z|] eqn:found;
      [|discriminate].
    apply find_cell_sound in found; [|exact distinct|exact pasted].
    destruct (proj2 (connected_piece_unique_filler_iff z) (conj parallel found))
      as (w & filling & _ & unique).
    now exists w.
  - intros (w & filling & unique).
    destruct (filler_realizes_chain w filling) as (z & related & _).
    destruct (proj1 (connected_piece_unique_filler_iff z) ltac:(now exists w))
      as [parallel single].
    destruct (find_cell_complete D xs g (tree_inputs cut) (root cut) k a b distinct pasted z single)
      as (out & found & _).
    now rewrite found.
Qed.

End ConnectedPieceFillers.

Section DecideConnectedPieceFillers.
Context (D : look) (T cut : tree) (ambient : planar D T) (connected : connected_subtree cut T).
Context (xs : list nat) (survivors : Permutation (tree_vars T) xs) (distinct : NoDup xs).
Context (g : nat) (valid_gap : g <= length (tree_inputs cut)) (k : nat).

Local Abbreviation typed := (proj1 (connected_subtree_properties D T cut connected) ambient).
Local Abbreviation K := (piece_complex D cut typed g).
Local Abbreviation cells := (connected_piece_cells D T ambient cut connected g valid_gap).
Local Abbreviation fills := (piece_cell_filler D cut typed g valid_gap k).

Local Lemma kernel_top_spec (x : cells k) :
  Forall2 (realizes D T cut ambient connected g (fst x))
    (proj1_sig (snd x) k false) (kernel_top D T cut ambient connected g valid_gap k x).
Proof.
  apply piece_basis_chain_spec.
  exact (connected_subtree_survivors_nodup cut T xs connected survivors distinct).
Qed.

Local Definition check_same_component
    (check : nu K k -> nu K k -> list gcell -> list gcell -> bool)
    (x y : cells k) : bool :=
  if piece_components_eq_dec D cut typed g (fst x) (fst y)
  then check (snd x) (snd y) (kernel_top D T cut ambient connected g valid_gap k x) (kernel_top D T cut ambient connected g valid_gap k y)
  else false.

Local Lemma different_components_have_no_filler (x y : cells k) :
  fst x <> fst y -> forall w : cells (S k), ~ fills x y w.
Proof.
  intros different w [from_x [from_y _]]. apply different. now rewrite <- from_x, from_y.
Qed.

Definition connected_piece_has_filler_b : cells k -> cells k -> bool :=
  check_same_component (has_filler_from_chains_b D T cut ambient connected xs g k).

Theorem connected_piece_has_filler_b_spec x y :
  connected_piece_has_filler_b x y = true <-> exists w : cells (S k), fills x y w.
Proof.
  unfold connected_piece_has_filler_b, check_same_component.
  destruct x as [component x], y as [component' y]; cbn [fst snd].
  destruct (piece_components_eq_dec D cut typed g component component') as [<-|different].
  - apply has_filler_from_chains_b_spec; [exact survivors|exact distinct| |].
    + exact (kernel_top_spec (component, x)).
    + exact (kernel_top_spec (component, y)).
  - split; [discriminate|].
    intros [w filled]. exfalso.
    exact (different_components_have_no_filler (component, x) (component', y) different w filled).
Qed.

Definition connected_piece_has_unique_filler_b : cells k -> cells k -> bool :=
  check_same_component (has_unique_filler_from_chains_b D T cut ambient connected xs g k).

Theorem connected_piece_has_unique_filler_b_spec x y :
  connected_piece_has_unique_filler_b x y = true <->
  exists w : cells (S k), fills x y w /\
    forall w', fills x y w' -> piece_cell_equal D cut typed g valid_gap (S k) w w'.
Proof.
  unfold connected_piece_has_unique_filler_b, check_same_component.
  destruct x as [component x], y as [component' y]; cbn [fst snd].
  destruct (piece_components_eq_dec D cut typed g component component') as [<-|different].
  - apply has_unique_filler_from_chains_b_spec; [exact survivors|exact distinct| |].
    + exact (kernel_top_spec (component, x)).
    + exact (kernel_top_spec (component, y)).
  - split; [discriminate|].
    intros [w [filled _]]. exfalso.
    exact (different_components_have_no_filler (component, x) (component', y) different w filled).
Qed.

End DecideConnectedPieceFillers.
