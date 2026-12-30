(* A source cut has a single image cut, independently of the gap or cell. *)
From Stdlib Require Import Arith.PeanoNat Lists.List Sorting.Permutation.
From CaTTExp.Kernel Require Import Coherence.
From CaTTExp.FreeStructure Require Import DirectedComplex Nu PlanarComplexOrder PlanarMaps PlanarPieces.
From CaTTExp.Facts Require Import GeneratorGapUniqueness KernelPieces PlanarMapValues PlanarImageRows
  PlanarImageFunctor PlanarSemanticAction.
Import ListNotations.

Local Lemma zero_generator_children D Ts :
  Forall (fun S => exists G, generator_labels S G /\ degree D G = 0) Ts ->
  exists Gs, generator_children Ts Gs /\ sum (degree D) Gs = 0.
Proof.
  induction 1 as [|S Ts (G & label & zero) _ (Gs & labels & zeros)].
  - exists []. split; constructor.
  - exists (G :: Gs). split; [now constructor|].
    change (degree D G + sum (degree D) Gs = 0). now rewrite zero, zeros.
Qed.

Local Lemma zero_generator_of_planar_tree D S :
  planar D S -> exists G, generator_labels S G /\ degree D G = 0.
Proof.
  induction S as [X|P g Y Ts IH] using nested_tree_ind; intro typed.
  - exists (GE X). split; constructor.
  - inversion typed as [|? ? ? ? ? ? globe branches]; subst.
    assert (children : Forall (fun R => exists G, generator_labels R G /\ degree D G = 0) Ts).
    { apply Forall_forall. intros R occurs.
      exact (proj1 (Forall_forall _ _) IH R occurs (proj1 (Forall_forall _ _) branches R occurs)). }
    destruct (zero_generator_children D Ts children) as (Gs & labels & zero).
    destruct P as [a Ps]. inversion globe as [B c Q lookup rest]; subst.
    exists (GN a Gs). split.
    + constructor; [now left|exact labels].
    + change (levels (D a) + sum (degree D) Gs = 0). now rewrite lookup, zero.
Qed.

Theorem connected_cut_has_planar_map D T S (ambient : planar D T) (cut : connected_subtree S T)
    xs (names : Permutation (tree_vars T) xs) (distinct : NoDup xs) :
  exists f : planar_map D T (tree_inputs S) (root S), planar_map_tree f = S.
Proof.
  pose proof (proj1 (connected_subtree_properties D T S cut) ambient) as typed.
  destruct (zero_generator_of_planar_tree D S typed) as (G & labels & zero).
  assert (formed : is_map D xs (tree_inputs S) (root S) [G]).
  { exists G. split; [reflexivity|]. split; [|exact zero].
    eapply labelled_connected_piece; [exact ambient| |exact cut|exact labels].
    intros c occurs. exact (Permutation_in c names occurs). }
  destruct (planar_map_chain_complete D T ambient xs names distinct _ _ _ formed) as (f & label).
  exists f.
  eapply (connected_subtree_inputs_unique T (planar_map_tree f) S);
    [now apply (Permutation_NoDup (Permutation_sym names))|exact (planar_map_connected f)
     |exact cut|exact (planar_map_output f)|exact (planar_map_inputs f)].
Qed.

Definition planar_cut_image (U S V : tree) (rho : nat -> nat) : Prop :=
  connected_subtree V U /\ tree_inputs V = map rho (tree_inputs S) /\ root V = rho (root S).

Section Uniform.
Context (D E : look) (T U : tree) (ambient : planar D T) (target : planar E U).
Context (xs ys : list nat) (names : Permutation (tree_vars T) xs)
  (names' : Permutation (tree_vars U) ys) (distinct : NoDup xs) (distinct' : NoDup ys).
Context (rho : nat -> nat) (v : nat -> list gcell) (certified : planar_assignment D E xs ys rho v).

Theorem certified_cut_image_total S (cut : connected_subtree S T) :
  exists V, planar_cut_image U S V rho /\
    forall W, planar_cut_image U S W rho -> V = W.
Proof.
  destruct (connected_cut_has_planar_map D T S ambient cut xs names distinct) as (f & _).
  destruct (certified_map_action_functional D E T U ambient target xs ys names names' distinct'
    rho v certified _ _ f) as (h & acted & _).
  exists (planar_map_tree h). split.
  - split; [exact (planar_map_connected h)|].
    split; [exact (planar_map_inputs h)|exact (planar_map_output h)].
  - intros W (cut' & inputs & output).
    eapply (certified_action_target_cut_unique U (planar_map_tree h) W ys names' distinct');
      [exact (planar_map_connected h)|exact cut'| |].
    + now rewrite (planar_map_inputs h), inputs.
    + now rewrite (planar_map_output h), output.
Qed.

Theorem certified_cut_image_all_gaps S (cut : connected_subtree S T) V
    (cut' : connected_subtree V U) (inputs : tree_inputs V = map rho (tree_inputs S))
    (output : root V = rho (root S)) :
  forall g bound, exists bound' : g <= length (tree_inputs V),
  forall n (x : connected_piece_cells D T ambient S cut g bound n),
    exists y : connected_piece_cells E U target V cut' g bound' n,
      planar_piece_action D E T U S V ambient target cut cut' g bound bound' v n x y /\
      forall z : connected_piece_cells E U target V cut' g bound' n,
        planar_piece_action D E T U S V ambient target cut cut' g bound bound' v n x z ->
        piece_cell_equal E V (proj1 (connected_subtree_properties E U V cut') target) g bound' n y z.
Proof.
  intros g bound.
  assert (bound' : g <= length (tree_inputs V)) by now rewrite inputs, length_map.
  exists bound'. intros n x.
  exact (certified_action_functional D E T U S V ambient target cut cut' xs ys names names'
    distinct distinct' rho v certified inputs output g bound bound' n x).
Qed.
End Uniform.

Section Points.
Context (D : look) (T S : tree) (ambient : planar D T) (cut : connected_subtree S T).
Context (g : nat) (bound : g <= length (tree_inputs S)).
Local Abbreviation points := (connected_piece_cells D T ambient S cut g bound 0).
Local Abbreviation typed := (proj1 (connected_subtree_properties D T S cut) ambient).

Definition map_represents_piece_point (f : planar_map D T (tree_inputs S) (root S))
    (p : points) : Prop :=
  planar_map_chain D T (tree_inputs S) (root S) f =
    piece_point_chain D T S ambient cut g bound p.

Lemma piece_point_row_permutation (p : points) side :
  Permutation (semantic_piece_row D T S ambient cut g bound 0 p 0 side)
    (piece_point_chain D T S ambient cut g bound p).
Proof.
  destruct side; [|reflexivity].
  unfold semantic_piece_row, piece_point_chain, GeneratorGapUniqueness.piece_basis_chain.
  apply Permutation_map.
  apply (proj1 (DirectedComplex.positive_chain_equiv (PlanarComplexOrder.piece_basis_eq_dec D S typed g) _ _)).
  intro test. symmetry. exact (Nu.nu_top _ _ _ (proj2_sig (snd p)) test).
Qed.

Lemma piece_point_positive_row_empty (p : points) i side :
  semantic_piece_row D T S ambient cut g bound 0 p (Datatypes.S i) side = [].
Proof.
  unfold semantic_piece_row.
  rewrite (Nu.nu_truncate _ _ _ (proj2_sig (snd p)) (Datatypes.S i) side); [reflexivity|apply Nat.lt_0_succ].
Qed.

Context (xs : list nat) (names : Permutation (tree_vars T) xs) (distinct : NoDup xs).

Theorem map_represents_piece_point_total (p : points) :
  exists f, map_represents_piece_point f p /\
    forall h, map_represents_piece_point h p ->
      planar_map_equal D T (tree_inputs S) (root S) f h.
Proof.
  destruct (piece_point_as_semantic_map D T S ambient cut xs names distinct g bound p) as (f & read).
  exists f. split; [exact read|].
  intros h other. apply (planar_map_chain_equal D T xs names distinct).
  unfold map_represents_piece_point in other. now rewrite read, other.
Qed.

Theorem piece_point_represents_map_total (f : planar_map D T (tree_inputs S) (root S)) :
  exists p, map_represents_piece_point f p /\
    forall q, map_represents_piece_point f q -> piece_cell_equal D S typed g bound 0 p q.
Proof.
  destruct (semantic_map_as_piece_point D T S ambient cut xs names distinct g bound f) as (p & read).
  exists p. split; [now symmetry|].
  intros q other. apply (piece_point_chain_equal D T S ambient cut xs names distinct).
  unfold map_represents_piece_point in other. now rewrite read, <- other.
Qed.
End Points.

Theorem planar_map_action_iff_piece_point_action D E T U S V
    (ambient : planar D T) (target : planar E U)
    (cut : connected_subtree S T) (cut' : connected_subtree V U)
    rho v (inputs : tree_inputs V = map rho (tree_inputs S)) (output : root V = rho (root S))
    g bound bound' (f : planar_map D T (tree_inputs S) (root S))
    (h : planar_map E U (tree_inputs V) (root V))
    (p : connected_piece_cells D T ambient S cut g bound 0)
    (q : connected_piece_cells E U target V cut' g bound' 0) :
  map_represents_piece_point D T S ambient cut g bound f p ->
  map_represents_piece_point E U V target cut' g bound' h q ->
  (planar_map_chain E U (tree_inputs V) (root V) h =
    flat_map (image v) (planar_map_chain D T (tree_inputs S) (root S) f)) <->
  planar_piece_action D E T U S V ambient target cut cut' g bound bound' v 0 p q.
Proof.
  intros first second. unfold map_represents_piece_point in first, second.
  rewrite first, second. split.
  - intros equality [|i] side.
    + etransitivity; [apply piece_point_row_permutation|].
      rewrite equality. apply Permutation_flat_map. symmetry. apply piece_point_row_permutation.
    + rewrite !piece_point_positive_row_empty. reflexivity.
  - intros acts.
    pose proof (acts 0 false) as perm.
    change (Permutation (piece_point_chain E U V target cut' g bound' q)
      (flat_map (image v) (piece_point_chain D T S ambient cut g bound p))) in perm.
    rewrite <- second in perm. unfold planar_map_chain in perm.
    rewrite <- second. symmetry. now apply Permutation_length_1_inv in perm.
Qed.

Definition planar_map_at_profile E U V ins out
    (inputs : tree_inputs V = ins) (output : root V = out)
    (h : planar_map E U (tree_inputs V) (root V)) : planar_map E U ins out.
Proof. now subst ins out. Defined.

Lemma planar_map_at_profile_chain E U V ins out inputs output h :
  planar_map_chain E U ins out (planar_map_at_profile E U V ins out inputs output h) =
  planar_map_chain E U (tree_inputs V) (root V) h.
Proof. now destruct inputs, output. Qed.

Theorem planar_map_action_compatible_with_points D E T U S V
    (ambient : planar D T) (target : planar E U)
    (cut : connected_subtree S T) (cut' : connected_subtree V U)
    rho v (inputs : tree_inputs V = map rho (tree_inputs S)) (output : root V = rho (root S))
    g bound bound' (f : planar_map D T (tree_inputs S) (root S))
    (h : planar_map E U (tree_inputs V) (root V))
    (p : connected_piece_cells D T ambient S cut g bound 0)
    (q : connected_piece_cells E U target V cut' g bound' 0) :
  map_represents_piece_point D T S ambient cut g bound f p ->
  map_represents_piece_point E U V target cut' g bound' h q ->
  planar_map_action D E T U rho v (tree_inputs S) (root S) f
    (planar_map_at_profile E U V _ _ inputs output h) <->
  planar_piece_action D E T U S V ambient target cut cut' g bound bound' v 0 p q.
Proof.
  intros first second. unfold planar_map_action. rewrite planar_map_at_profile_chain.
  exact (planar_map_action_iff_piece_point_action D E T U S V ambient target cut cut' rho v inputs output
    g bound bound' f h p q first second).
Qed.

Theorem certified_planar_uniform_action D E T U
    (ambient : planar D T) (target : planar E U)
    xs ys (names : Permutation (tree_vars T) xs) (names' : Permutation (tree_vars U) ys)
    (distinct : NoDup xs) (distinct' : NoDup ys)
    rho v (certified : planar_assignment D E xs ys rho v) S (cut : connected_subtree S T) :
  exists V (cut' : connected_subtree V U),
    tree_inputs V = map rho (tree_inputs S) /\ root V = rho (root S) /\
    (forall W, planar_cut_image U S W rho -> V = W) /\
    forall g bound, exists bound' : g <= length (tree_inputs V),
    forall n (x : connected_piece_cells D T ambient S cut g bound n),
      exists y : connected_piece_cells E U target V cut' g bound' n,
        planar_piece_action D E T U S V ambient target cut cut' g bound bound' v n x y /\
        forall z : connected_piece_cells E U target V cut' g bound' n,
          planar_piece_action D E T U S V ambient target cut cut' g bound bound' v n x z ->
          piece_cell_equal E V (proj1 (connected_subtree_properties E U V cut') target) g bound' n y z.
Proof.
  destruct (certified_cut_image_total D E T U ambient target xs ys names names' distinct distinct'
    rho v certified S cut) as (V & (cut' & inputs & output) & unique).
  exists V, cut'. split; [exact inputs|]. split; [exact output|]. split; [exact unique|].
  exact (certified_cut_image_all_gaps D E T U ambient target xs ys names names' distinct distinct'
    rho v certified S cut V cut' inputs output).
Qed.

Theorem piece_point_change_gap D T S (ambient : planar D T) (cut : connected_subtree S T)
    xs (names : Permutation (tree_vars T) xs) (distinct : NoDup xs)
    g h bound bound' (p : connected_piece_cells D T ambient S cut g bound 0) :
  exists q : connected_piece_cells D T ambient S cut h bound' 0,
    piece_point_chain D T S ambient cut h bound' q = piece_point_chain D T S ambient cut g bound p /\
    forall q' : connected_piece_cells D T ambient S cut h bound' 0,
      piece_point_chain D T S ambient cut h bound' q' = piece_point_chain D T S ambient cut g bound p ->
      piece_cell_equal D S (proj1 (connected_subtree_properties D T S cut) ambient) h bound' 0 q q'.
Proof.
  pose proof (piece_point_chain_sound D T S ambient cut xs names distinct g bound p) as map_point.
  destruct (piece_point_chain_complete D T S ambient cut xs names distinct h bound' _ map_point)
    as (q & read).
  exists q. split; [exact read|].
  intros q' other. apply (piece_point_chain_equal D T S ambient cut xs names distinct).
  now rewrite read, other.
Qed.
