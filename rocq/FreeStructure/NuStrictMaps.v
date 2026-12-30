From Stdlib Require Import Arith.PeanoNat Lists.List Sorting.Permutation ZArith.BinInt ZArith.Znat Lia.
From CaTTExp.Kernel Require Import Coherence.
From CaTTExp.FreeStructure Require Import DirectedComplex Nu BasisAtoms ComplexOrder NuGeneration
  PlanarPieces PlanarComplexOrder.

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

Section Extensionality.
Context {A B : Type} {K L : directed_complex}
  (F G : strict_component_map A K B L).
Context (on_atoms : forall a b x (atom : basis_atom K b x),
  component_equal (strict_action F (dc_degree b) (a, exist _ x (atom_cell _ _ _ atom)))
                  (strict_action G (dc_degree b) (a, exist _ x (atom_cell _ _ _ atom)))).

Local Lemma identity_respects n (x y : component_cells B L n) :
  component_equal x y ->
  component_equal (fst x, nu_identity L n (snd x)) (fst y, nu_identity L n (snd y)).
Proof. exact (fun same => same). Qed.

Local Lemma promoted_atom_agreement n a b x (atom : basis_atom K b x)
   (bound : (dc_degree b <= n)%nat) (cell : nu_cell K n x) :
  component_equal (strict_action F n (a, exist _ x cell))
                  (strict_action G n (a, exist _ x cell)).
Proof.
  revert cell. induction bound as [|n bound IH]; intro cell.
  - set (point := (a, exist (nu_cell K (dc_degree b)) x (atom_cell _ _ _ atom))).
    eapply component_equal_trans with (y := strict_action F _ point); [apply strict_respects|].
    + split; [reflexivity|apply table_eq_refl].
    + eapply component_equal_trans; [exact (on_atoms a b x atom)|].
      apply strict_respects. split; [reflexivity|apply table_eq_refl].
  - assert (previous : nu_cell K n x).
    { constructor; try solve [eapply nu_grade; eassumption |
        eapply nu_augment; eassumption | eapply nu_boundary; eassumption].
      - intro f. destruct (Nat.eq_dec (dc_degree b) n) as [same|different].
        + rewrite <- same. exact (nu_top _ _ _ (atom_cell _ _ _ atom) f).
        + unfold row. rewrite !(nu_truncate _ _ _ (atom_cell _ _ _ atom)) by lia. reflexivity.
      - intros i s higher. apply (nu_truncate _ _ _ (atom_cell _ _ _ atom)). lia. }
    set (old := (a, exist (nu_cell K n) x previous)).
    eapply component_equal_trans with (y := strict_action F _ (a, nu_identity K n (snd old))); [apply strict_respects|].
    + split; [reflexivity|apply table_eq_refl].
    + eapply component_equal_trans; [exact (strict_identities F n old)|].
      eapply component_equal_trans; [apply identity_respects; exact (IH previous)|].
      eapply component_equal_trans; [apply component_equal_sym; exact (strict_identities G n old)|].
      apply strict_respects. split; [reflexivity|apply table_eq_refl].
Qed.

Theorem strict_component_maps_agree decide :
  unital_basis K -> strongly_loop_free K decide ->
  forall n x, component_equal (strict_action F n x) (strict_action G n x).
Proof.
  intros unital strong n [a [x cell]].
  set (P := fun t => forall c : nu_cell K n t,
    component_equal (strict_action F n (a, exist _ t c))
                    (strict_action G n (a, exist _ t c))).
  apply (nu_atom_induction_strong K decide n P unital strong); try exact cell.
  - intros t u equal property valid.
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
    eapply component_equal_trans with (y := strict_action F n (a, exist _ t valid_t)); [apply strict_respects|].
    + split; [reflexivity|now apply table_eq_sym].
    + eapply component_equal_trans; [apply property|].
      apply strict_respects. now split.
  - intros b t bound atom valid. exact (promoted_atom_agreement n a b t atom bound valid).
  - intros k y z below cy cz matching same_y same_z valid.
    set (Y := exist (nu_cell K n) y cy).
    set (Z := exist (nu_cell K n) z cz).
    destruct (strict_composition F n k below a Y Z matching) as (fc & _ & _ & fr).
    destruct (strict_composition G n k below a Y Z matching) as (gc & _ & _ & gr).
    destruct (same_y cy) as [yc yr], (same_z cz) as [zc zr].
    set (comp := (a, nu_compose K n k below Y Z matching)).
    eapply component_equal_trans with (y := strict_action F n comp); [apply strict_respects|].
    + split; [reflexivity|apply table_eq_refl].
    + eapply component_equal_trans with (y := strict_action G n comp); [|apply strict_respects; split; [reflexivity|apply table_eq_refl]].
      split; [unfold comp, Y in *; transitivity (fst (strict_action F n (a, exist _ y cy))); [exact fc|]; rewrite yc; symmetry; exact gc|].
      unfold nu_equal in *. eapply table_eq_trans; [exact fr|].
      eapply table_eq_trans; [apply compose_respects; eassumption|now apply table_eq_sym].
Qed.

End Extensionality.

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
