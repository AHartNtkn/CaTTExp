(* A basis atom is a cell whose lower rows are the disjoint signed parts
   of the differential of the row immediately above. *)
From Stdlib Require Import Lists.List Sorting.Permutation ZArith.BinInt ZArith.Znat Lia.
From CaTTExp.FreeStructure Require Import DirectedComplex Nu.
Import ListNotations.
Open Scope Z_scope.

Record basis_atom (K : directed_complex) (b : dc_basis K) (x : table K) : Prop := {
  atom_cell : nu_cell K (dc_degree b) x;
  atom_top : forall side, x (dc_degree b) side = [b];
  atom_disjoint : forall i, (i < dc_degree b)%nat ->
    forall a, In a (x i false) -> ~ In a (x i true)
}.

Definition unital_basis K := forall b, exists x, basis_atom K b x.

Definition point_table : table point_complex :=
  fun i _ => match i with O => [tt] | S _ => [] end.

Lemma point_basis_atom (b : dc_basis point_complex) : basis_atom point_complex b point_table.
Proof.
  destruct b. constructor; [constructor|reflexivity|intros i impossible; cbn in impossible; lia].
  - intros [|i] side; cbn; constructor; [reflexivity|constructor].
  - reflexivity.
  - intros [|i] side f; unfold row; cbn; lia.
  - reflexivity.
  - intros [|i] side above; [cbn in above; lia|reflexivity].
Qed.

Theorem point_unital_basis : unital_basis point_complex.
Proof. intros b. exists point_table. apply point_basis_atom. Qed.

Local Lemma disjoint_counts {B} (eq_dec : forall a b : B, {a = b} + {a <> b}) neg pos a :
  (forall b, In b neg -> ~ In b pos) ->
  count_occ eq_dec neg a = O \/ count_occ eq_dec pos a = O.
Proof.
  intros disjoint. destruct (in_dec eq_dec a neg) as [inside|absent].
  - right. apply (count_occ_not_In eq_dec). now apply disjoint.
  - left. now apply (count_occ_not_In eq_dec).
Qed.

Local Lemma disjoint_parts_unique {B} (eq_dec : forall a b : B, {a = b} + {a <> b})
    (left_neg left_pos right_neg right_pos : list B) :
  (forall a, In a left_neg -> ~ In a left_pos) ->
  (forall a, In a right_neg -> ~ In a right_pos) ->
  (forall f, evaluate (positive_chain left_pos) f - evaluate (positive_chain left_neg) f =
             evaluate (positive_chain right_pos) f - evaluate (positive_chain right_neg) f) ->
  chain_eq (positive_chain left_neg) (positive_chain right_neg) /\
  chain_eq (positive_chain left_pos) (positive_chain right_pos).
Proof.
  intros left right equal.
  assert (same_counts : forall a, count_occ eq_dec left_neg a = count_occ eq_dec right_neg a /\
                 count_occ eq_dec left_pos a = count_occ eq_dec right_pos a).
  { intro a. specialize (equal (fun b => if eq_dec b a then 1 else 0)).
    rewrite !evaluate_positive_occ in equal.
    destruct (disjoint_counts eq_dec left_neg left_pos a left),
      (disjoint_counts eq_dec right_neg right_pos a right); lia. }
  split; apply (positive_chain_equiv eq_dec); apply (Permutation_count_occ eq_dec);
    intro a; now destruct (same_counts a).
Qed.

(* The disjoint rows express the iterated positive and negative
   differentials uniquely, independently of their list presentations. *)
Theorem basis_atom_unique K (eq_dec : forall a b : dc_basis K, {a = b} + {a <> b}) b x y :
  basis_atom K b x -> basis_atom K b y -> table_eq K x y.
Proof.
  intros [valid_x top_x disjoint_x] [valid_y top_y disjoint_y].
  set (n := dc_degree b) in *.
  assert (lower : forall height i, (i + height = n)%nat ->
    forall side f, row K x i side f = row K y i side f).
  { induction height as [|height IH]; intros i total side f.
    - replace i with n by lia. unfold row. now rewrite top_x, top_y.
    - assert (difference : forall test,
        row K x i true test - row K x i false test =
        row K y i true test - row K y i false test).
      { intro test. rewrite <- (nu_boundary _ _ _ valid_x i false test),
            <- (nu_boundary _ _ _ valid_y i false test).
        apply (IH (S i)); lia. }
      destruct (disjoint_parts_unique eq_dec (x i false) (x i true) (y i false) (y i true)
        (disjoint_x i ltac:(lia)) (disjoint_y i ltac:(lia)) difference) as [left right].
      destruct side; [apply right|apply left]. }
  intros i side f.
  destruct (Nat.le_gt_cases i n) as [below|above].
  - apply (lower (n-i)%nat i); lia.
  - unfold row. now rewrite (nu_truncate _ _ _ valid_x i side above),
      (nu_truncate _ _ _ valid_y i side above).
Qed.
