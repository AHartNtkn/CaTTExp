(* The tensor operation on ν-cells. Unit and associativity use the
   coordinate maps between complexes, with dimensions reindexed separately. *)
From Stdlib Require Import Arith.PeanoNat Lists.List ZArith.BinInt setoid_ring.ZArithRing.
From CaTTExp.FreeStructure Require Import DirectedComplex Nu BasisAtoms BasisTransport TensorTables.

Definition nu_tensor K L n m (x : nu K n) (y : nu L m) : nu (tensor_complex K L) (n+m) :=
  exist _ (tensor_table K L (proj1_sig x) (proj1_sig y))
    (tensor_table_cell K L n m _ _ (proj2_sig x) (proj2_sig y)).

Lemma nu_tensor_respects K L n m (x x' : nu K n) (y y' : nu L m) :
  nu_equal K n x x' -> nu_equal L m y y' ->
  nu_equal (tensor_complex K L) (n+m) (nu_tensor K L n m x y) (nu_tensor K L n m x' y').
Proof. apply tensor_table_respects. Qed.

Definition nu_tensor_unit : nu point_complex O :=
  exist _ point_table (atom_cell _ _ _ (point_basis_atom tt)).

Definition reindex_nu K n m (same : n = m) (x : nu K n) : nu K m :=
  match same with eq_refl => x end.

Lemma reindex_nu_table K n m (same : n = m) (x : nu K n) :
  proj1_sig (reindex_nu K n m same x) = proj1_sig x.
Proof. destruct same. reflexivity. Qed.

Definition tensor_associate K L M
    (p : dc_basis (tensor_complex (tensor_complex K L) M)) :
    dc_basis (tensor_complex K (tensor_complex L M)) :=
  let '((a,b),c) := p in (a,(b,c)).

Definition tensor_unassociate K L M
    (p : dc_basis (tensor_complex K (tensor_complex L M))) :
    dc_basis (tensor_complex (tensor_complex K L) M) :=
  let '(a,(b,c)) := p in ((a,b),c).

Local Lemma koszul_sign_add n m : koszul_sign (n+m) = (koszul_sign n * koszul_sign m)%Z.
Proof.
  induction n as [|n IH]; cbn [Nat.add koszul_sign]; [ring|rewrite IH; ring].
Qed.

Lemma tensor_associate_basis K L M :
  basis_map (tensor_complex (tensor_complex K L) M)
    (tensor_complex K (tensor_complex L M)) (tensor_associate K L M).
Proof.
  constructor.
  - intros [[a b] c].
    change (dc_degree a + (dc_degree b + dc_degree c) = dc_degree a + dc_degree b + dc_degree c)%nat.
    apply Nat.add_assoc.
  - intros [[a b] c].
    change (dc_augmentation a * (dc_augmentation b * dc_augmentation c) =
      dc_augmentation a * dc_augmentation b * dc_augmentation c)%Z.
    ring.
  - intros [[a b] c] test.
    change (evaluate (tensor_boundary K (tensor_complex L M) (a,(b,c))) test =
      evaluate (tensor_boundary (tensor_complex K L) M ((a,b),c))
        (fun p => test (tensor_associate K L M p))).
    rewrite !evaluate_tensor_boundary. cbn [tensor_associate].
    change (evaluate (dc_boundary a) (fun a' => test (a',(b,c))) +
      koszul_sign (dc_degree a) * evaluate (tensor_boundary L M (b,c)) (fun p => test (a,p)) =
      evaluate (tensor_boundary K L (a,b)) (fun p => test (tensor_associate K L M (p,c))) +
      koszul_sign (dc_degree a + dc_degree b) * evaluate (dc_boundary c) (fun c' => test (a,(b,c'))))%Z.
    rewrite !evaluate_tensor_boundary, koszul_sign_add. cbn [tensor_associate]. ring.
Qed.

Lemma tensor_unassociate_basis K L M :
  basis_map (tensor_complex K (tensor_complex L M))
    (tensor_complex (tensor_complex K L) M) (tensor_unassociate K L M).
Proof.
  apply (basis_map_inverse _ _ (tensor_associate K L M)).
  - intros [[a b] c]. reflexivity.
  - intros [a [b c]]. reflexivity.
  - apply tensor_associate_basis.
Qed.

Lemma tensor_left_unit_basis K : basis_map (tensor_complex point_complex K) K snd.
Proof.
  constructor.
  - intros [[] a]. reflexivity.
  - intros [[] a]. change (dc_augmentation a = 1 * dc_augmentation a)%Z. ring.
  - intros [[] a] test. symmetry.
    change (evaluate (tensor_boundary point_complex K (tt,a)) (fun p => test (snd p)) =
      evaluate (dc_boundary a) test).
    rewrite evaluate_tensor_boundary.
    change (0 + 1 * evaluate (dc_boundary a) test = evaluate (dc_boundary a) test)%Z.
    ring.
Qed.

Lemma tensor_right_unit_basis K : basis_map (tensor_complex K point_complex) K fst.
Proof.
  constructor.
  - intros [a []]. change (dc_degree a = dc_degree a + 0)%nat. symmetry. apply Nat.add_0_r.
  - intros [a []]. change (dc_augmentation a = dc_augmentation a * 1)%Z. ring.
  - intros [a []] test. symmetry.
    change (evaluate (tensor_boundary K point_complex (a,tt)) (fun p => test (fst p)) =
      evaluate (dc_boundary a) test).
    rewrite evaluate_tensor_boundary.
    change (evaluate (dc_boundary a) test + koszul_sign (dc_degree a) * 0 =
      evaluate (dc_boundary a) test)%Z.
    ring.
Qed.

Lemma tensor_left_unit_inverse_basis K :
  basis_map K (tensor_complex point_complex K) (fun a => (tt,a)).
Proof.
  apply (basis_map_inverse (tensor_complex point_complex K) K snd).
  - intros [[] a]. reflexivity.
  - reflexivity.
  - apply tensor_left_unit_basis.
Qed.

Lemma tensor_right_unit_inverse_basis K :
  basis_map K (tensor_complex K point_complex) (fun a => (a,tt)).
Proof.
  apply (basis_map_inverse (tensor_complex K point_complex) K fst).
  - intros [a []]. reflexivity.
  - reflexivity.
  - apply tensor_right_unit_basis.
Qed.

Definition nu_associate K L M n (x : nu (tensor_complex (tensor_complex K L) M) n) :
    nu (tensor_complex K (tensor_complex L M)) n :=
  transport_nu _ _ (tensor_associate K L M) (tensor_associate_basis K L M) n x.

Definition nu_left_unitor K n (x : nu (tensor_complex point_complex K) n) : nu K n :=
  transport_nu (tensor_complex point_complex K) K snd (tensor_left_unit_basis K) n x.

Definition nu_right_unitor K n (x : nu (tensor_complex K point_complex) n) : nu K n :=
  transport_nu (tensor_complex K point_complex) K fst (tensor_right_unit_basis K) n x.

Theorem nu_tensor_left_unit K n (x : nu K n) :
  nu_equal K n (nu_left_unitor K n (nu_tensor point_complex K O n nu_tensor_unit x)) x.
Proof.
  intros i side f.
  cbn [nu_left_unitor transport_nu nu_tensor proj1_sig].
  rewrite row_map_table, tensor_row_left_zero by exact (atom_cell _ _ _ (point_basis_atom tt)).
  unfold row at 1. cbn [nu_tensor_unit proj1_sig point_table positive_chain map evaluate snd]. now rewrite Z.mul_1_l, Z.add_0_r.
Qed.

Theorem nu_tensor_right_unit K n (x : nu K n) :
  nu_equal K n
    (reindex_nu K (n+O) n (Nat.add_0_r n)
      (nu_right_unitor K (n+O) (nu_tensor K point_complex n O x nu_tensor_unit))) x.
Proof.
  unfold nu_equal. rewrite reindex_nu_table. intros i side f.
  cbn [nu_right_unitor transport_nu nu_tensor proj1_sig].
  rewrite row_map_table, tensor_row_right_zero by exact (atom_cell _ _ _ (point_basis_atom tt)).
  apply row_test_agree. intro a. unfold row.
  cbn [nu_tensor_unit proj1_sig point_table positive_chain map evaluate fst]. ring.
Qed.

Theorem nu_tensor_associative K L M n m p (x : nu K n) (y : nu L m) (z : nu M p) :
  nu_equal (tensor_complex K (tensor_complex L M)) (n+(m+p))
    (reindex_nu _ (n+m+p) (n+(m+p)) (eq_sym (Nat.add_assoc n m p))
      (nu_associate K L M (n+m+p)
        (nu_tensor (tensor_complex K L) M (n+m) p (nu_tensor K L n m x y) z)))
    (nu_tensor K (tensor_complex L M) n (m+p) x (nu_tensor L M m p y z)).
Proof.
  unfold nu_equal. rewrite reindex_nu_table. intros i side f.
  cbn [nu_associate nu_tensor transport_nu proj1_sig]. rewrite row_map_table.
  apply tensor_table_associative_rows.
Qed.

Theorem nu_tensor_identity_left K L n m (x : nu K n) (y : nu L m) :
  nu_equal (tensor_complex K L) (S (n+m))
    (nu_tensor K L (S n) m (nu_identity K n x) y)
    (nu_identity (tensor_complex K L) (n+m) (nu_tensor K L n m x y)).
Proof. apply table_eq_refl. Qed.

Theorem nu_tensor_identity_right K L n m (x : nu K n) (y : nu L m) :
  nu_equal (tensor_complex K L) (S (n+m))
    (reindex_nu _ (n + S m) (S (n+m)) (Nat.add_succ_r n m)
      (nu_tensor K L n (S m) x (nu_identity L m y)))
    (nu_identity (tensor_complex K L) (n+m) (nu_tensor K L n m x y)).
Proof. unfold nu_equal. rewrite reindex_nu_table. apply table_eq_refl. Qed.

Theorem nu_tensor_face_left_zero K L m k s (x : nu K O) (y : nu L m) :
  nu_equal (tensor_complex K L) k
    (nu_tensor K L O k x (nu_face L m k s y))
    (nu_face (tensor_complex K L) m k s (nu_tensor K L O m x y)).
Proof.
  unfold nu_equal. cbn [nu_face nu_tensor proj1_sig].
  apply tensor_face_left_zero. exact (proj2_sig x).
Qed.

Theorem nu_tensor_face_right_zero K L n k s (x : nu K n) (y : nu L O) :
  nu_equal (tensor_complex K L) k
    (reindex_nu _ (k+O) k (Nat.add_0_r k) (nu_tensor K L k O (nu_face K n k s x) y))
    (nu_face (tensor_complex K L) (n+O) k s (nu_tensor K L n O x y)).
Proof.
  unfold nu_equal. rewrite reindex_nu_table. cbn [nu_face nu_tensor proj1_sig].
  apply tensor_face_right_zero. exact (proj2_sig y).
Qed.
