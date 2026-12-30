(* Positive chain maps act on every row of a Steiner table. *)
From Stdlib Require Import Arith.PeanoNat Lists.List ZArith.BinInt.
From CaTTExp.FreeStructure Require Import DirectedComplex Nu BasisTransport TensorTables.
Import ListNotations.

Definition positive_test {A B} (f : A -> list B) (test : B -> Z) (a : A) : Z :=
  evaluate (positive_chain (f a)) test.

Lemma positive_test_flat_map {A B} (f : A -> list B) xs test :
  evaluate (positive_chain (flat_map f xs)) test =
  evaluate (positive_chain xs) (positive_test f test).
Proof.
  induction xs as [|a xs IH]; [reflexivity|].
  cbn [flat_map]. rewrite evaluate_positive_app, evaluate_positive_cons, IH.
  reflexivity.
Qed.

Record positive_chain_map (K L : directed_complex)
    (f : dc_basis K -> list (dc_basis L)) : Prop := {
  positive_map_degree : forall a, Forall (fun b => dc_degree b = dc_degree a) (f a);
  positive_map_augmentation : forall a, positive_test f dc_augmentation a = dc_augmentation a;
  positive_map_boundary : forall a test,
    positive_test f (boundary_test L test) a =
    evaluate (dc_boundary a) (positive_test f test)
}.

Definition positive_map_table K L (f : dc_basis K -> list (dc_basis L))
    (x : table K) : table L := fun i side => flat_map f (x i side).

Lemma row_positive_map K L (f : dc_basis K -> list (dc_basis L)) x i side test :
  row L (positive_map_table K L f x) i side test =
  row K x i side (positive_test f test).
Proof. apply positive_test_flat_map. Qed.

Lemma positive_map_table_respects K L f x y :
  table_eq K x y -> table_eq L (positive_map_table K L f x) (positive_map_table K L f y).
Proof. intros same i side test. rewrite !row_positive_map. apply same. Qed.

Lemma positive_map_table_cell K L f n x :
  positive_chain_map K L f -> nu_cell K n x -> nu_cell L n (positive_map_table K L f x).
Proof.
  intros [degree aug boundary] [graded augmented balanced top truncated]. constructor.
  - intros i side. unfold positive_map_table. apply Forall_forall.
    intros b inside. apply in_flat_map in inside as (a & present & image).
    rewrite (proj1 (Forall_forall _ _) (degree a) b image).
    exact (proj1 (Forall_forall _ _) (graded i side) a present).
  - intros side. rewrite row_positive_map, <- (augmented side).
    apply row_test_agree. exact aug.
  - intros i side test. rewrite !row_positive_map, <- (balanced i side).
    apply row_test_agree. exact (fun a => boundary a test).
  - intros test. rewrite !row_positive_map. apply top.
  - intros i side above. unfold positive_map_table. now rewrite truncated.
Qed.

Definition positive_transport_nu K L f (preserves : positive_chain_map K L f) n (x : nu K n) :
    nu L n :=
  exist _ (positive_map_table K L f (proj1_sig x))
    (positive_map_table_cell K L f n _ preserves (proj2_sig x)).

Lemma positive_transport_respects K L f preserves n (x y : nu K n) :
  nu_equal K n x y ->
  nu_equal L n (positive_transport_nu K L f preserves n x)
    (positive_transport_nu K L f preserves n y).
Proof. apply positive_map_table_respects. Qed.

Lemma positive_map_table_face K L f k side x :
  table_eq L (positive_map_table K L f (face K k side x))
    (face L k side (positive_map_table K L f x)).
Proof.
  intros i s test. unfold row, positive_map_table, face.
  now destruct (Nat.compare i k).
Qed.

Lemma positive_transport_face K L f preserves n k side (x : nu K n) :
  nu_equal L k (positive_transport_nu K L f preserves k (nu_face K n k side x))
    (nu_face L n k side (positive_transport_nu K L f preserves n x)).
Proof. apply positive_map_table_face. Qed.

Lemma positive_transport_identity K L f preserves n (x : nu K n) :
  nu_equal L (S n) (positive_transport_nu K L f preserves (S n) (nu_identity K n x))
    (nu_identity L n (positive_transport_nu K L f preserves n x)).
Proof. apply table_eq_refl. Qed.

Lemma positive_map_table_matches K L f k x y :
  matches K k x y ->
  matches L k (positive_map_table K L f x) (positive_map_table K L f y).
Proof.
  intros same. unfold matches in *.
  eapply table_eq_trans; [apply table_eq_sym, positive_map_table_face|].
  eapply table_eq_trans; [now apply positive_map_table_respects|apply positive_map_table_face].
Qed.

Lemma positive_map_table_compose K L f k x y :
  table_eq L (positive_map_table K L f (compose K k x y))
    (compose L k (positive_map_table K L f x) (positive_map_table K L f y)).
Proof.
  intros i side test. unfold row, positive_map_table, compose.
  destruct (Nat.compare i k); [now destruct side|reflexivity|now rewrite flat_map_app].
Qed.

Lemma positive_transport_compose K L f preserves n k below
    (x y : nu K n) (matching : matches K k (proj1_sig x) (proj1_sig y)) :
  nu_equal L n
    (positive_transport_nu K L f preserves n (nu_compose K n k below x y matching))
    (nu_compose L n k below
      (positive_transport_nu K L f preserves n x) (positive_transport_nu K L f preserves n y)
      (positive_map_table_matches K L f k _ _ matching)).
Proof. apply positive_map_table_compose. Qed.

Lemma positive_test_singleton {A B} (f : A -> B) test a :
  positive_test (fun b => [f b]) test a = test (f a).
Proof. unfold positive_test. rewrite evaluate_positive_cons. apply BinInt.Z.add_0_r. Qed.

Lemma basis_map_positive K L f :
  basis_map K L f -> positive_chain_map K L (fun a => [f a]).
Proof.
  intros [degree aug boundary]. constructor.
  - intro a. constructor; [apply degree|constructor].
  - intro a. rewrite positive_test_singleton. apply aug.
  - intros a test. rewrite positive_test_singleton. unfold boundary_test. rewrite (boundary a test).
    apply evaluate_agree. intros b coefficient _. symmetry. apply positive_test_singleton.
Qed.

Lemma positive_chain_map_identity K : positive_chain_map K K (fun a => [a]).
Proof. apply basis_map_positive. constructor; reflexivity. Qed.

Lemma positive_chain_map_compose K L M f g :
  positive_chain_map K L f -> positive_chain_map L M g ->
  positive_chain_map K M (fun a => flat_map g (f a)).
Proof.
  intros [degree_f aug_f boundary_f] [degree_g aug_g boundary_g]. constructor.
  - intro a. apply Forall_forall. intros c inside.
    apply in_flat_map in inside as (b & present & image).
    rewrite (proj1 (Forall_forall _ _) (degree_g b) c image).
    exact (proj1 (Forall_forall _ _) (degree_f a) b present).
  - intro a. unfold positive_test at 1. rewrite positive_test_flat_map, <- aug_f.
    apply evaluate_agree. intros b coefficient _. apply aug_g.
  - intros a test.
    change (evaluate (positive_chain (flat_map g (f a))) (boundary_test M test) = evaluate (dc_boundary a) (positive_test (fun b => flat_map g (f b)) test)).
    rewrite positive_test_flat_map.
    transitivity (positive_test f (boundary_test L (positive_test g test)) a).
    + unfold positive_test at 2. apply evaluate_agree. intros b coefficient _. apply boundary_g.
    + rewrite boundary_f. apply evaluate_agree. intros b coefficient _.
      symmetry. apply positive_test_flat_map.
Qed.

Lemma positive_transport_composite K L M f g first second n (x : nu K n) :
  nu_equal M n
    (positive_transport_nu L M g second n (positive_transport_nu K L f first n x))
    (positive_transport_nu K M _ (positive_chain_map_compose K L M f g first second) n x).
Proof.
  intros i side test. cbn [positive_transport_nu proj1_sig].
  rewrite !row_positive_map. apply row_test_agree. intro a.
  symmetry. apply positive_test_flat_map.
Qed.

Lemma positive_transport_identity_map K n (x : nu K n) :
  nu_equal K n (positive_transport_nu K K _ (positive_chain_map_identity K) n x) x.
Proof.
  intros i side test. cbn [positive_transport_nu proj1_sig].
  rewrite row_positive_map. apply row_test_agree. intro a. apply positive_test_singleton.
Qed.

Lemma positive_transport_basis_map K L f preserves n (x : nu K n) :
  nu_equal L n (positive_transport_nu K L _ (basis_map_positive K L f preserves) n x)
    (transport_nu K L f preserves n x).
Proof.
  intros i side test. cbn [positive_transport_nu transport_nu proj1_sig].
  rewrite row_positive_map, row_map_table. apply row_test_agree. intro a.
  apply positive_test_singleton.
Qed.

Local Lemma evaluate_positive_product {A B} (xs : list A) (ys : list B) test :
  evaluate (positive_chain (list_prod xs ys)) test =
  evaluate (positive_chain xs) (fun a => evaluate (positive_chain ys) (fun b => test (a,b))).
Proof.
  induction xs as [|a xs IH]; [reflexivity|].
  cbn [list_prod]. rewrite evaluate_positive_app, evaluate_positive_cons, IH.
  f_equal. clear IH. induction ys as [|b ys IH]; [reflexivity|].
  cbn [map]. now rewrite !evaluate_positive_cons, IH.
Qed.

Definition positive_tensor_map K L M N
    (f : dc_basis K -> list (dc_basis M)) (g : dc_basis L -> list (dc_basis N))
    (ab : dc_basis (tensor_complex K L)) : list (dc_basis (tensor_complex M N)) :=
  list_prod (f (fst ab)) (g (snd ab)).

Lemma positive_map_table_tensor K L M N f g (x : table K) (y : table L) :
  table_eq (tensor_complex M N)
    (positive_map_table (tensor_complex K L) (tensor_complex M N)
      (positive_tensor_map K L M N f g) (tensor_table K L x y))
    (tensor_table M N (positive_map_table K M f x) (positive_map_table L N g y)).
Proof.
  intros k side test. rewrite row_positive_map. unfold row, tensor_table.
  rewrite !positive_test_flat_map. apply evaluate_agree. intros i coefficient _.
  unfold positive_test, positive_map_table, positive_tensor_map.
  cbn [tensor_complex dc_basis] in test |- *.
  rewrite (evaluate_positive_product (x i side)), (evaluate_positive_product (flat_map f (x i side))).
  rewrite positive_test_flat_map.
  apply evaluate_agree. intros a coefficient_a _.
  unfold positive_test. cbn [fst snd].
  transitivity (evaluate (positive_chain (y (k - i)%nat (tensor_side i side)))
    (fun b => evaluate (positive_chain (f a))
      (fun a' => evaluate (positive_chain (g b)) (fun b' => test (a', b'))))).
  - apply evaluate_agree. intros b coefficient_b _. apply evaluate_positive_product.
  - rewrite evaluate_swap. apply evaluate_agree. intros a' coefficient_a' _.
    symmetry. apply positive_test_flat_map.
Qed.
