(* Tensor tables use the diagonal grading and the Koszul action on the
   second sign. All row equations are tested in the existing chain model. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List ZArith.BinInt
  setoid_ring.ZArithRing Lia.
From CaTTExp.FreeStructure Require Import DirectedComplex Nu.
Import ListNotations.
Open Scope Z_scope.

Definition tensor_side i s := xorb (Nat.odd i) s.

Section TensorTables.
Context (K L : directed_complex).

Definition tensor_table (x : table K) (y : table L) : table (tensor_complex K L) :=
  fun k s => flat_map (fun i => list_prod (x i s) (y (k - i)%nat (tensor_side i s)))
    (seq 0 (S k)).

Lemma tensor_table_in x y k s a b :
  In (a,b) (tensor_table x y k s) <->
  exists i j, (i + j = k)%nat /\ In a (x i s) /\ In b (y j (tensor_side i s)).
Proof.
  unfold tensor_table. split.
  - intros (i & index & both)%in_flat_map.
    apply in_seq in index. apply in_prod_iff in both.
    exists i, (k-i)%nat. now split; [lia|].
  - intros (i & j & sum & left & right). apply in_flat_map.
    exists i. split; [apply in_seq; lia|].
    apply in_prod_iff. now replace (k-i)%nat with j by lia.
Qed.

Local Definition eval_pos {B} (xs : list B) f := evaluate (positive_chain xs) f.

Local Lemma eval_pos_agree {B} (xs : list B) f g :
  (forall a, In a xs -> f a = g a) -> eval_pos xs f = eval_pos xs g.
Proof.
  intro same. apply evaluate_agree.
  intros a k in_chain. apply in_map_iff in in_chain as (a' & [= same_a _] & inside).
  subst a'. now apply same.
Qed.

Local Lemma eval_pos_flat_map {B C} (xs : list B) (block : B -> list C) f :
  eval_pos (flat_map block xs) f =
  fold_right (fun b r => eval_pos (block b) f + r) 0 xs.
Proof.
  unfold eval_pos. induction xs as [|b xs IH]; cbn [flat_map fold_right]; [reflexivity|].
  now rewrite evaluate_positive_app, IH.
Qed.

Local Lemma eval_pos_product {B C} (xs : list B) (ys : list C) f :
  eval_pos (list_prod xs ys) f =
  eval_pos xs (fun a => eval_pos ys (fun b => f (a,b))).
Proof.
  unfold eval_pos. induction xs as [|a xs IH]; cbn [list_prod]; [reflexivity|].
  rewrite evaluate_positive_app, evaluate_positive_cons, IH.
  assert (mapped : forall zs,
    evaluate (positive_chain (map (fun b => (a,b)) zs)) f =
    evaluate (positive_chain zs) (fun b => f (a,b))).
  { induction zs as [|b zs IH']; [reflexivity|].
    cbn [map]. now rewrite !evaluate_positive_cons, IH'. }
  now rewrite mapped.
Qed.

Local Lemma evaluate_subtract {B} (xs : chain B) f g :
  evaluate xs (fun a => f a - g a) = evaluate xs f - evaluate xs g.
Proof.
  induction xs as [|[a k] xs IH]; cbn [evaluate]; [ring|rewrite IH; ring].
Qed.

Local Definition sum_z (xs : list nat) (f : nat -> Z) :=
  fold_right (fun i r => f i + r) 0 xs.

Local Lemma sum_z_app xs ys f : sum_z (xs ++ ys) f = sum_z xs f + sum_z ys f.
Proof. unfold sum_z. induction xs; cbn [fold_right app]; [ring|rewrite IHxs; ring]. Qed.

Local Lemma sum_z_map xs (f : nat -> Z) (g : nat -> nat) :
  sum_z (map g xs) f = sum_z xs (fun i => f (g i)).
Proof. unfold sum_z. induction xs; cbn [fold_right map]; now rewrite ?IHxs. Qed.

Local Lemma sum_z_agree xs f g :
  (forall i, In i xs -> f i = g i) -> sum_z xs f = sum_z xs g.
Proof.
  unfold sum_z. intros same. induction xs as [|i xs IH]; cbn [fold_right]; [reflexivity|].
  rewrite same by now left. rewrite IH; [reflexivity|intros j inside; apply same; now right].
Qed.

Local Lemma sum_z_add xs f g :
  sum_z xs (fun i => f i + g i) = sum_z xs f + sum_z xs g.
Proof. unfold sum_z. induction xs; cbn [fold_right]; [ring|rewrite IHxs; ring]. Qed.

Local Lemma sum_z_sub xs f g :
  sum_z xs (fun i => f i - g i) = sum_z xs f - sum_z xs g.
Proof. unfold sum_z. induction xs; cbn [fold_right]; [ring|rewrite IHxs; ring]. Qed.

Local Definition diagonal n f := sum_z (seq 0 (S n)) (fun i => f i (n-i)%nat).

Local Lemma diagonal_agree n f g :
  (forall i j, (i+j = n)%nat -> f i j = g i j) -> diagonal n f = diagonal n g.
Proof.
  intro same. unfold diagonal. apply sum_z_agree.
  intros i index. apply in_seq in index. apply same. lia.
Qed.

Local Lemma diagonal_next_left n f :
  diagonal (S n) f = f 0%nat (S n) + diagonal n (fun i j => f (S i) j).
Proof.
  unfold diagonal. cbn [seq sum_z fold_right]. rewrite Nat.sub_0_r.
  change (f 0%nat (S n) + sum_z (seq 1 (S n)) (fun i => f i (S n-i)%nat) =
    f 0%nat (S n) + sum_z (seq 0 (S n)) (fun i => f (S i) (n-i)%nat)).
  rewrite <- seq_shift, sum_z_map. reflexivity.
Qed.

Local Lemma diagonal_next_right n f :
  diagonal (S n) f = diagonal n (fun i j => f i (S j)) + f (S n) 0%nat.
Proof.
  unfold diagonal. rewrite seq_S, sum_z_app.
  cbn [sum_z fold_right Nat.add]. rewrite Nat.sub_diag, Z.add_0_r.
  f_equal. apply sum_z_agree. intros i index. apply in_seq in index.
  now replace (S n - i)%nat with (S (n-i)) by lia.
Qed.

Local Lemma tensor_table_row x y k s f :
  row (tensor_complex K L) (tensor_table x y) k s f =
  diagonal k (fun i j => eval_pos (list_prod (x i s) (y j (tensor_side i s))) f).
Proof. unfold row, tensor_table, diagonal, sum_z. apply eval_pos_flat_map. Qed.

Local Lemma tensor_table_value x y k s f :
  row (tensor_complex K L) (tensor_table x y) k s f =
  diagonal k (fun i j => row K x i s (fun a => row L y j (tensor_side i s) (fun b => f (a,b)))).
Proof.
  rewrite tensor_table_row. apply diagonal_agree. intros i j _. apply eval_pos_product.
Qed.


Local Definition left_boundary x y i j s f :=
  row L y j (tensor_side i s) (fun b => row K x i s (boundary_test K (fun a => f (a,b)))).

Local Definition right_boundary x y i j s f :=
  koszul_sign i * row K x i s
    (fun a => row L y j (tensor_side i s) (boundary_test L (fun b => f (a,b)))).

Local Lemma tensor_block_boundary x y i j s f :
  Forall (fun a => dc_degree a = i) (x i s) ->
  eval_pos (list_prod (x i s) (y j (tensor_side i s))) (boundary_test (tensor_complex K L) f) =
  left_boundary x y i j s f + right_boundary x y i j s f.
Proof.
  intros graded. rewrite eval_pos_product.
  unfold eval_pos, left_boundary, right_boundary, row, boundary_test.
  rewrite <- (evaluate_swap (positive_chain (x i s)) (positive_chain (y j (tensor_side i s)))
    (fun a b => evaluate (dc_boundary a) (fun c => f (c,b)))).
  rewrite <- evaluate_factor_left, <- evaluate_sum.
  apply evaluate_agree. intros a coeff inside.
  apply in_map_iff in inside as (a' & same & member). injection same as same_a _. subst a'.
  rewrite Forall_forall in graded. specialize (graded a member).
  rewrite <- evaluate_factor_left, <- evaluate_sum.
  apply evaluate_agree. intros b coeff' _.
  change (evaluate (tensor_boundary K L (a,b)) f =
    evaluate (dc_boundary a) (fun c => f (c,b)) +
    koszul_sign i * evaluate (dc_boundary b) (fun c => f (a,c))).
  now rewrite evaluate_tensor_boundary, graded.
Qed.

Local Lemma row_zero_boundary C n (x : table C) s f :
  nu_cell C n x -> row C x 0 s (boundary_test C f) = 0.
Proof.
  intros valid. unfold row.
  transitivity (eval_pos (x 0%nat s) (fun _ => 0)); [|apply evaluate_zero].
  apply eval_pos_agree. intros a inside.
  unfold boundary_test. rewrite boundary_degree_zero; [reflexivity|].
  pose proof (nu_grade _ _ _ valid O s) as graded.
  rewrite Forall_forall in graded. now apply graded.
Qed.

Local Lemma left_boundary_zero n x y j s f :
  nu_cell K n x -> left_boundary x y 0 j s f = 0.
Proof.
  intro valid. unfold left_boundary. unfold row at 1.
  transitivity (eval_pos (y j (tensor_side 0 s)) (fun _ => 0)); [|apply evaluate_zero].
  apply eval_pos_agree. intros b _. now apply (row_zero_boundary K n).
Qed.

Local Lemma right_boundary_zero m x y i s f :
  nu_cell L m y -> right_boundary x y i 0 s f = 0.
Proof.
  intro valid. unfold right_boundary. unfold row at 1.
  assert (empty : eval_pos (x i s)
    (fun a => row L y 0%nat (tensor_side i s) (boundary_test L (fun b => f (a,b)))) = 0).
  { transitivity (eval_pos (x i s) (fun _ => 0)); [|apply evaluate_zero].
    apply eval_pos_agree. intros a _. now apply (row_zero_boundary L m). }
  change (koszul_sign i * eval_pos (x i s)
    (fun a => row L y 0%nat (tensor_side i s) (boundary_test L (fun b => f (a,b)))) = 0).
  rewrite empty. ring.
Qed.

Local Lemma koszul_sign_odd i : koszul_sign i = if Nat.odd i then -1 else 1.
Proof.
  induction i as [|i IH]; [reflexivity|].
  cbn [koszul_sign]. rewrite IH, Nat.odd_succ, <- Nat.negb_odd.
  now destruct (Nat.odd i).
Qed.

Local Lemma tensor_boundary_diagonal n m x y i j s f :
  nu_cell K n x -> nu_cell L m y ->
  left_boundary x y (S i) j s f + right_boundary x y i (S j) s f =
  row K x i true (fun a => row L y j (tensor_side i true) (fun b => f (a,b))) -
  row K x i false (fun a => row L y j (tensor_side i false) (fun b => f (a,b))).
Proof.
  intros valid_x valid_y.
  unfold left_boundary, right_boundary.
  assert (dl : row L y j (tensor_side (S i) s)
    (fun b => row K x (S i) s (boundary_test K (fun a => f (a,b)))) =
    row K x i true (fun a => row L y j (tensor_side (S i) s) (fun b => f (a,b))) -
    row K x i false (fun a => row L y j (tensor_side (S i) s) (fun b => f (a,b)))).
  { transitivity (row L y j (tensor_side (S i) s)
      (fun b => row K x i true (fun a => f (a,b)) - row K x i false (fun a => f (a,b)))).
    - unfold row at 1 2. apply eval_pos_agree.
      intros b _. exact (nu_boundary _ _ _ valid_x i s _).
    - unfold row. rewrite evaluate_subtract. now rewrite !(evaluate_swap (positive_chain (y j (tensor_side (S i) s)))). }
  assert (dr : row K x i s
    (fun a => row L y (S j) (tensor_side i s) (boundary_test L (fun b => f (a,b)))) =
    row K x i s (fun a => row L y j true (fun b => f (a,b))) -
    row K x i s (fun a => row L y j false (fun b => f (a,b)))).
  { transitivity (row K x i s
      (fun a => row L y j true (fun b => f (a,b)) - row L y j false (fun b => f (a,b)))).
    - unfold row at 1 2. apply eval_pos_agree.
      intros a _. exact (nu_boundary _ _ _ valid_y j (tensor_side i s) _).
    - unfold row. apply evaluate_subtract. }
  rewrite dl, dr, koszul_sign_odd. unfold tensor_side.
  rewrite Nat.odd_succ, <- Nat.negb_odd.
  destruct (Nat.odd i), s; cbn [xorb negb]; ring.
Qed.


Local Lemma diagonal_add n f g :
  diagonal n (fun i j => f i j + g i j) = diagonal n f + diagonal n g.
Proof. unfold diagonal. apply sum_z_add. Qed.

Local Lemma diagonal_sub n f g :
  diagonal n (fun i j => f i j - g i j) = diagonal n f - diagonal n g.
Proof. unfold diagonal. apply sum_z_sub. Qed.

Local Lemma tensor_table_boundary n m x y k :
  nu_cell K n x -> nu_cell L m y -> row_equation (tensor_complex K L) (tensor_table x y) k.
Proof.
  intros valid_x valid_y s f.
  rewrite tensor_table_row.
  transitivity (diagonal (S k) (fun i j => left_boundary x y i j s f + right_boundary x y i j s f)).
  - apply diagonal_agree. intros i j _. apply tensor_block_boundary.
    exact (nu_grade _ _ _ valid_x i s).
  - rewrite diagonal_add, diagonal_next_left at 1.
    rewrite diagonal_next_right at 1.
    rewrite (left_boundary_zero n x y (S k) s f valid_x),
      (right_boundary_zero m x y (S k) s f valid_y), Z.add_0_l, Z.add_0_r.
    rewrite !tensor_table_value, <- diagonal_add, <- diagonal_sub.
    apply diagonal_agree. intros i j _. now apply (tensor_boundary_diagonal n m).
Qed.

Local Lemma flat_map_nil_in {A B} (f : A -> list B) xs :
  (forall i, In i xs -> f i = []) -> flat_map f xs = [].
Proof.
  induction xs as [|i xs IH]; cbn [flat_map]; [reflexivity|].
  intro none. rewrite none by now left. apply IH. intros j inside. apply none. now right.
Qed.

Local Lemma flat_map_single {A B} (f : A -> list B) xs i :
  NoDup xs -> In i xs ->
  (forall j, In j xs -> j <> i -> f j = []) -> flat_map f xs = f i.
Proof.
  intros distinct. induction distinct as [|j xs absent distinct IH]; intros inside only.
  - contradiction.
  - cbn [flat_map]. destruct inside as [<-|inside].
    + rewrite flat_map_nil_in, app_nil_r; [reflexivity|].
      intros k occurs. apply only; [now right|intros ->; contradiction].
    + rewrite (only j (or_introl eq_refl)) by (intros ->; contradiction).
      apply IH; [exact inside|intros k occurs; apply only; now right].
Qed.

Lemma tensor_table_top n m x y s :
  nu_cell K n x -> nu_cell L m y ->
  tensor_table x y (n+m)%nat s = list_prod (x n s) (y m (tensor_side n s)).
Proof.
  intros valid_x valid_y. unfold tensor_table.
  transitivity (list_prod (x n s) (y (n+m-n)%nat (tensor_side n s))).
  - apply (flat_map_single (fun i => list_prod (x i s) (y (n+m-i)%nat (tensor_side i s))) _ n); [apply seq_NoDup|apply in_seq; lia|].
    intros i index different. apply in_seq in index.
    destruct (Nat.lt_trichotomy i n) as [lower|[same|higher]]; [|contradiction|].
    + assert (empty : y (n+m-i)%nat (tensor_side i s) = []).
      { apply (nu_truncate _ _ _ valid_y). lia. }
      rewrite empty. induction (x i s); cbn [list_prod map app]; assumption || reflexivity.
    + rewrite (nu_truncate _ _ _ valid_x i s higher). reflexivity.
  - now replace (n+m-n)%nat with m by lia.
Qed.

Local Lemma tensor_table_top_row n m x y s f :
  nu_cell K n x -> nu_cell L m y ->
  row (tensor_complex K L) (tensor_table x y) (n+m) s f =
  row K x n s (fun a => row L y m (tensor_side n s) (fun b => f (a,b))).
Proof.
  intros valid_x valid_y. unfold row.
  rewrite tensor_table_top by assumption. apply eval_pos_product.
Qed.

Theorem tensor_table_cell n m x y :
  nu_cell K n x -> nu_cell L m y ->
  nu_cell (tensor_complex K L) (n+m) (tensor_table x y).
Proof.
  intros valid_x valid_y. constructor.
  - intros k s. apply Forall_forall. intros [a b] inside.
    apply tensor_table_in in inside as (i & j & <- & left & right).
    pose proof (nu_grade _ _ _ valid_x i s) as ga.
    pose proof (nu_grade _ _ _ valid_y j (tensor_side i s)) as gb.
    rewrite Forall_forall in ga, gb.
    change (dc_degree a + dc_degree b = i+j)%nat. now rewrite ga, gb.
  - intros s. rewrite tensor_table_value.
    change (row K x 0%nat s (fun a => row L y 0%nat s
      (fun b => dc_augmentation a * dc_augmentation b)) + 0 = 1).
    assert (aug : row K x 0%nat s (fun a => row L y 0%nat s
      (fun b => dc_augmentation a * dc_augmentation b)) = row K x 0%nat s dc_augmentation).
    { unfold row at 1 3. apply eval_pos_agree. intros a _.
      unfold row. rewrite evaluate_factor_left.
      change (dc_augmentation a * row L y 0%nat s dc_augmentation = dc_augmentation a).
      rewrite (nu_augment _ _ _ valid_y s). ring. }
    rewrite aug, (nu_augment _ _ _ valid_x s). ring.
  - intros k. now apply (tensor_table_boundary n m).
  - intros f. rewrite !tensor_table_top_row by assumption.
    transitivity (row K x n true (fun a => row L y m (tensor_side n false) (fun b => f (a,b)))).
    + exact (nu_top _ _ _ valid_x _).
    + unfold row at 1 3. apply eval_pos_agree. intros a _.
      unfold tensor_side. destruct (Nat.odd n); cbn [xorb];
        [symmetry|]; exact (nu_top _ _ _ valid_y _).
  - intros k s above.
    destruct (tensor_table x y k s) as [|[a b] tail] eqn:table_k; [reflexivity|].
    assert (inside : In (a,b) (tensor_table x y k s)) by (rewrite table_k; now left).
    apply tensor_table_in in inside as (i & j & <- & left & right).
    destruct (Nat.le_gt_cases i n) as [le|gt].
    + rewrite (nu_truncate _ _ _ valid_y j (tensor_side i s)) in right by lia. contradiction.
    + rewrite (nu_truncate _ _ _ valid_x i s gt) in left. contradiction.
Qed.

Lemma tensor_table_respects x x' y y' :
  table_eq K x x' -> table_eq L y y' ->
  table_eq (tensor_complex K L) (tensor_table x y) (tensor_table x' y').
Proof.
  intros left right k s f. rewrite !tensor_table_value.
  apply diagonal_agree. intros i j _. rewrite (left i s).
  unfold row at 1 3. apply eval_pos_agree. intros a _. apply right.
Qed.

Local Lemma tensor_left_zero x y k s :
  nu_cell K O x -> tensor_table x y k s = list_prod (x O s) (y k s).
Proof.
  intros zero. unfold tensor_table.
  transitivity (list_prod (x O s) (y (k-O)%nat (tensor_side O s))).
  - apply (flat_map_single (fun i => list_prod (x i s) (y (k-i)%nat (tensor_side i s))) _ O).
    + apply seq_NoDup.
    + apply in_seq. lia.
    + intros i _ positive. now rewrite (nu_truncate _ _ _ zero i s) by lia.
  - cbn [tensor_side Nat.odd xorb]. now rewrite Nat.sub_0_r.
Qed.

Local Lemma tensor_right_zero x y k s :
  nu_cell L O y -> tensor_table x y k s = list_prod (x k s) (y O (tensor_side k s)).
Proof.
  intros zero. unfold tensor_table.
  transitivity (list_prod (x k s) (y (k-k)%nat (tensor_side k s))).
  - apply (flat_map_single (fun i => list_prod (x i s) (y (k-i)%nat (tensor_side i s))) _ k).
    + apply seq_NoDup.
    + apply in_seq. lia.
    + intros i inside different. apply in_seq in inside.
      rewrite (nu_truncate _ _ _ zero (k-i)%nat (tensor_side i s)) by lia.
      induction (x i s); cbn [list_prod map app]; assumption || reflexivity.
  - now rewrite Nat.sub_diag.
Qed.

Lemma tensor_row_left_zero x y k s f : nu_cell K O x ->
  row (tensor_complex K L) (tensor_table x y) k s f =
  row K x O false (fun a => row L y k s (fun b => f (a,b))).
Proof.
  intro zero. transitivity (row K x O s (fun a => row L y k s (fun b => f (a,b)))).
  - unfold row at 1. rewrite tensor_left_zero by assumption. apply eval_pos_product.
  - destruct s; [symmetry; apply (nu_top _ _ _ zero)|reflexivity].
Qed.

Lemma tensor_row_right_zero x y k s f : nu_cell L O y ->
  row (tensor_complex K L) (tensor_table x y) k s f =
  row K x k s (fun a => row L y O false (fun b => f (a,b))).
Proof.
  intro zero. transitivity (row K x k s (fun a => row L y O (tensor_side k s) (fun b => f (a,b)))).
  - unfold row at 1. rewrite tensor_right_zero by assumption. apply eval_pos_product.
  - unfold row at 1 3. apply eval_pos_agree. intros a _.
    destruct (tensor_side k s); [symmetry; apply (nu_top _ _ _ zero)|reflexivity].
Qed.

Lemma tensor_face_left_zero x y k s : nu_cell K O x ->
  table_eq (tensor_complex K L)
    (tensor_table x (face L k s y))
    (face (tensor_complex K L) k s (tensor_table x y)).
Proof.
  intros zero i side f. rewrite tensor_row_left_zero by assumption.
  destruct (Nat.lt_trichotomy i k) as [lower|[->|higher]].
  - unfold row at 2 3. rewrite !face_below by assumption.
    symmetry. apply tensor_row_left_zero. exact zero.
  - unfold row at 2 3. rewrite !face_at.
    symmetry. apply tensor_row_left_zero. exact zero.
  - unfold row at 2 3. rewrite !face_above by assumption.
    unfold row. apply evaluate_zero.
Qed.

Lemma tensor_face_right_zero x y k s : nu_cell L O y ->
  table_eq (tensor_complex K L)
    (tensor_table (face K k s x) y)
    (face (tensor_complex K L) k s (tensor_table x y)).
Proof.
  intros zero i side f. rewrite tensor_row_right_zero by assumption.
  destruct (Nat.lt_trichotomy i k) as [lower|[->|higher]].
  - unfold row at 1 3. rewrite !face_below by assumption.
    symmetry. apply tensor_row_right_zero. exact zero.
  - unfold row at 1 3. rewrite !face_at.
    symmetry. apply tensor_row_right_zero. exact zero.
  - unfold row at 1 3. rewrite !face_above by assumption. reflexivity.
Qed.

End TensorTables.

(* Both nested diagonal sums evaluate the same triples i+j+l = n. *)
Local Lemma diagonal_assoc n h :
  diagonal n (fun p l => diagonal p (fun i j => h i j l)) =
  diagonal n (fun i q => diagonal q (fun j l => h i j l)).
Proof.
  revert h. induction n as [|n IH]; intros h.
  - reflexivity.
  - rewrite (diagonal_next_left n (fun p l => diagonal p (fun i j => h i j l))),
      (diagonal_next_left n (fun i q => diagonal q (fun j l => h i j l))).
    assert (split_first : diagonal n (fun p l => diagonal (S p) (fun i j => h i j l)) =
      diagonal n (fun p l => h O (S p) l + diagonal p (fun i j => h (S i) j l))).
    { apply diagonal_agree. intros p l _. apply diagonal_next_left. }
    rewrite split_first, diagonal_add, IH.
    rewrite (diagonal_next_left n (fun j l => h O j l)).
    change (h O O (S n) + 0 +
      (diagonal n (fun p l => h O (S p) l) + diagonal n (fun i q => diagonal q (fun j l => h (S i) j l))) =
      h O O (S n) + diagonal n (fun p l => h O (S p) l) +
      diagonal n (fun i q => diagonal q (fun j l => h (S i) j l))).
    ring.
Qed.

Local Lemma row_diagonal K x i s n f :
  row K x i s (fun a => diagonal n (fun j l => f a j l)) =
  diagonal n (fun j l => row K x i s (fun a => f a j l)).
Proof.
  assert (sums : forall entries (h : dc_basis K -> nat -> Z),
    row K x i s (fun a => sum_z entries (h a)) =
    sum_z entries (fun j => row K x i s (fun a => h a j))).
  { unfold row, sum_z. induction entries as [|j js IH]; intros h; cbn [fold_right].
    - apply evaluate_zero.
    - now rewrite evaluate_sum, IH. }
  unfold diagonal. apply sums.
Qed.

Local Lemma tensor_side_add i j s : tensor_side (i+j) s = tensor_side j (tensor_side i s).
Proof.
  unfold tensor_side. rewrite Nat.odd_add.
  now destruct (Nat.odd i), (Nat.odd j), s.
Qed.

Theorem tensor_table_associative_rows K L M x y z k s f :
  row (tensor_complex (tensor_complex K L) M)
    (tensor_table (tensor_complex K L) M (tensor_table K L x y) z) k s
    (fun p => f (let '((a,b),c) := p in (a,(b,c)))) =
  row (tensor_complex K (tensor_complex L M))
    (tensor_table K (tensor_complex L M) x (tensor_table L M y z)) k s f.
Proof.
  rewrite !tensor_table_value.
  transitivity (diagonal k (fun p l => diagonal p (fun i j =>
    row K x i s (fun a => row L y j (tensor_side i s) (fun b =>
      row M z l (tensor_side j (tensor_side i s)) (fun c => f (a,(b,c)))))))).
  - apply diagonal_agree. intros p l _. rewrite tensor_table_value.
    apply diagonal_agree. intros i j total. rewrite <- total, tensor_side_add. reflexivity.
  - rewrite diagonal_assoc. apply diagonal_agree. intros i q _.
    transitivity (row K x i s (fun a => diagonal q (fun j l =>
      row L y j (tensor_side i s) (fun b =>
        row M z l (tensor_side j (tensor_side i s)) (fun c => f (a,(b,c))))))).
    + symmetry. apply row_diagonal.
    + unfold row at 1 4. apply eval_pos_agree. intros a _.
      symmetry. apply tensor_table_value.
Qed.
