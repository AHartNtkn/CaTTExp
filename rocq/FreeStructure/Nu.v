From Stdlib Require Import Arith.PeanoNat Lists.List ZArith.BinInt setoid_ring.ZArithRing Lia.
From CaTTExp.FreeStructure Require Import DirectedComplex.
Import ListNotations.
Open Scope Z_scope.

(* Def 6 (§2). A table gives the negative and positive rows of a cell of
   νK. Both rows in each dimension lie in the positive monoid of K. *)
Section Nu.
Context (K : directed_complex).

Definition table := nat -> bool -> list (dc_basis K).

Definition row (x : table) i side f :=
  evaluate (positive_chain (x i side)) f.

Definition table_eq (x y : table) : Prop :=
  forall i side f, row x i side f = row y i side f.

Definition boundary_test (f : dc_basis K -> Z) (a : dc_basis K) : Z :=
  evaluate (dc_boundary a) f.

Definition row_equation (x : table) i : Prop :=
  forall side f, row x (S i) side (boundary_test f) = row x i true f - row x i false f.

Record nu_cell (n : nat) (x : table) : Prop := {
  nu_grade : forall i side, Forall (fun a => dc_degree a = i) (x i side);
  nu_augment : forall side, row x O side dc_augmentation = 1;
  nu_boundary : forall i, row_equation x i;
  nu_top : forall f, row x n false f = row x n true f;
  nu_truncate : forall i side, (n < i)%nat -> x i side = []
}.

Lemma table_eq_refl x : table_eq x x.
Proof. intros i side f. reflexivity. Qed.

Lemma table_eq_sym x y : table_eq x y -> table_eq y x.
Proof. intros equal i side f. symmetry. apply equal. Qed.

Lemma table_eq_trans x y z : table_eq x y -> table_eq y z -> table_eq x z.
Proof. intros xy yz i side f. now rewrite xy, yz. Qed.

Definition face (k : nat) (side : bool) (x : table) : table :=
  fun i s =>
    match Nat.compare i k with
    | Lt => x i s
    | Eq => x k side
    | Gt => []
    end.

Lemma face_below k side x i s : (i < k)%nat -> face k side x i s = x i s.
Proof. intros lt. unfold face. now rewrite (proj2 (Nat.compare_lt_iff _ _) lt). Qed.

Lemma face_at k side x s : face k side x k s = x k side.
Proof. unfold face. now rewrite Nat.compare_refl. Qed.

Lemma face_above k side x i s : (k < i)%nat -> face k side x i s = [].
Proof. intros gt. unfold face. now rewrite (proj2 (Nat.compare_gt_iff _ _) gt). Qed.

Lemma face_respects k side x y : table_eq x y -> table_eq (face k side x) (face k side y).
Proof.
  intros equal i s f. unfold row, face.
  destruct (Nat.compare i k); try reflexivity; apply equal.
Qed.

Lemma face_cell n k side x : nu_cell n x -> nu_cell k (face k side x).
Proof.
  intros [grade aug boundary top truncate]. constructor.
  - intros i s. destruct (Nat.lt_trichotomy i k) as [lower|[->|higher]].
    + rewrite face_below by assumption. apply grade.
    + rewrite face_at. apply grade.
    + rewrite face_above by assumption. constructor.
  - intros s. unfold row. destruct k.
    + rewrite face_at. apply aug.
    + rewrite face_below by lia. apply aug.
  - intros i s f. unfold row.
    destruct (Nat.lt_trichotomy i k) as [lower|[->|higher]].
    + rewrite !(face_below k side x i) by assumption.
      destruct (Nat.eq_dec (S i) k) as [same|neq].
      * rewrite same at 1. rewrite face_at, <- same. exact (boundary i side f).
      * rewrite face_below by lia. exact (boundary i s f).
    + rewrite face_above by lia. rewrite !face_at. cbn [positive_chain map evaluate]. ring.
    + rewrite !face_above by lia. reflexivity.
  - intros f. unfold row. now rewrite !face_at.
  - exact (fun i s above => face_above k side x i s above).
Qed.

Lemma face_top n x s : nu_cell n x -> table_eq (face n s x) x.
Proof.
  intros [grade aug boundary top truncate] i side f. unfold row.
  destruct (Nat.lt_trichotomy i n) as [lower|[->|higher]].
  - now rewrite face_below.
  - rewrite face_at. destruct side, s; try reflexivity; [exact (top f)|symmetry; exact (top f)].
  - now rewrite face_above, truncate.
Qed.

Lemma face_globular x j k r s : (j < k)%nat ->
  table_eq (face j r (face k s x)) (face j r x).
Proof.
  intros below i side f. unfold row, face.
  destruct (Nat.compare i j) eqn:position.
  - rewrite (proj2 (Nat.compare_lt_iff j k) below). reflexivity.
  - apply Nat.compare_lt_iff in position.
    rewrite (proj2 (Nat.compare_lt_iff i k) ltac:(lia)). reflexivity.
  - reflexivity.
Qed.

(* Identities keep a table and raise its dimension. *)
Lemma identity_cell n x : nu_cell n x -> nu_cell (S n) x.
Proof.
  intros [grade aug boundary top truncate]. constructor; try assumption.
  - intros f. unfold row. now rewrite !truncate by lia.
  - intros i side above. apply truncate. lia.
Qed.

Definition matches k x y := table_eq (face k true x) (face k false y).

Lemma matches_at k x y : matches k x y -> forall f, row x k true f = row y k false f.
Proof.
  intros equal f. specialize (equal k true f). unfold row in equal.
  now rewrite !face_at in equal.
Qed.

Lemma matches_below k x y : matches k x y ->
  forall i s f, (i < k)%nat -> row x i s f = row y i s f.
Proof.
  intros equal i s f lower. specialize (equal i s f). unfold row in equal.
  now rewrite !face_below in equal by assumption.
Qed.

(* Composition retains shared rows below k, splices the two rows in
   dimension k, and adds the chains in higher dimensions. *)
Definition compose (k : nat) (x y : table) : table :=
  fun i side =>
    match Nat.compare i k with
    | Lt => x i side
    | Eq => if side then y k true else x k false
    | Gt => x i side ++ y i side
    end.

Lemma compose_below k x y i side : (i < k)%nat ->
  row (compose k x y) i side = row x i side.
Proof.
  intros lower. unfold row, compose. now rewrite (proj2 (Nat.compare_lt_iff _ _) lower).
Qed.

Lemma compose_at k x y side f :
  row (compose k x y) k side f = if side then row y k true f else row x k false f.
Proof. unfold row, compose. rewrite Nat.compare_refl. now destruct side. Qed.

Lemma compose_above k x y i side f : (k < i)%nat ->
  row (compose k x y) i side f = row x i side f + row y i side f.
Proof.
  intros higher. unfold row, compose. rewrite (proj2 (Nat.compare_gt_iff _ _) higher).
  apply evaluate_positive_app.
Qed.

Lemma compose_cell n k x y : (k < n)%nat ->
  nu_cell n x -> nu_cell n y -> matches k x y -> nu_cell n (compose k x y).
Proof.
  intros dimension [gx ax dx tx vx] [gy ay dy ty vy] agreement. constructor.
  - intros i side. unfold compose. destruct (Nat.compare i k) eqn:position.
    + apply Nat.compare_eq_iff in position. subst i. destruct side; auto.
    + apply gx.
    + apply Forall_app. auto.
  - intros side. destruct k.
    + rewrite compose_at. destruct side; auto.
    + rewrite compose_below by lia. apply ax.
  - intros i side f. destruct (Nat.lt_trichotomy i k) as [lower|[->|higher]].
    + rewrite !(compose_below k x y i) by assumption.
      destruct (Nat.eq_dec (S i) k) as [same|away].
      * rewrite same at 1. rewrite compose_at. destruct side.
        -- rewrite (matches_below _ _ _ agreement i true f lower).
           rewrite (matches_below _ _ _ agreement i false f lower). now rewrite <- same, dy.
        -- now rewrite <- same, dx.
      * rewrite compose_below by lia. apply dx.
    + rewrite compose_above by lia. rewrite !compose_at.
      rewrite dx, dy, (matches_at _ _ _ agreement f). ring.
    + rewrite !compose_above by lia. rewrite dx, dy. ring.
  - intros f. rewrite !compose_above by assumption. now rewrite tx, ty.
  - intros i side higher. unfold compose. rewrite (proj2 (Nat.compare_gt_iff i k) ltac:(lia)).
    now rewrite vx, vy by assumption.
Qed.

Lemma compose_respects k x x' y y' :
  table_eq x x' -> table_eq y y' -> table_eq (compose k x y) (compose k x' y').
Proof.
  intros equal_x equal_y i side f.
  destruct (Nat.lt_trichotomy i k) as [lower|[->|higher]].
  - now rewrite !compose_below by assumption.
  - rewrite !compose_at. destruct side; auto.
  - now rewrite !compose_above, equal_x, equal_y by assumption.
Qed.

Lemma compose_source k x y : table_eq (face k false (compose k x y)) (face k false x).
Proof.
  intros i side f. unfold row, face. destruct (Nat.compare i k) eqn:position.
  - apply (compose_at k x y false f).
  - change (row (compose k x y) i side f = row x i side f).
    apply Nat.compare_lt_iff in position. now rewrite compose_below.
  - reflexivity.
Qed.

Lemma compose_target k x y : matches k x y ->
  table_eq (face k true (compose k x y)) (face k true y).
Proof.
  intros equal i side f. unfold row, face. destruct (Nat.compare i k) eqn:position.
  - apply (compose_at k x y true f).
  - change (row (compose k x y) i side f = row y i side f).
    apply Nat.compare_lt_iff in position. rewrite compose_below by assumption.
    now apply (matches_below _ _ _ equal).
  - reflexivity.
Qed.

Lemma face_compose_below j k side x y : (j < k)%nat ->
  table_eq (face j side (compose k x y)) (face j side x).
Proof.
  intros below i s f. unfold row, face. destruct (Nat.compare i j) eqn:position.
  - change (row (compose k x y) j side f = row x j side f). now rewrite compose_below.
  - change (row (compose k x y) i s f = row x i s f).
    apply Nat.compare_lt_iff in position. rewrite compose_below by lia. reflexivity.
  - reflexivity.
Qed.

Lemma face_compose_above j k side x y : (k < j)%nat ->
  table_eq (face j side (compose k x y)) (compose k (face j side x) (face j side y)).
Proof.
  intros below i s f. destruct (Nat.lt_trichotomy i j) as [lower|[->|higher]].
  - unfold row at 1. rewrite face_below by assumption.
    change (row (compose k x y) i s f = row (compose k (face j side x) (face j side y)) i s f).
    destruct (Nat.lt_trichotomy i k) as [lt|[->|gt]].
    + rewrite !compose_below by assumption. unfold row. now rewrite face_below.
    + rewrite !compose_at. unfold row. now rewrite !face_below.
    + rewrite !compose_above by assumption. unfold row. now rewrite !face_below.
  - rewrite compose_above by assumption.
    unfold row. rewrite !face_at. apply compose_above. assumption.
  - rewrite compose_above by lia. unfold row. rewrite !face_above by assumption. reflexivity.
Qed.

Lemma compose_left_unit k x : table_eq (compose k (face k false x) x) x.
Proof.
  intros i s f. destruct (Nat.lt_trichotomy i k) as [lower|[->|higher]].
  - rewrite compose_below by assumption. unfold row. now rewrite face_below.
  - rewrite compose_at. destruct s; [reflexivity|]. unfold row. now rewrite face_at.
  - rewrite compose_above by assumption. unfold row. now rewrite face_above.
Qed.

Lemma compose_right_unit k x : table_eq (compose k x (face k true x)) x.
Proof.
  intros i s f. destruct (Nat.lt_trichotomy i k) as [lower|[->|higher]].
  - now rewrite compose_below.
  - rewrite compose_at. destruct s; [|reflexivity]. unfold row. now rewrite face_at.
  - rewrite compose_above by assumption. unfold row. rewrite face_above by assumption.
    cbn [positive_chain map evaluate]. ring.
Qed.

Lemma compose_associative k x y z :
  table_eq (compose k (compose k x y) z) (compose k x (compose k y z)).
Proof.
  intros i side f. destruct (Nat.lt_trichotomy i k) as [lower|[->|higher]].
  - now rewrite !compose_below.
  - destruct side; now rewrite !compose_at.
  - rewrite !compose_above by assumption. ring.
Qed.

Lemma compose_interchange k l x y u v : (k < l)%nat ->
  table_eq (compose l (compose k x y) (compose k u v))
           (compose k (compose l x u) (compose l y v)).
Proof.
  intros below i side f.
  destruct (Nat.lt_trichotomy i k) as [lower|[->|higher]].
  - repeat rewrite compose_below by lia. reflexivity.
  - rewrite compose_below by lia. rewrite !compose_at.
    destruct side; rewrite compose_below by assumption; reflexivity.
  - destruct (Nat.lt_trichotomy i l) as [lt|[->|gt]].
    + rewrite compose_below by assumption. rewrite !compose_above by assumption.
      now rewrite !compose_below by assumption.
    + rewrite (compose_above k (compose l x u) (compose l y v)) by assumption.
      rewrite !compose_at. destruct side; now rewrite compose_above.
    + repeat rewrite compose_above by lia. ring.
Qed.

Definition parallel_below k (x y : table) : Prop :=
  forall i side f, (i < k)%nat -> row x i side f = row y i side f.

Definition admissible_top k (x y : table) (c : list (dc_basis K)) : Prop :=
  Forall (fun a => dc_degree a = S k) c /\
  forall f, evaluate (positive_chain c) (boundary_test f) =
    row y k true f - row x k false f.

Definition fill k (x y : table) (c : list (dc_basis K)) : table :=
  fun i side =>
    match Nat.compare i (S k) with
    | Lt => compose k x y i side
    | Eq => c
    | Gt => []
    end.

Lemma fill_below k x y c i side : (i < S k)%nat ->
  fill k x y c i side = compose k x y i side.
Proof. intros lower. unfold fill. now rewrite (proj2 (Nat.compare_lt_iff _ _) lower). Qed.

Lemma fill_at k x y c side : fill k x y c (S k) side = c.
Proof. unfold fill. now rewrite Nat.compare_refl. Qed.

Lemma fill_above k x y c i side : (S k < i)%nat -> fill k x y c i side = [].
Proof. intros higher. unfold fill. now rewrite (proj2 (Nat.compare_gt_iff _ _) higher). Qed.

Lemma fill_row_below k x y c i side f : (i < S k)%nat ->
  row (fill k x y c) i side f = row (compose k x y) i side f.
Proof. intros lower. unfold row. now rewrite fill_below. Qed.

Lemma fill_cell k x y c : nu_cell k x -> nu_cell k y -> parallel_below k x y ->
  admissible_top k x y c -> nu_cell (S k) (fill k x y c).
Proof.
  intros [gx ax dx tx vx] [gy ay dy ty vy] agree [grade balance]. constructor.
  - intros i side. destruct (Nat.lt_trichotomy i (S k)) as [lower|[->|higher]].
    + rewrite fill_below by assumption. unfold compose.
      destruct (Nat.compare i k) eqn:position.
      * apply Nat.compare_eq_iff in position. subst i. destruct side; auto.
      * apply gx.
      * apply Nat.compare_gt_iff in position. lia.
    + now rewrite fill_at.
    + rewrite fill_above by assumption. constructor.
  - intros side. rewrite fill_row_below by lia.
    destruct k; [rewrite compose_at; destruct side|rewrite compose_below by lia]; auto.
  - intros i side f. destruct (Nat.lt_trichotomy i k) as [lower|[->|higher]].
    + rewrite !fill_row_below by lia. rewrite !(compose_below k x y i) by assumption.
      destruct (Nat.eq_dec (S i) k) as [same|away].
      * rewrite same at 1. rewrite compose_at. destruct side.
        -- rewrite (agree i true f lower), (agree i false f lower). now rewrite <- same, dy.
        -- now rewrite <- same, dx.
      * rewrite compose_below by lia. apply dx.
    + rewrite !(fill_row_below k x y c k) by lia. rewrite !compose_at. unfold row. now rewrite fill_at.
    + assert (empty_boundary : row (fill k x y c) (S i) side (boundary_test f) = 0).
      { unfold row. now rewrite fill_above by lia. }
      rewrite empty_boundary. unfold row. destruct (Nat.eq_dec i (S k)) as [->|away].
      * rewrite !fill_at. ring.
      * now rewrite !fill_above by lia.
  - intros f. unfold row. now rewrite !fill_at.
  - apply fill_above.
Qed.

Lemma fill_face k side x y c : nu_cell k x -> nu_cell k y -> parallel_below k x y ->
  table_eq (face k side (fill k x y c)) (if side then y else x).
Proof.
  intros valid_x valid_y agree.
  apply (table_eq_trans _ (face k side (if side then y else x))).
  - intros i s f. unfold row, face.
    destruct (Nat.compare i k) eqn:position.
    + change (row (fill k x y c) k side f = row (if side then y else x) k side f).
      rewrite fill_row_below by lia. rewrite compose_at. now destruct side.
    + change (row (fill k x y c) i s f = row (if side then y else x) i s f).
      apply Nat.compare_lt_iff in position. rewrite fill_row_below by lia.
      rewrite compose_below by assumption. destruct side; [now apply agree|reflexivity].
    + reflexivity.
  - apply face_top. now destruct side.
Qed.

(* The existence half of the kernel's boundary test: a homogeneous
   nonnegative top chain is a filler exactly when its differential is
   the difference of the prescribed parallel boundaries. *)
Theorem filler_top_iff k x y c : nu_cell k x -> nu_cell k y -> parallel_below k x y ->
  (admissible_top k x y c <->
   exists z, nu_cell (S k) z /\ table_eq (face k false z) x /\
     table_eq (face k true z) y /\ z (S k) false = c).
Proof.
  intros valid_x valid_y agree. split.
  - intro admissible. exists (fill k x y c). split; [now apply fill_cell|]. repeat split.
    + now apply (fill_face k false).
    + now apply (fill_face k true).
    + apply fill_at.
  - intros (z & valid_z & source & target & <-). split.
    + now apply (nu_grade _ _ valid_z).
    + intro f. specialize (source k false f). specialize (target k true f).
      unfold row in source, target. rewrite face_at in source, target.
      fold (row z k false f) in source. fold (row z k true f) in target.
      fold (row x k false f) in source. fold (row y k true f) in target.
      rewrite <- source, <- target. apply (nu_boundary _ _ valid_z k false f).
Qed.

Theorem filler_eq_from_top k x y z z' :
  nu_cell (S k) z -> nu_cell (S k) z' ->
  table_eq (face k false z) x -> table_eq (face k false z') x ->
  table_eq (face k true z) y -> table_eq (face k true z') y ->
  chain_eq (positive_chain (z (S k) false)) (positive_chain (z' (S k) false)) ->
  table_eq z z'.
Proof.
  intros valid valid' source source' target target' top i side f.
  destruct (Nat.lt_trichotomy i k) as [lower|[->|higher]].
  - specialize (source i side f). specialize (source' i side f).
    unfold row in *. rewrite !face_below in source, source' by assumption.
    now rewrite source, source'.
  - assert (same : table_eq (face k side z) (face k side z')).
    { destruct side.
      - apply (table_eq_trans _ y _ target). now apply table_eq_sym.
      - apply (table_eq_trans _ x _ source). now apply table_eq_sym. }
    specialize (same k side f). unfold row in *. now rewrite !face_at in same.
  - destruct (Nat.eq_dec i (S k)) as [->|away].
    + destruct side.
      * rewrite <- (nu_top _ _ valid), <- (nu_top _ _ valid'). apply top.
      * apply top.
    + unfold row. now rewrite !nu_truncate with (n := S k) by (try assumption; lia).
Qed.

(* The carriers and operations of νK use the table equality above. *)
Definition nu (n : nat) := { x : table | nu_cell n x }.

Definition nu_equal n (x y : nu n) : Prop := table_eq (proj1_sig x) (proj1_sig y).

Definition nu_face n k side (x : nu n) : nu k :=
  exist _ (face k side (proj1_sig x)) (face_cell n k side _ (proj2_sig x)).

Definition nu_filler k (x y : nu k) (z : nu (S k)) : Prop :=
  nu_equal k (nu_face (S k) k false z) x /\
  nu_equal k (nu_face (S k) k true z) y.

Definition nu_identity n (x : nu n) : nu (S n) :=
  exist _ (proj1_sig x) (identity_cell n _ (proj2_sig x)).

Definition nu_compose n k (below : (k < n)%nat) (x y : nu n)
    (composable : matches k (proj1_sig x) (proj1_sig y)) : nu n :=
  exist _ (compose k (proj1_sig x) (proj1_sig y))
    (compose_cell n k _ _ below (proj2_sig x) (proj2_sig y) composable).

End Nu.
