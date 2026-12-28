From Stdlib Require Import Arith.PeanoNat Lists.List Sorting.Permutation Lia.
From CaTTExp.FreeStructure Require Import GraySupport GraySupportFacts.
Import ListNotations.

(* Nonnegative chains are bags of basis tuples. Permutation is equality
   of multiplicities, with the count formulation used for chain equations. *)
Definition bag := list tuple.
Definition bag_eq := @Permutation tuple.

Definition tuple_eq_dec (x y : tuple) : {x = y} + {x <> y}.
Proof. apply list_eq_dec. apply Nat.eq_dec. Defined.

Lemma bag_counts X Y :
  bag_eq X Y <-> forall a, count_occ tuple_eq_dec X a = count_occ tuple_eq_dec Y a.
Proof. apply Permutation_count_occ. Qed.

Lemma bag_map_congr (f : tuple -> bag) X Y :
  bag_eq X Y -> bag_eq (flat_map f X) (flat_map f Y).
Proof.
  intros eq. induction eq; simpl.
  - constructor.
  - now apply Permutation_app_head.
  - rewrite !app_assoc. apply Permutation_app_tail, Permutation_app_comm.
  - now transitivity (flat_map f l').
Qed.

Lemma bag_map_fuse (f g : tuple -> bag) X :
  flat_map f (flat_map g X) = flat_map (fun a => flat_map f (g a)) X.
Proof. induction X; cbn; [reflexivity|]. now rewrite flat_map_app, IHX. Qed.

Inductive tower :=
| base : bag -> tower
| cell_step : tower -> tower -> bag -> tower.

Definition top X := match X with base c | cell_step _ _ c => c end.

Fixpoint tower_eq X Y : Prop :=
  match X, Y with
  | base c, base c' => bag_eq c c'
  | cell_step src dst c, cell_step src' dst' c' => tower_eq src src' /\ tower_eq dst dst' /\ bag_eq c c'
  | _, _ => False
  end.

Definition parallel X Y : Prop :=
  match X, Y with
  | base _, base _ => True
  | cell_step src dst _, cell_step src' dst' _ => tower_eq src src' /\ tower_eq dst dst'
  | _, _ => False
  end.

Fixpoint map_tower (F : tuple -> bag) X :=
  match X with
  | base c => base (flat_map F c)
  | cell_step src dst c => cell_step (map_tower F src) (map_tower F dst) (flat_map F c)
  end.

Lemma top_map F X : top (map_tower F X) = flat_map F (top X).
Proof. now destruct X. Qed.

Lemma map_tower_eq F X Y : tower_eq X Y -> tower_eq (map_tower F X) (map_tower F Y).
Proof.
  revert Y. induction X as [c|S IHs U IHu c]; intros [c'|S' U' c']; simpl; try contradiction.
  - apply bag_map_congr.
  - intros [s [u top_eq]]. split; [now apply IHs|].
    split; [now apply IHu|now apply bag_map_congr].
Qed.

Lemma map_parallel F X Y : parallel X Y -> parallel (map_tower F X) (map_tower F Y).
Proof.
  destruct X, Y; simpl; try tauto.
  intros [s u]. split; now apply map_tower_eq.
Qed.

Record complex := {
  basis : nat -> tuple -> Prop;
  boundary_piece : bool -> tuple -> bag
}.

Definition boundary_bag K b c := flat_map (boundary_piece K b) c.

(* d c = target - source, expressed without negative coefficients. *)
Definition chain_equation K c s u :=
  bag_eq (boundary_bag K true c ++ s) (boundary_bag K false c ++ u).

Fixpoint is_cell K n X : Prop :=
  match n, X with
  | 0, base c => exists w, bag_eq c [w] /\ basis K 0 w
  | S k, cell_step src dst c =>
      is_cell K k src /\ is_cell K k dst /\ parallel src dst /\
      chain_equation K c (top src) (top dst) /\ Forall (basis K (S k)) c
  | _, _ => False
  end.

Lemma is_cell_top K n X : is_cell K n X -> Forall (basis K n) (top X).
Proof.
  destruct n, X; simpl; try tauto.
  intros (w & counts & grade).
  apply (Permutation_Forall (Permutation_sym counts)).
  now constructor.
Qed.

Section Transport.
Context (K L : complex) (F : tuple -> bag).
Hypothesis preserves_basis : forall k w, basis K k w -> Forall (basis L k) (F w).
Hypothesis preserves_unit : forall w, basis K 0 w -> exists v, bag_eq (F w) [v].
Hypothesis preserves_boundary : forall k w, basis K k w ->
  bag_eq (boundary_bag L true (F w) ++ flat_map F (boundary_piece K false w))
         (boundary_bag L false (F w) ++ flat_map F (boundary_piece K true w)).

Lemma map_basis n c :
  Forall (basis K n) c -> Forall (basis L n) (flat_map F c).
Proof.
  intros all. induction all; simpl; [constructor|].
  apply Forall_app. split; [now apply preserves_basis|assumption].
Qed.

Lemma map_boundary_count k c a :
  Forall (basis K k) c ->
  count_occ tuple_eq_dec (boundary_bag L true (flat_map F c)) a +
  count_occ tuple_eq_dec (flat_map F (boundary_bag K false c)) a =
  count_occ tuple_eq_dec (boundary_bag L false (flat_map F c)) a +
  count_occ tuple_eq_dec (flat_map F (boundary_bag K true c)) a.
Proof.
  intros all. induction all as [|w c valid all IH]; [reflexivity|].
  pose proof (proj1 (bag_counts _ _) (preserves_boundary k w valid) a) as boundary_eq.
  unfold boundary_bag in *. cbn [flat_map].
  rewrite !flat_map_app, !count_occ_app in *. lia.
Qed.

Lemma map_chain_equation n c s u :
  Forall (basis K n) c -> chain_equation K c s u ->
  chain_equation L (flat_map F c) (flat_map F s) (flat_map F u).
Proof.
  intros degree equation.
  pose proof (bag_map_congr F _ _ equation) as mapped.
  apply bag_counts. intros a.
  apply (proj1 (bag_counts _ _)) with (a := a) in mapped.
  pose proof (map_boundary_count n c a degree) as boundary_eq.
  unfold chain_equation, boundary_bag in *.
  rewrite !flat_map_app, !count_occ_app in *. lia.
Qed.

Theorem transport_cell n X : is_cell K n X -> is_cell L n (map_tower F X).
Proof.
  revert X. induction n as [|n IH]; intros [c|src dst c]; simpl; try contradiction.
  - intros (w & counts & basis_w).
    destruct (preserves_unit w basis_w) as [v vcounts].
    exists v. split.
    + transitivity (F w).
      * pose proof (bag_map_congr F _ _ counts) as mapped. simpl in mapped.
        now rewrite app_nil_r in mapped.
      * exact vcounts.
    + pose proof (preserves_basis 0 w basis_w) as degree.
      apply (Permutation_Forall vcounts) in degree. now inversion degree.
  - intros (source & target & par & equation & degree).
    split; [now apply IH|]. split; [now apply IH|].
    split; [now apply map_parallel|]. split.
    + rewrite !top_map. now apply (map_chain_equation (S n)).
    + now apply map_basis.
Qed.

End Transport.
