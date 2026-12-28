From Stdlib Require Import Arith.PeanoNat Lists.List Lia.
From CaTTExp.FreeStructure Require Import Syntax GraySupport StrictCell StrictComplex StrictOrder StrictCut.
Import ListNotations.

Section Radical.
Context {T : Type} (G : Ctx T) (x y : nat) (order : nat -> nat).
Hypothesis oriented : orients G order.
Local Abbreviation K := (tensor_complex G x y).
Local Abbreviation count := (count_occ tuple_eq_dec).

Hypothesis cut_is_cell : forall n s u c a,
  is_cell K (S n) (cell_step s u c) ->
  exists X, is_cell K n X /\ top X = tensor_cut G x y order a c (top s).

Hypothesis positive_face_exists : forall n w, basis K (S n) w ->
  exists a, In a (boundary_piece K true w).

Lemma boundary_count_ge sign X w a :
  In a (boundary_piece K sign w) ->
  count X w <= count (boundary_bag K sign X) a.
Proof.
  intros in_face. apply (proj1 (count_occ_In tuple_eq_dec _ _)) in in_face.
  induction X as [|b X IH]; [apply Nat.le_refl|].
  unfold boundary_bag in *; cbn [count_occ flat_map]. rewrite count_occ_app.
  destruct (tuple_eq_dec b w) as [->|]; lia.
Qed.

Definition radical n := forall X, is_cell K n X -> forall w, count (top X) w <= 1.
Definition boundary_bound n := forall s u c, is_cell K (S n) (cell_step s u c) ->
  forall a, count (top s) a + count (boundary_bag K true c) a <= 1.

Lemma radical_zero : radical 0.
Proof.
  intros [c|s u c] cell a; [|contradiction].
  destruct cell as (w & equal & _).
  pose proof (proj1 (bag_counts _ _) equal a) as counts.
  cbn [top]. rewrite counts. cbn [count_occ].
  destruct (tuple_eq_dec w a); lia.
Qed.

Lemma cut_bound n : radical n -> boundary_bound n.
Proof.
  intros radical_n s u c cell a.
  destruct (cut_is_cell n s u c a cell) as (X & cut_cell & top_cut).
  pose proof (radical_n X cut_cell a) as cut_bound.
  rewrite top_cut, (tensor_cut_pivot G x y order oriented) in cut_bound.
  exact cut_bound.
Qed.

Lemma next_radical n : boundary_bound n -> radical (S n).
Proof.
  intros layer [c|s u c] cell w; [contradiction|].
  cbn [top].
  destruct (count c w) eqn:count_w; [lia|].
  assert (present : In w c) by (apply (proj2 (count_occ_In tuple_eq_dec _ _)); lia).
  pose proof (is_cell_top _ _ _ cell) as all.
  apply Forall_forall with (x:=w) in all; [|exact present].
  destruct (positive_face_exists n w all) as [a face].
  pose proof (boundary_count_ge true c w a face) as bound.
  pose proof (layer s u c cell a) as boundary. lia.
Qed.

Theorem cell_radical n : radical n.
Proof. induction n; [apply radical_zero|now apply next_radical, cut_bound]. Qed.

Theorem cell_boundary_bound n s u c :
  is_cell K (S n) (cell_step s u c) ->
  forall a,
  count (top s) a + count (boundary_bag K true c) a <= 1 /\
  count (top u) a + count (boundary_bag K false c) a <= 1.
Proof.
  intros cell a.
  pose proof (cut_bound n (cell_radical n) s u c cell a) as bound.
  destruct cell as (_ & _ & _ & balance & _).
  pose proof (proj1 (bag_counts _ _) balance a) as counts.
  rewrite !count_occ_app in counts. split; lia.
Qed.

End Radical.
