(* The duals of the disk and of the context of a vertical composite. Both are
   the same context, with the entries in another order. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Import Syntax Pasting DerivedWithBase PasteTree Duality PasteDual DesArity.
Import ListNotations.

Section Shapes.
Context {K : Type}.
Fixpoint tower (n : nat) (f : forest) : forest := match n with 0 => f | S n => br (tower n f) leaf end.
Definition two : forest := br leaf (br leaf leaf).
Lemma gen_tower f n : forall k, fst (gen (K := K) (tower n f) (disk_ty k) (k + k) (disk k)) =
  fst (gen f (disk_ty (n + k)) ((n + k) + (n + k)) (disk (n + k))).
Proof.
  induction n as [|n IH]; intros k; [reflexivity|]. cbn [tower gen fst]. rewrite disk_len.
  change (extend (extend (disk k) (disk_ty k)) (arr (disk_ty k) (var (k + k)) (var (S (k + k))))) with (@disk K (S k)).
  change (arr (disk_ty k) (var (k + k)) (var (S (k + k)))) with (@disk_ty K (S k)).
  replace (S (S (k + k))) with (S k + S k) by lia. rewrite IH. now replace (n + S k) with (S n + k) by lia.
Qed.
Lemma disk_tower n : ctx_of (K := K) (tower n leaf) = disk n.
Proof. unfold ctx_of. pose proof (gen_tower leaf n 0) as h. replace (n + 0) with n in h by lia. exact h. Qed.
Lemma composition_tower n : ctx_of (K := K) (tower n two) = composition_context n.
Proof.
  unfold ctx_of. pose proof (gen_tower two n 0) as h. replace (n + 0) with n in h by lia. etransitivity; [exact h|].
  cbn [two gen fst len]. rewrite disk_len. unfold composition_context. cbn [disk disk_ty]. now replace (S (S (S (n + n)))) with (3 + (n + n)) by lia.
Qed.
Lemma rev_tower f n : rev_acc f leaf = f -> rev_acc (tower n f) leaf = tower n f.
Proof. intros h. induction n as [|n IH]; [exact h|]. cbn [tower rev_acc]. now rewrite IH. Qed.
Lemma dual_tower f n : rev_acc f leaf = f -> dual_forest f = f -> dual_forest (tower n f) = tower n f.
Proof. intros h g. destruct n as [|n]; [exact g|]. cbn [tower dual_forest]. now rewrite rev_tower. Qed.

(* Where the entries come from. The entries below 2n are the boundary, which D exchanges in pairs from dimension 1 on. *)
Definition other (i : nat) : nat := if Nat.ltb i 2 then i else if Nat.even i then S i else pred i.
(* The labels of the dual above the cell z, whose edges are numbered from z + 1 *)
Definition above (f : forest) z := labs (fst (ldual_ch (posf f (S z)) z lleaf)).
Definition source (f : forest) z := snd (ldual_ch (posf f (S z)) z lleaf).
Lemma above_br f z : above (br f leaf) z = z :: source f (S (S z)) :: above f (S (S z)).
Proof. unfold above, source. cbn [posf ldual_ch fst labs]. now rewrite app_nil_r. Qed.
Lemma source_br f z : source (br f leaf) z = S z. Proof. reflexivity. Qed.
Lemma above_tower f n : forall z j, j < S (n + n) -> nth j (above (tower (S n) f) z) 0 = if Nat.even j then z + j else S (S (z + j)).
Proof.
  induction n as [|n IH]; intros z j below; cbn [tower]; rewrite above_br.
  - destruct j; [cbn; lia|lia].
  - destruct j as [|[|j]]; [cbn; lia|cbn [nth Nat.even]; cbn [tower]; rewrite source_br; lia|]. cbn [nth Nat.even]. etransitivity; [exact (IH (S (S z)) j ltac:(lia))|]. destruct (Nat.even j); lia.
Qed.
Lemma above_end f n : forall z j, nth (S (n + n) + j) (above (tower (S n) f) z) 0 = nth j (source f (S (S (z + (n + n)))) :: above f (S (S (z + (n + n))))) 0.
Proof.
  induction n as [|n IH]; intros z j; cbn [tower]; rewrite above_br.
  - cbn [plus nth]. now rewrite Nat.add_0_r.
  - replace (S (S n + S n) + j) with (S (S (S (n + n) + j))) by lia. cbn [nth]. etransitivity; [exact (IH (S (S z)) j)|]. now replace (S (S z) + (n + n)) with (z + (S n + S n)) by lia.
Qed.
Lemma dlab_tower f n : labs (dlab (ctx_of (K := K) (tower (S n) f))) = 1 :: source (tower n f) 2 :: above (tower n f) 2.
Proof. unfold dlab. rewrite parse_ctx_of. cbn [tower posf ldual_root labs]. now rewrite app_nil_r. Qed.
Lemma above_long f n : forall z, length (above (tower (S n) f) z) = S (S (n + n) + length (above f (S (S (z + (n + n)))))).
Proof.
  induction n as [|n IH]; intros z; cbn [tower]; rewrite above_br; cbn [length]; [cbn; now rewrite Nat.add_0_r|]. change (br (tower n f) leaf) with (tower (S n) f). rewrite IH.
  replace (S (S z) + (n + n)) with (z + (S n + S n)) by lia. lia.
Qed.
Lemma pcq_low f m i : 0 < m -> i < m + m -> pcq (ctx_of (K := K) (tower m f)) i = other i.
Proof.
  destruct m as [|n]; [lia|]. intros _ below. unfold pcq, other. rewrite dlab_tower. destruct i as [|[|[|i]]]; try reflexivity.
  - destruct n as [|n]; [lia|]. cbn [nth tower]. now rewrite source_br.
  - destruct n as [|n]; [lia|]. cbn [nth]. rewrite (nth_indep _ _ 0) by (rewrite above_long; lia). rewrite above_tower by lia.
    change (Nat.even (S (S (S i)))) with (Nat.even (S i)). rewrite Nat.even_succ, <- Nat.negb_even. destruct (Nat.even i); cbn; lia.
Qed.
Lemma pcq_high f m j : 0 < m -> j < S (length (above f (m + m))) -> pcq (ctx_of (K := K) (tower m f)) (m + m + j) = nth j (source f (m + m) :: above f (m + m)) 0.
Proof.
  destruct m as [|n]; [lia|]. intros _ below. unfold pcq. rewrite dlab_tower. replace (S n + S n) with (S (S (n + n))) in * by lia. cbn [plus].
  destruct n as [|n]; [exact (nth_indep (source f 2 :: above f 2) _ _ below)|]. replace (S (S (S n + S n + j))) with (S (S (S (S (n + n) + j)))) by lia. cbn [nth].
  rewrite (nth_indep _ _ 0) by (rewrite above_long; cbn [length] in *; replace (S (S (2 + (n + n)))) with (S (S (S n + S n))) by lia; lia). etransitivity; [exact (above_end f n 2 j)|].
  now replace (S (S (2 + (n + n)))) with (S (S (S n + S n))) by lia.
Qed.

Theorem dual_disk n : pcd (@disk K n) = disk n.
Proof. rewrite <- disk_tower at 1. unfold pcd, dlab. rewrite parse_ctx_of, erase_ldual_root, erase_posf, dual_tower by reflexivity. apply disk_tower. Qed.
Theorem dual_composition n : pcd (@composition_context K n) = composition_context n.
Proof. rewrite <- composition_tower at 1. unfold pcd, dlab. rewrite parse_ctx_of, erase_ldual_root, erase_posf, dual_tower by reflexivity. apply composition_tower. Qed.
Theorem disk_entries n i : i <= n + n -> pcq (@disk K n) i = if Nat.ltb i (n + n) then other i else i.
Proof.
  intros le. rewrite <- disk_tower. destruct n as [|n]; [now replace i with 0 by lia|]. destruct (Nat.ltb_spec i (S n + S n)) as [lt|ge]; [apply pcq_low; lia|].
  replace i with (S n + S n + 0) at 1 by lia. rewrite pcq_high; [cbn [nth source posf ldual_ch snd]; lia|lia|lia].
Qed.
Theorem composition_low n i : i < n + n -> pcq (@composition_context K n) i = other i.
Proof. intros lt. rewrite <- composition_tower. apply pcq_low; lia. Qed.
Theorem composition_high n j : 0 < n -> j < 5 -> let k := n + n in pcq (@composition_context K n) (k + j) = nth j [k + 3; k + 1; k + 4; k; k + 2] 0.
Proof.
  intros pos lt k. rewrite <- composition_tower. unfold k. rewrite pcq_high by (cbn; lia). cbn. destruct j as [|[|[|[|[|]]]]]; lia.
Qed.
Theorem composition_objects j : j < 5 -> pcq (@composition_context K 0) j = j.
Proof. intros lt. rewrite <- composition_tower. destruct j as [|[|[|[|[|]]]]]; try reflexivity; lia. Qed.
End Shapes.
