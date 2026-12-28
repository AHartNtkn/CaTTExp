From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Import Syntax GraySupport GraySupportFacts DesArity StrictReach Pasting StrictInterpret StrictFaces OneCellCases.
Import ListNotations.

Section Disks.
Context {K : Type}.

Lemma disk_objects n : objects (disk (K:=K) (S n)) = [0; 1].
Proof.
  induction n as [|n IH]; [reflexivity|].
  unfold objects in *. cbn [disk entries] in *. rewrite !filter_app, !map_app in *.
  cbn [filter disk_ty snd] in *. rewrite !app_nil_r in *. exact IH.
Qed.

Lemma disk_endpoints n : endpoints (disk_ty (K:=K) (S n)) = Some (var 0, var 1).
Proof. induction n; [reflexivity|exact IHn]. Qed.

Lemma disk_type_support n i : 2 <= i -> i < n + n ->
  In [i] (type_support (disk_ty (K:=K) n)).
Proof.
  induction n as [|n IH]; intros lower upper; [lia|].
  destruct n as [|n]; [lia|].
  change (In [i] (type_support (disk_ty (K:=K) (S n)) ++
    [[S n + S n]] ++ [[S (S n + S n)]])).
  rewrite !in_app_iff.
  destruct (Nat.lt_ge_cases i (S n + S n)) as [below|above].
  - left. now apply IH.
  - right. assert (index : i = S n + S n \/ i = S (S n + S n)) by lia.
    destruct index as [-> | ->]; [left|right]; now left.
Qed.

Lemma disk_top_cell n : cell_term (disk (K:=K) n) (var (n + n)) (disk_ty n).
Proof. apply variable_cell; [exact (pasting_context_invariant _ (disk_pasting n))|apply disk_top_lookup]. Qed.
Theorem disk_identity_coherence n : gray_coherence (disk (K:=K) n) (disk_ty n) (var (n + n)) (var (n + n)) = true.
Proof. exact (same_refl _ _ _ (disk_top_cell n)). Qed.

Theorem disk_identity_side n :
  gray_side (disk (K:=K) n) (disk_ty n) (var (n + n)) (var (n + n)) = true.
Proof. apply same_accepted; [apply disk_pasting|apply disk_top_cell|apply disk_top_cell|apply disk_identity_coherence]. Qed.

End Disks.
