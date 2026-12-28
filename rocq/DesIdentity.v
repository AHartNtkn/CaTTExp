From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Import Syntax GraySupport GraySupportFacts DesArity StrictReach.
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

Theorem disk_identity_coherence n :
  gray_coherence (disk (K:=K) (S n)) (disk_ty (S n)) (var (S n + S n)) (var (S n + S n)) = true.
Proof.
  unfold gray_coherence, coherence_case.
  apply andb_true_iff. split.
  - unfold ends_ok. rewrite disk_endpoints, disk_objects. reflexivity.
  - apply andb_true_iff. split.
    + apply support_eqb_spec. tauto.
    + assert (full :
        variable_full (disk (K:=K) (S n)) (down (disk (K:=K) (S n))
          (term_support (var (S n + S n)) (disk_ty (K:=K) (S n)))) = true).
      { unfold variable_full. apply forallb_forall. intros i present.
      apply in_seq in present as [_ upper].
      rewrite disk_len in upper. rewrite Nat.max_r in upper by lia.
      apply orb_true_iff. rewrite disk_objects. destruct i as [|[|i]].
      * left. reflexivity.
      * left. reflexivity.
      * right. apply uses_variable_spec. exists [S (S i)]. split; [|now left].
        apply down_contains. unfold term_support. cbn [top_support].
        destruct (Nat.eq_dec (S (S i)) (S n + S n)) as [->|different]; [now left|].
        right. apply disk_type_support; lia. }
      apply andb_true_iff. split; exact full.
Qed.

Theorem disk_identity_side n :
  gray_side (disk (K:=K) n) (disk_ty n) (var (n + n)) (var (n + n)) = true.
Proof.
  destruct n as [|n]; [reflexivity|].
  apply orb_true_iff. left. apply disk_identity_coherence.
Qed.

End Disks.
