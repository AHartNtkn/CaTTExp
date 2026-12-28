From Stdlib Require Import Arith.PeanoNat Arith.Compare_dec Lists.List Lia.
From CaTTExp.FreeStructure Require Import StrictCell StrictInterpret StrictSupports.

Inductive subtower : nat -> tower -> nat -> tower -> Prop :=
| self_tower : forall n X, subtower n X n X
| source_tower : forall n s u c m X, subtower n s m X ->
    subtower (S n) (cell_step s u c) m X
| target_tower : forall n s u c m X, subtower n u m X ->
    subtower (S n) (cell_step s u c) m X.

Lemma subtower_le n X m Z : subtower n X m Z -> m <= n.
Proof. induction 1; lia. Qed.

Lemma subtower_cell K n X m Z :
  subtower n X m Z -> is_cell K n X -> is_cell K m Z.
Proof.
  induction 1; intros cell; [exact cell|apply IHsubtower|apply IHsubtower]; apply cell.
Qed.

Fixpoint iter_source steps X :=
  match steps, X with
  | S n, cell_step s _ _ => iter_source n s
  | _, _ => X
  end.

Lemma iter_source_congr steps X Y :
  tower_eq X Y -> tower_eq (iter_source steps X) (iter_source steps Y).
Proof.
  revert X Y. induction steps; intros [] []; cbn; intuition.
Qed.

Lemma parallel_refl X : parallel X X.
Proof. destruct X; cbn [parallel]; auto using tower_eq_refl. Qed.

Lemma parallel_sym X Y : parallel X Y -> parallel Y X.
Proof. destruct X, Y; simpl; try tauto; intuition auto using tower_eq_symm. Qed.

Lemma parallel_trans X Y Z : parallel X Y -> parallel Y Z -> parallel X Z.
Proof. destruct X, Y, Z; simpl; try tauto; intuition eauto using tower_eq_trans. Qed.

Lemma equal_parallel X Y : tower_eq X Y -> parallel X Y.
Proof. destruct X, Y; simpl; tauto. Qed.

Lemma parallel_iter_source steps X Y :
  parallel X Y -> parallel (iter_source steps X) (iter_source steps Y).
Proof.
  destruct steps as [|steps]; [auto|]. destruct X, Y; simpl; try tauto.
  intros [src _]. apply equal_parallel, iter_source_congr, src.
Qed.

Theorem subtowers_parallel K n X m Z :
  subtower n X m Z -> is_cell K n X ->
  parallel Z (iter_source (n - m) X).
Proof.
  induction 1 as [n X|n s u c m X sub IH|n s u c m X sub IH]; intros cell.
  - now rewrite Nat.sub_diag; apply parallel_refl.
  - replace (S n - m) with (S (n - m)) by (pose proof (subtower_le n s m X sub); lia).
    exact (IH (proj1 cell)).
  - replace (S n - m) with (S (n - m)) by (pose proof (subtower_le n u m X sub); lia).
    destruct cell as (_ & target & par & _). cbn [iter_source].
    eapply parallel_trans; [exact (IH target)|].
    apply parallel_iter_source. now apply parallel_sym.
Qed.

Lemma top_in_flatten X w : In w (top X) -> In w (flatten X).
Proof. destruct X; [auto|]. cbn. rewrite !in_app_iff. tauto. Qed.

Lemma subtower_flatten n X m Z w : subtower n X m Z -> In w (flatten Z) -> In w (flatten X).
Proof. induction 1; simpl; rewrite ?in_app_iff; tauto. Qed.

Lemma flat_subtower K n X w :
  is_cell K n X -> In w (flatten X) ->
  exists m Z, subtower n X m Z /\ In w (top Z).
Proof.
  revert X. induction n as [|n IH]; intros [c|s u c] cell found; try contradiction.
  - exists 0, (base c). now split; [constructor|].
  - cbn [flatten] in found. rewrite !in_app_iff in found.
    destruct cell as (src & dst & _).
    destruct found as [at_s|[at_u|at_top]].
    + destruct (IH s src at_s) as (m & Z & sub & member).
      exists m, Z. split; [now apply source_tower|exact member].
    + destruct (IH u dst at_u) as (m & Z & sub & member).
      exists m, Z. split; [now apply target_tower|exact member].
    + exists (S n), (cell_step s u c). now split; [constructor|].
Qed.

Lemma subtower_parent n X m Z : subtower n X m Z -> m < n ->
  exists s u c, subtower n X (S m) (cell_step s u c) /\ (Z = s \/ Z = u).
Proof.
  induction 1 as [n X|n s u c m X sub IH|n s u c m X sub IH]; intros lower; [lia| |].
  - destruct (Nat.eq_dec m n) as [->|different].
    + assert (same : X = s).
      { inversion sub; auto; match goal with H : subtower _ _ _ _ |- _ => pose proof (subtower_le _ _ _ _ H); lia end. }
      exists s, u, c. split; [constructor|now left].
    + destruct (IH ltac:(pose proof (subtower_le n s m X sub); lia)) as (s' & u' & c' & parent & found).
      exists s', u', c'. split; [now apply source_tower|exact found].
  - destruct (Nat.eq_dec m n) as [->|different].
    + assert (same : X = u).
      { inversion sub; auto; match goal with H : subtower _ _ _ _ |- _ => pose proof (subtower_le _ _ _ _ H); lia end. }
      exists s, u, c. split; [constructor|now right].
    + destruct (IH ltac:(pose proof (subtower_le n u m X sub); lia)) as (s' & u' & c' & parent & found).
      exists s', u', c'. split; [now apply target_tower|exact found].
Qed.
