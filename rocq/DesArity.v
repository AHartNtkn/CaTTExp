From Stdlib Require Import Arith.PeanoNat Lia.
From CaTTExp Require Import Syntax Pasting DerivedWithBase.

Section Disks.
Context {K : Type}.

Fixpoint disk_ty n : Ty K :=
  match n with
  | 0 => star
  | S m => arr (disk_ty m) (var (m + m)) (var (S (m + m)))
  end.

Fixpoint disk n : Ctx K :=
  match n with
  | 0 => extend empty star
  | S m => extend (extend (disk m) (disk_ty m)) (disk_ty (S m))
  end.

Lemma disk_len n : len (disk n) = S (n + n).
Proof. induction n; cbn [disk len]; [reflexivity|]. lia. Qed.

Lemma disk_dim n : dim K (disk_ty n) = n.
Proof. induction n; cbn [disk_ty dim]; congruence. Qed.

Lemma disk_dangling n : dangling (disk n) (n + n) (disk_ty n).
Proof.
  induction n as [|n IH]; [constructor|].
  cbn [disk disk_ty].
  replace (S n + S n) with (S (len (disk n))) by (rewrite disk_len; lia).
  rewrite <- (disk_len n).
  now apply pse.
Qed.

Lemma disk_top_lookup n : lookup (disk n) (n + n) = Some (disk_ty n).
Proof.
  destruct n as [|n]; [reflexivity|].
  cbn [disk]. replace (S n + S n) with (len (extend (disk n) (disk_ty n))).
  - apply last_lookup.
  - cbn [len]. rewrite disk_len. lia.
Qed.

Lemma disk_pasting n : pasting (disk n).
Proof.
  assert (descend : forall (G : Ctx K) n i, dangling G i (disk_ty n) -> pasting G).
  { intros G rank. induction rank as [|rank IH]; intros i d.
    - exact (ps G i d).
    - apply (IH (S (rank + rank))).
      exact (psd G i (disk_ty rank) (rank + rank) (S (rank + rank)) d). }
  exact (descend (disk n) n (n + n) (disk_dangling n)).
Qed.

Definition inverse_result n : Ty K :=
  arr (disk_ty n) (var (S (n + n))) (var (n + n)).

(* The context and the coherences of composition and identity, at any
   dimension. They read no marks; the (DES) interfaces of DesHeads.v and the
   Gray side condition of Core/Side.v use them. *)
Definition composition_context n : Ctx K :=
  extend (extend (disk (S n)) (disk_ty n))
    (arr (disk_ty n) (var (S (n + n))) (var (3 + (n + n)))).

Definition composition n bd f g alpha h beta : Tm K :=
  coh (composition_context n) (arr (disk_ty n) (var (n + n)) (var (3 + (n + n))))
    (sub_extend (sub_extend (sub_extend (sub_extend (sub_extend bd f) g) alpha) h) beta).

Definition identity n bd f : Tm K :=
  coh (disk n) (arr (disk_ty n) (var (n + n)) (var (n + n))) (sub_extend bd f).

Lemma composition_pasting n : pasting (composition_context n).
Proof.
  pose proof (psd _ _ (disk_ty n) (n + n) (S (n + n))
    (disk_dangling (S n))) as target.
  change (dangling (disk (S n)) (S (n + n)) (disk_ty n)) in target.
  pose proof (pse _ _ _ target) as added.
  rewrite disk_len in added.
  replace (S (S n + S n)) with (3 + (n + n)) in added by lia.
  cbn [len] in added.
  change (dangling (composition_context n) (4 + (n + n))
    (arr (disk_ty n) (var (S (n + n))) (var (3 + (n + n))))) in added.
  pose proof (psd _ _ _ _ _ added) as descend.
  clear -descend.
  assert (finish : forall (D : Ctx K) k i, dangling D i (disk_ty k) -> pasting D).
  { intros D k. induction k as [|k IH]; intros i d; [exact (ps D i d)|].
    exact (IH (S (k + k)) (psd D i (disk_ty k) _ _ d)). }
  exact (finish (composition_context n) n _ descend).
Qed.

End Disks.
