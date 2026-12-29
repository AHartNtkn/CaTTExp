(* List laws for operation-head bounds. *)
From CaTTExp.Kernel Require Import Syntax.
From CaTTExp.Kernel Require Export OperationHeads.

Lemma list_head_bound_iff {X : Type} (bound : X -> nat) xs n :
  list_head_bound bound xs <= n <-> Forall (fun x => bound x <= n) xs.
Proof.
  induction xs as [|x xs IH]; [cbn [list_head_bound fold_right]; split; auto using Nat.le_0_l|].
  change (Nat.max (bound x) (list_head_bound bound xs) <= n <-> Forall (fun x => bound x <= n) (x :: xs)).
  now rewrite Nat.max_lub_iff, IH, Forall_cons_iff.
Qed.

Lemma list_head_bound_app {X : Type} (bound : X -> nat) xs ys :
  list_head_bound bound (xs ++ ys) = Nat.max (list_head_bound bound xs) (list_head_bound bound ys).
Proof.
  induction xs as [|x xs IH]; [reflexivity|].
  change (Nat.max (bound x) (list_head_bound bound (xs ++ ys)) =
    Nat.max (Nat.max (bound x) (list_head_bound bound xs)) (list_head_bound bound ys)).
  now rewrite IH, Nat.max_assoc.
Qed.
