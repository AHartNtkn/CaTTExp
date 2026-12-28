(* Scope of displayed inputs and prefix records under a new entry. *)
From Stdlib Require Import Lia.
From CaTTExp.Kernel Require Import Places Scope.
From CaTTExp.Facts Require Import ScopeTraversal SourceSubstitution.

Lemma term_record_cons e es t r :
  recorded es t (Some r) -> recorded (e :: es) (wk (entry_size e) t) (Some r).
Proof.
  intros [inside [original <-]]. cbn [recorded length].
  split; [lia|].
  rewrite Nat.sub_succ_l by lia.
  cbn [firstn total].
  exists original. symmetry. apply wk_add.
Qed.

Lemma input_scopes n A :
  scoped_ty n A -> Forall (scoped_tm n) (inputs (view A)).
Proof.
  induction A as [|Xs Z|k g A IH x y].
  - intros. constructor.
  - intros [scoped _]. now apply scoped_all_iff_Forall.
  - intros [scoped _]. exact (IH scoped).
Qed.
