From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import SharedArgumentSubstitution SourceSubstitution Substitution.
From Stdlib Require Import Lia.

(* The term counterpart of the checker's shared type instantiation. *)
Definition shared_sub_tm s t :=
  tr_tm nat (SharedArgumentSubstitution.shared_arg_at s (length s) (SharedArgumentSubstitution.shifted_arguments s)) Nat.add 0 t.

Lemma shared_sub_tm_eq s t : shared_sub_tm s t = sub (at_ s) t.
Proof.
  set (shifts := SharedArgumentSubstitution.shifted_arguments s).
  set (agree := fun depth (identity : nat -> tm) (substitution : nat -> tm) =>
    (forall i, identity i = var i) /\
    (forall i, substitution i = up_sub depth (at_ s) i)).
  assert (variables : forall depth identity substitution, agree depth identity substitution ->
    forall n, sub identity (SharedArgumentSubstitution.shared_arg_at s (length s) shifts depth n) = substitution n).
  { intros depth identity substitution [identity_eq substitution_eq] n.
    rewrite sub_tm_identity by exact identity_eq.
    rewrite SharedArgumentSubstitution.shared_arg_at_eq, substitution_eq; [reflexivity|].
    apply SharedArgumentSubstitution.shifted_arguments_sound. }
  assert (binders : forall m depth identity substitution, agree depth identity substitution ->
    agree (m + depth) (up_sub m identity) (up_sub m substitution)).
  { intros m depth identity substitution [identity_eq substitution_eq]. split.
    - intro i. unfold up_sub. destruct (i <? m) eqn:bound; [reflexivity|].
      apply Nat.ltb_ge in bound. rewrite identity_eq. cbn [wk ren tr_tm].
      f_equal. lia.
    - intro i. rewrite <- SharedArgumentSubstitution.up_sub_twice. unfold up_sub at 1 2.
      destruct (i <? m); [reflexivity|]. now rewrite substitution_eq. }
  pose proof (Logic.proj1 (Logic.proj2 (traverse_comp (SharedArgumentSubstitution.shared_arg_at s (length s) shifts)
    (fun f n => f n) (fun f n => f n) Nat.add up_sub up_sub agree variables binders))
    t 0 var (at_ s)) as traverse.
  assert (initial : agree 0 var (at_ s)).
  { split; [reflexivity|]. intro i. unfold up_sub.
    rewrite (Logic.proj2 (Nat.ltb_ge i 0)) by lia. rewrite Nat.sub_0_r. symmetry. apply wk_zero. }
  specialize (traverse initial).
  change (sub var (shared_sub_tm s t) = sub (at_ s) t) in traverse.
  now rewrite sub_tm_identity in traverse.
Qed.
