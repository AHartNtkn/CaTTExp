From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import SharedArgumentSubstitution.
From Stdlib Require Import List Lia.
Import ListNotations.

Fixpoint prepared_argument_judgment Γ args arity i :=
  match args, arity with
  | t :: rest, A :: tail =>
      match i with
      | 0 => Some (j_tm Γ t (shared_sub_ty rest A))
      | S j => prepared_argument_judgment Γ rest tail j
      end
  | _, _ => None
  end.

Theorem prepared_argument_judgment_exact Γ args arity ps i :
  subst_ok Γ args arity = Some ps ->
  i < length args ->
  prepared_argument_judgment Γ args arity i = nth_error ps i.
Proof.
  revert arity ps i.
  induction args as [|t args IH]; intros [|A arity] ps i computed inside;
    cbn [length subst_ok] in *; try discriminate; try lia.
  destruct (subst_ok Γ args arity) as [earlier|] eqn:tail; [|discriminate].
  injection computed as <-. destruct i as [|i].
  - cbn [prepared_argument_judgment nth_error]. now rewrite shared_sub_ty_eq.
  - cbn [prepared_argument_judgment nth_error]. apply IH; [exact tail|lia].
Qed.
