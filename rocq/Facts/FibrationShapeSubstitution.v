(* Substitution in the fixed signature templates used by fibrations. *)
From CaTTExp.Kernel Require Import Limits Scope.
From CaTTExp.Facts Require Import ScopeReflection SourceSubstitution.
Import ListNotations.

Local Lemma sig_substitution f d n es args :
  scoped_sg (length args)
    (Sg d (fold_left (fun es e => record es (lower_entry (n + total entry_size es) e) :: es) es [])) ->
  sub_sg f (sig d n es args) = sig d n es (sub_args f args).
Proof.
  unfold sig, sig_with. intros scoped.
  match goal with |- sub_sg _ (sub_sg _ ?P) = _ => set (template := P) in * end.
  assert (scope : scoped_tm (length (rev args)) (gen template 0)) by now rewrite length_rev.
  pose proof (subst_scoped_macro f (gen template 0) (rev args) scope) as same.
  assert (rev_args : sub_args f (rev args) = rev (sub_args f args)) by apply map_rev.
  rewrite rev_args in same.
  exact (f_equal (fun t => match t with gen P _ => P | _ => Sg Last [] end) same).
Qed.

Lemma comma_sig_substitution f v s E X p :
  sub_sg f (comma_sg v s E X p) = comma_sg v s (sub f E) (sub f X) (sub f p).
Proof.
  unfold comma_sg. change [sub f E; sub f X; sub f p] with (sub_args f [E; X; p]).
  apply sig_substitution. destruct v,s; apply check_sg_scope_sound; vm_compute; reflexivity.
Qed.

Lemma lsg_substitution f v s T E u :
  sub_sg f (Lsg v s T E u) = Lsg v s (sub f T) (sub f E) (sub f u).
Proof.
  unfold Lsg. change [sub f T; sub f E; sub f u] with (sub_args f [T; E; u]).
  apply sig_substitution. destruct v,s; apply check_sg_scope_sound; vm_compute; reflexivity.
Qed.

Lemma rsg_substitution f v s E X p T u u' a :
  sub_sg f (Rsg v s E X p T u u' a) =
    Rsg v s (sub f E) (sub f X) (sub f p) (sub f T) (sub f u) (sub f u') (sub f a).
Proof.
  unfold Rsg. cbn zeta.
  change [sub f E; sub f X; sub f p; sub f T; sub f u; sub f u'; sub f a]
    with (sub_args f [E; X; p; T; u; u'; a]).
  apply sig_substitution. destruct v,s; apply check_sg_scope_sound; vm_compute; reflexivity.
Qed.
