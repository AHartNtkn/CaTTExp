(* Scope of the inverse data for base change along the identity. *)
From CaTTExp.Kernel Require Import Scope SelfPull.
From CaTTExp.Facts Require Import ScopeTraversal ScopeReflection.
Import ListNotations.

Lemma self_pull_template_scope :
  scoped_tm 3 (fst (self_pull (var 0) (var 1) (var 2))).
Proof. apply check_tm_scope_sound. vm_compute. reflexivity. Qed.

Lemma self_pull_scopes_equal n E X p :
  scoped_tm n (fst (self_pull E X p)) <-> scoped_tm n (snd (self_pull E X p)).
Proof. reflexivity. Qed.

(* Only substitution at this template is needed to pass to ambient terms. *)
Lemma self_pull_scope_from_template n E X p :
  scoped_tm n E -> scoped_tm n X -> scoped_tm n p ->
  (fst (self_pull (var 0) (var 1) (var 2))) [! [E; X; p]] = fst (self_pull E X p) ->
  scoped_tm n (fst (self_pull E X p)) /\ scoped_tm n (snd (self_pull E X p)).
Proof.
  intros E_scope X_scope p_scope instantiated.
  assert (args : scoped_args n [E; X; p]) by exact (conj E_scope (conj X_scope (conj p_scope I))).
  assert (scope : scoped_tm n (fst (self_pull E X p))).
  { rewrite <- instantiated.
    apply (substitute_tm_scope _ 3 n (at_ [E; X; p])); [|exact self_pull_template_scope].
    intros i bound. exact (scoped_args_nth n [E; X; p] i args bound). }
  split; [exact scope|now apply self_pull_scopes_equal].
Qed.
