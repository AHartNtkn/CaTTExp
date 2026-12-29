(* Thm 2. The substitution laws for complete lists of arguments between finite contexts. *)
From CaTTExp.Kernel Require Import Syntax Scope.
From CaTTExp Require Import Statements.
From CaTTExp.Facts Require Import Substitution.

Definition agree_below n (f g : nat -> tm) := forall i, i < n -> f i = g i.

Lemma up_sub_agree n m f g : agree_below n f g -> agree_below (m + n) (up_sub m f) (up_sub m g).
Proof.
  intros agree i bound. unfold up_sub. destruct (i <? m) eqn:test; [reflexivity|].
  apply Nat.ltb_ge in test. f_equal. apply agree. lia.
Qed.

Local Definition ty_agreement A := forall n f g,
  scoped_ty n A -> agree_below n f g -> sub_ty f A = sub_ty g A.
Local Definition tm_agreement t := forall n f g,
  scoped_tm n t -> agree_below n f g -> sub f t = sub g t.
Local Definition tel_agreement E := forall n f g,
  scoped_tel n E -> agree_below n f g -> sub_tel f E = sub_tel g E.
Local Definition sg_agreement P := forall n f g,
  scoped_sg n P -> agree_below n f g -> sub_sg f P = sub_sg g P.
Local Definition entry_agreement e := forall n f g,
  scoped_entry n e -> agree_below n f g -> sub_entry f e = sub_entry g e.
Local Definition value_agreement w := forall n f g,
  scoped_value n w -> agree_below n f g -> sub_value f w = sub_value g w.
Local Definition fam_agreement F := forall n f g,
  scoped_fam n F -> agree_below n f g -> sub_fam f F = sub_fam g F.

Local Definition motive_agreement M := forall n f g,
  scoped_motive n M -> agree_below n f g -> sub_motive f M = sub_motive g M.
Local Definition motive_value_agreement w := forall n f g,
  scoped_motive_value n w -> agree_below n f g -> sub_motive_value f w = sub_motive_value g w.

(* Arguments outside the ambient context cannot affect a well-scoped expression. *)
Lemma sub_agreement :
  (forall A, ty_agreement A) /\
  (forall t, tm_agreement t) /\
  (forall E, tel_agreement E) /\
  (forall P, sg_agreement P) /\
  (forall e, entry_agreement e) /\
  (forall w, value_agreement w) /\
  (forall F, fam_agreement F) /\
  (forall M, motive_agreement M) /\
  (forall w, motive_value_agreement w).
Proof.
  apply syntax_ind;
    unfold ty_agreement, tm_agreement, tel_agreement, sg_agreement, entry_agreement, value_agreement, fam_agreement,
      motive_agreement, motive_value_agreement;
    intros; simpl in *.
  all: repeat match goal with part : _ /\ _ |- _ => destruct part end.
  all: unfold sub_ty, sub, sub_tel, sub_sg, sub_entry, sub_value, sub_fam, sub_motive, sub_motive_value; simpl;
    try solve [eapply H0; eassumption]; f_equal; try solve [eauto using up_sub_agree].
  all: try solve [match goal with
    | each : list_all tm _ ?xs, inside : scoped_all (scoped_tm _) ?xs |- _ =>
      revert inside; induction each as [|head_term ih xs tail ih_tail]; cbn [scoped_all map];
      [reflexivity|]; intros [head rest]; f_equal;
      [eapply ih; eauto using up_sub_agree | apply ih_tail; exact rest]
  end].
  all: try solve [match goal with
    | each : list_all (tm * tm) _ ?xs, inside : scoped_faces scoped_tm _ ?xs |- _ =>
      revert inside; induction each as [|xy both xs tail ih_tail]; [reflexivity|];
      destruct both as [x ix y iy]; cbn [scoped_faces scoped_all map fst snd];
      intros [[inside_x inside_y] rest]; f_equal;
      [f_equal; [eapply ix | eapply iy]; eassumption | apply ih_tail; exact rest]
  end].
  match goal with
  | each : list_all entry _ ?es, inside : scoped_bindings _ _ _ ?es |- _ =>
    revert inside; induction each as [|e ih es tail ih_tail]; [reflexivity|]
  end.
  intros [head rest]. f_equal; [eapply ih; eauto using up_sub_agree | apply ih_tail; exact rest].
Qed.

Lemma sub_ty_agree A n f g : scoped_ty n A -> agree_below n f g -> sub_ty f A = sub_ty g A.
Proof. exact (proj1 sub_agreement A n f g). Qed.

Lemma sub_tm_agree t n f g : scoped_tm n t -> agree_below n f g -> sub f t = sub g t.
Proof. exact (proj1 (proj2 sub_agreement) t n f g). Qed.

Lemma sub_args_agree s n f g : scoped_args n s -> agree_below n f g -> sub_args f s = sub_args g s.
Proof.
  unfold scoped_args, sub_args.
  induction s as [|t s IH]; [reflexivity|].
  intros [head rest] agree. cbn [map]. f_equal; [eapply sub_tm_agree | apply IH]; eassumption.
Qed.

Lemma substitute_protected_type f n A :
  scoped_ty n A -> sub_ty (up_sub n f) A = A.
Proof.
  intros scope. transitivity (sub_ty var A).
  - apply (sub_ty_agree _ _ _ _ scope). intros i bound.
    unfold up_sub. apply Nat.ltb_lt in bound. now rewrite bound.
  - apply sub_ty_identity. intros i. reflexivity.
Qed.

Lemma substitute_closed_context f E :
  scoped_ctx 0 E -> sub_ctx f E = E.
Proof.
  induction E as [|A E IH]; intros scope; [reflexivity|].
  change (scoped_ty (length E + 0) A /\ scoped_ctx 0 E) in scope.
  destruct scope as [head tail]. rewrite Nat.add_0_r in head.
  cbn [sub_ctx]. rewrite (IH tail), substitute_protected_type by exact head. reflexivity.
Qed.

Lemma finite_ty_identity n A : scoped_ty n A -> A[^ ids n] = A.
Proof.
  intros scope. transitivity (sub_ty var A).
  - eapply sub_ty_agree; [exact scope | exact (at_ids n)].
  - apply sub_ty_identity. intros i. reflexivity.
Qed.

Lemma finite_tm_identity n t : scoped_tm n t -> t[! ids n] = t.
Proof.
  intros scope. transitivity (sub var t).
  - eapply sub_tm_agree; [exact scope | exact (at_ids n)].
  - apply sub_tm_identity. intros i. reflexivity.
Qed.

Lemma finite_args_identity n s : scoped_args n s -> compose_args s (ids n) = s.
Proof.
  intros scope. transitivity (sub_args var s).
  - eapply sub_args_agree; [exact scope | exact (at_ids n)].
  - apply sub_args_identity.
Qed.

Lemma finite_ty_comp A s t : scoped_ty (length s) A -> A[^ s][^ t] = A[^ compose_args s t].
Proof.
  intros scope. transitivity (sub_ty (compose_sub (at_ s) (at_ t)) A).
  - apply sub_ty_comp. reflexivity.
  - eapply sub_ty_agree; [exact scope|]. intros i bound. symmetry. now apply at_compose_args.
Qed.

Lemma finite_tm_comp u s t : scoped_tm (length s) u -> u[! s][! t] = u[! compose_args s t].
Proof.
  intros scope. transitivity (sub (compose_sub (at_ s) (at_ t)) u).
  - apply sub_tm_comp. reflexivity.
  - eapply sub_tm_agree; [exact scope|]. intros i bound. symmetry. now apply at_compose_args.
Qed.

Lemma finite_args_comp r s t : scoped_args (length s) r ->
  compose_args (compose_args r s) t = compose_args r (compose_args s t).
Proof.
  intros scope. transitivity (sub_args (compose_sub (at_ s) (at_ t)) r).
  - apply sub_args_comp.
  - eapply sub_args_agree; [exact scope|]. intros i bound. symmetry. now apply at_compose_args.
Qed.

Theorem finite_substitution_laws : Statements.Thm2.
Proof.
  repeat split.
  - exact finite_ty_identity.
  - exact finite_tm_identity.
  - exact finite_args_identity.
  - intros n A σ τ scope _ _. now apply finite_ty_comp.
  - intros n u σ τ scope _ _. now apply finite_tm_comp.
  - intros n ρ σ τ scope _ _. now apply finite_args_comp.
Qed.
