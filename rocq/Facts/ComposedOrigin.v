From Stdlib Require Import Lia Streams.
From CaTTExp.Kernel Require Import Rules.
From CaTTExp.Facts Require Import SharedArgumentSubstitution SharedPullbackSignature
  ConeSubstitution SourceSubstitution Substitution.
Import ListNotations.

Local Definition shifted_at terms shifts offset depth i :=
  if i <? depth then var i
  else SharedArgumentSubstitution.shared_arg_at terms (length terms) shifts
    (depth + offset) (i + offset).

Local Lemma shifted_at_exact terms shifts offset depth i :
  SharedArgumentSubstitution.shifts_sound terms shifts ->
  shifted_at terms shifts offset depth i =
    up_sub depth (fun v => wk offset (at_ terms v)) i.
Proof.
  intros valid. unfold shifted_at, up_sub.
  destruct (i <? depth) eqn:inside; [reflexivity|].
  apply Nat.ltb_ge in inside.
  rewrite SharedArgumentSubstitution.shared_arg_at_eq by exact valid.
  unfold up_sub.
  rewrite (Logic.proj2 (Nat.ltb_ge (i + offset) (depth + offset)) ltac:(lia)).
  replace (i + offset - (depth + offset)) with (i - depth) by lia.
  now rewrite wk_add.
Qed.

Local Definition substituted_scope_at offset args P :=
  tr_sg nat (shifted_at (map original_argument args) (prepared_arguments args) offset)
    Nat.add 0 P.

Local Definition substituted_term_at offset args t :=
  tr_tm nat (shifted_at (map original_argument args) (prepared_arguments args) offset)
    Nat.add 0 t.

Local Lemma substituted_lookup_exact offset args :
  let lookup := fun i => wk offset (at_ (map original_argument args) i) in
  (forall t, sub var (substituted_term_at offset args t) = sub lookup t) /\
  (forall P, sub_sg var (substituted_scope_at offset args P) = sub_sg lookup P).
Proof.
  set (terms := map original_argument args).
  set (lookup := fun i => wk offset (at_ terms i)).
  set (agree := fun depth (identity substitution : nat -> tm) =>
    (forall i, identity i = var i) /\ (forall i, substitution i = up_sub depth lookup i)).
  assert (variables : forall depth identity substitution, agree depth identity substitution ->
    forall i, sub identity (shifted_at terms (prepared_arguments args) offset depth i) = substitution i).
  { intros depth identity substitution [identity_eq substitution_eq] i.
    rewrite sub_tm_identity by exact identity_eq.
    rewrite shifted_at_exact by apply SharedPullbackSignature.prepared_arguments_exact.
    now rewrite substitution_eq. }
  assert (binders : forall m depth identity substitution, agree depth identity substitution ->
    agree (m + depth) (up_sub m identity) (up_sub m substitution)).
  { intros m depth identity substitution [identity_eq substitution_eq]. split.
    - now apply up_sub_identity.
    - intro i. rewrite <- SharedArgumentSubstitution.up_sub_twice. unfold up_sub at 1 2.
      destruct (i <? m); [reflexivity|]. now rewrite substitution_eq. }
  pose proof (traverse_comp (shifted_at terms (prepared_arguments args) offset)
    (fun f i => f i) (fun f i => f i) Nat.add up_sub up_sub agree variables binders)
      as (_ & on_terms & _ & on_signatures & _).
  assert (root : agree 0 var lookup).
  { split; [reflexivity|]. intro i. unfold up_sub.
    rewrite (Logic.proj2 (Nat.ltb_ge i 0) ltac:(lia)), Nat.sub_0_r.
    symmetry. apply wk_zero. }
  split.
  - intro t. exact (on_terms t 0 var lookup root).
  - intro P. exact (on_signatures P 0 var lookup root).
Qed.

Local Lemma substituted_scope_at_exact offset args P :
  substituted_scope_at offset args P = wk_sg offset (prepared_signature_substitution args P).
Proof.
  pose proof (Logic.proj2 (substituted_lookup_exact offset args) P) as on_signatures.
  pose proof (sub_tm_identity (gen (substituted_scope_at offset args P) 0) var (fun _ => eq_refl))
    as no_substitution.
  injection no_substitution as no_substitution.
  change (sub_sg var (substituted_scope_at offset args P) = substituted_scope_at offset args P) in no_substitution.
  rewrite no_substitution in on_signatures.
  rewrite on_signatures, prepared_signature_substitution_exact, ConeSubstitution.wk_sg_as_sub.
  pose proof (sub_tm_comp (gen P 0) (at_ (map original_argument args)) (fun i => var (offset + i))
    (fun i => wk offset (at_ (map original_argument args) i))
    (fun i => eq_sym (wk_as_sub offset (at_ (map original_argument args) i)))) as exact.
  injection exact as result. symmetry. exact result.
Qed.

Local Lemma substituted_term_at_exact offset args t :
  substituted_term_at offset args t = wk offset (sub (at_ (map original_argument args)) t).
Proof.
  pose proof (Logic.proj1 (substituted_lookup_exact offset args) t) as on_terms.
  rewrite (sub_tm_identity _ var (fun _ => eq_refl)) in on_terms.
  rewrite on_terms, wk_as_sub.
  symmetry. apply sub_tm_comp. intro i. symmetry. apply wk_as_sub.
Qed.

Definition composed_origin (args : list prepared_argument) (P : sg) : generator_origin.
Proof.
  refine (GeneratorOrigin (prepared_signature_substitution args P)
    (tabulate (fun depth => SharedArgumentSubstitution.delay_signature (fun _ => substituted_scope_at depth args P)) 1) _).
  intro depth.
  rewrite SharedArgumentSubstitution.tabulate_at, Nat.add_1_r.
  change (substituted_scope_at (S depth) args P = wk_sg (S depth) (prepared_signature_substitution args P)).
  apply substituted_scope_at_exact.
Defined.

Definition composed_argument (args : list prepared_argument) (t : tm) : prepared_argument.
Proof.
  refine (PreparedArgument (substituted_term_at 0 args t)
    (tabulate (fun depth => delay_term (fun _ => substituted_term_at depth args t)) 1) _).
  intro depth.
  rewrite SharedArgumentSubstitution.tabulate_at, Nat.add_1_r.
  change (substituted_term_at (S depth) args t = wk (S depth) (substituted_term_at 0 args t)).
  now rewrite !substituted_term_at_exact, wk_zero.
Defined.

Lemma composed_argument_exact args t :
  original_argument (composed_argument args t) = sub (at_ (map original_argument args)) t.
Proof.
  cbn [composed_argument original_argument].
  now rewrite substituted_term_at_exact, wk_zero.
Qed.

Definition prepared_at (arg : prepared_argument) offset :=
  match offset with
  | 0 => original_argument arg
  | S depth => force_term (Str_nth depth (weakened_argument arg))
  end.

Lemma prepared_at_exact arg offset :
  prepared_at arg offset = wk offset (original_argument arg).
Proof. destruct offset; [symmetry; apply wk_zero|apply weakened_argument_exact]. Qed.

Definition shift_argument (offset : nat) (arg : prepared_argument) : prepared_argument.
Proof.
  refine (PreparedArgument (prepared_at arg offset)
    (tabulate (fun depth => delay_term (fun _ => prepared_at arg depth)) (S offset)) _).
  intro depth. rewrite SharedArgumentSubstitution.tabulate_at.
  change (prepared_at arg (depth + S offset) = wk (S depth) (prepared_at arg offset)).
  rewrite !prepared_at_exact, wk_add. f_equal. lia.
Defined.

Lemma shift_argument_exact arg offset :
  original_argument (shift_argument offset arg) = wk offset (original_argument arg).
Proof. apply prepared_at_exact. Qed.

Definition signature_at origin offset :=
  match offset with
  | 0 => signature_of_origin origin
  | S depth => SharedArgumentSubstitution.force_signature (Str_nth depth (origin_shifts origin))
  end.

Lemma signature_at_exact origin offset :
  signature_at origin offset = wk_sg offset (signature_of_origin origin).
Proof.
  destruct offset; [symmetry; apply StructureSourceSubstitution.wk_sg_zero|apply origin_shifts_exact].
Qed.

Lemma composed_origin_exact args P :
  signature_of_origin (composed_origin args P) = sub_sg (at_ (map original_argument args)) P.
Proof. cbn [composed_origin signature_of_origin]. apply prepared_signature_substitution_exact. Qed.
