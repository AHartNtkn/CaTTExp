(* Composition of two terms with constant result types in their open variable. *)
From Stdlib Require Import Arith Lia.
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ConeSubstitution EqualityCongruenceTyping EqualityPointElimination Presupposition
  RenamingSound RenamingSyntax RenamingSubstitution ResultTypeFormation SignatureContextSubstitution
  SourceSubstitution SubstitutionJudgment TermFormation TypedRenaming.
Import ListNotations.

Definition head_update t i :=
  match i with 0 => t | S j => var (S j) end.
Definition compose_open_terms F G := sub (head_update G) F.

Lemma compose_open_terms_instance F G t :
  (compose_open_terms F G)[! [t]] = F[! [G[! [t]]]].
Proof.
  unfold compose_open_terms. apply sub_tm_comp. intros [|i]; reflexivity.
Qed.

Lemma head_update_keeps_weakening r t :
  sub (head_update r) (wk 1 t) = wk 1 t.
Proof.
  rewrite wk_as_sub.
  apply sub_tm_comp. intro i. reflexivity.
Qed.

Lemma compose_open_terms_substitution rho F G :
  sub (up_sub 1 rho) (compose_open_terms F G) =
  compose_open_terms (sub (up_sub 1 rho) F) (sub (up_sub 1 rho) G).
Proof.
  unfold compose_open_terms.
  transitivity (sub (fun i => sub (up_sub 1 rho) (head_update G i)) F).
  - apply sub_tm_comp. reflexivity.
  - symmetry. apply sub_tm_comp. intros [|i]; [reflexivity|].
    change (sub (head_update (sub (up_sub 1 rho) G)) (up_sub 1 rho (1+i)) = up_sub 1 rho (1+i)).
    rewrite up_sub_shift. apply head_update_keeps_weakening.
Qed.

Lemma constant_body_weaken_under_input Sigma Gamma E A B body :
  definitions_ok Sigma ->
  derivable Sigma (j_ctx (E ++ Gamma)) ->
  derivable Sigma (j_tm (A :: Gamma) body (wk_ty 1 B)) ->
  derivable Sigma (j_tm (wk_ty (length E) A :: E ++ Gamma)
    (sub (up_sub 1 (fun i => var (length E + i))) body)
    (wk_ty 1 (wk_ty (length E) B))).
Proof.
  intros checked frame body_type.
  set (d := length E).
  assert (rho : forall i, var (up_ren 1 (Nat.add d) i) = up_sub 1 (fun j => var (d+j)) i).
  { intros [|i]; [reflexivity|].
    rewrite up_sub_shift. unfold up_ren.
    change (var (1 + (d + (S i - 1))) = wk 1 (var (d + i))).
    replace (S i - 1) with i by lia. reflexivity. }
  assert (prefix : ren_prefix (Nat.add d) [A] = [wk_ty d A]).
  { change ([sub_ty (up_sub 0 (fun i => var (d+i))) A] = [wk_ty d A]).
    f_equal. unfold wk_ty. rewrite ren_ty_as_sub. apply sub_ty_ext, SignatureContextSubstitution.up_sub_zero. }
  pose proof (derivable_renaming_aligned Sigma checked _ body_type Gamma (E ++ Gamma) [A] (Nat.add d) eq_refl
    (typed_renaming_weaken Sigma Gamma E frame)) as typed.
  rewrite prefix in typed.
  change (derivable Sigma (j_tm (wk_ty d A :: E ++ Gamma) (ren (up_ren 1 (Nat.add d)) body)
    (ren_ty (up_ren 1 (Nat.add d)) (wk_ty 1 B)))) in typed.
  rewrite ren_tm_as_sub, ren_ty_as_sub, (SourceSubstitution.sub_agree _ _ _ rho), (sub_ty_ext _ _ _ rho),
    subst_wk_ty in typed.
  unfold wk_ty in typed |- *. rewrite !ren_ty_as_sub in typed |- *. now rewrite (ren_ty_as_sub (Nat.add d) B).
Qed.

Lemma compose_open_terms_typed Sigma Gamma A B C F G :
  definitions_ok Sigma ->
  derivable Sigma (j_tm (B :: Gamma) F (wk_ty 1 C)) ->
  derivable Sigma (j_tm (A :: Gamma) G (wk_ty 1 B)) ->
  derivable Sigma (j_tm (A :: Gamma) (compose_open_terms F G) (wk_ty 1 C)).
Proof.
  intros checked F_type G_type.
  pose proof (term_context Sigma _ _ _ G_type) as frame.
  pose proof (constant_body_weaken_under_input Sigma Gamma [A] B C F checked frame F_type) as lifted.
  assert (arguments : derivable Sigma (j_args (A :: Gamma) [G] [wk_ty 1 B])).
  { apply arguments_ext_iff. split.
    - apply arguments_empty_iff. exact frame.
    - now rewrite EqualityCongruenceTyping.substitute_empty_type. }
  pose proof (EqualityCongruenceTyping.relative_term_substitution Sigma (A :: Gamma) [wk_ty 1 B] [G]
    (sub (up_sub 1 (fun i => var (1+i))) F) (wk_ty 1 (wk_ty 1 C)) checked arguments lifted) as result.
  rewrite EqualityPointElimination.substitute_at_one_weakening in result.
  assert (compose : (sub (up_sub 1 (fun i => var (1+i))) F)[! [G]] = compose_open_terms F G).
  { unfold compose_open_terms. apply sub_tm_comp. intros [|i]; [reflexivity|].
    rewrite up_sub_shift. exact (SourceSubstitution.subst_args_cancel_wk [G] (var (1+i))). }
  now rewrite compose in result.
Qed.

Lemma constant_body_instance Sigma Gamma A B F x :
  definitions_ok Sigma ->
  derivable Sigma (j_tm (A :: Gamma) F (wk_ty 1 B)) ->
  derivable Sigma (j_tm Gamma x A) ->
  derivable Sigma (j_tm Gamma (F[! [x]]) B).
Proof.
  intros checked F_type x_type.
  assert (args : derivable Sigma (j_args Gamma [x] [A])).
  { apply arguments_ext_iff. split.
    - apply arguments_empty_iff. exact (term_context Sigma Gamma x A x_type).
    - now rewrite EqualityCongruenceTyping.substitute_empty_type. }
  pose proof (EqualityCongruenceTyping.relative_term_substitution Sigma Gamma [A] [x] F _
    checked args F_type) as applied.
  now rewrite EqualityPointElimination.substitute_at_one_weakening in applied.
Qed.

Lemma head_update_keeps_type_weakening r T :
  sub_ty (head_update r) (wk_ty 1 T) = wk_ty 1 T.
Proof.
  unfold wk_ty. rewrite ren_ty_as_sub.
  apply sub_ty_comp. intro i. reflexivity.
Qed.
