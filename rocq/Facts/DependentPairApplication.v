(* Instantiate a map defined on two dependent cell fields and apply it
   to a comparison in its last field. *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CompleteSubstitution SubstitutionInduction EqualityTelescopeFormation ConeSubstitution ContractionReflexivityTyping EqualityCongruenceTyping
  EqualityPathTransport EqualityPointElimination Presupposition RenamingInduction RenamingSound RenamingSyntax
  ResultTypeFormation DependentEqualityFields SubstitutionJudgment SignatureContextSubstitution SourceSubstitution SquareResultCongruence TypedRenaming.
Import ListNotations.

Section Application.
Context (C R : ty) (F : tm).

Theorem dependent_pair_apply_typed Sigma Gamma K e r :
  definitions_ok Sigma ->
  derivable Sigma (j_tm (R :: C :: Gamma) F (wk_ty 2 K)) ->
  derivable Sigma (j_tm Gamma e C) ->
  derivable Sigma (j_tm Gamma r (R[^ [e]])) ->
  derivable Sigma (j_tm Gamma (F[! [r;e]]) K).
Proof.
  intros checked Ft et rt.
  assert (actual : derivable Sigma (j_args Gamma [r;e] [R;C])).
  { apply arguments_ext_iff. split; [|exact rt].
    apply arguments_ext_iff. split.
    - apply arguments_empty_iff. exact (term_context _ _ _ _ et).
    - now rewrite EqualityCongruenceTyping.substitute_empty_type. }
  pose proof (EqualityCongruenceTyping.relative_term_substitution Sigma Gamma [R;C]
    [r;e] F (wk_ty 2 K) checked actual Ft) as value.
  pose proof (EqualityCongruenceTyping.cancel_type_weakening K [r;e]) as drop.
  cbn [length] in drop. rewrite drop in value. exact value.
Qed.

Local Definition shift n i := var (n+i).
Theorem dependent_pair_map_weaken Sigma Gamma E K :
  definitions_ok Sigma ->
  derivable Sigma (j_ctx (E ++ Gamma)) ->
  derivable Sigma (j_tm (R :: C :: Gamma) F (wk_ty 2 K)) ->
  let rho := shift (length E) in
  derivable Sigma (j_tm (sub_ty (up_sub 1 rho) R :: sub_ty rho C :: E ++ Gamma)
    (sub (up_sub 2 rho) F) (wk_ty 2 (wk_ty (length E) K))).
Proof.
  intros checked frame Ft rho.
  pose proof (derivable_renaming_aligned Sigma checked _ Ft Gamma (E ++ Gamma) [R;C] (Nat.add (length E))
    eq_refl (typed_renaming_weaken Sigma Gamma E frame)) as shifted.
  change (derivable Sigma (j_tm (sub_ty (up_sub 1 rho) R :: sub_ty (up_sub 0 rho) C :: E ++ Gamma)
    (ren (up_ren 2 (Nat.add (length E))) F) (ren_ty (up_ren 2 (Nat.add (length E))) (wk_ty 2 K)))) in shifted.
  rewrite (sub_ty_ext _ _ _ (SignatureContextSubstitution.up_sub_zero _)) in shifted.
  rewrite ren_tm_as_sub, ren_ty_as_sub,
    <- (SourceSubstitution.sub_agree _ _ _ (up_sub_ren_as_sub 2 (Nat.add (length E)))),
    <- (sub_ty_ext _ _ _ (up_sub_ren_as_sub 2 (Nat.add (length E)))), subst_wk_ty in shifted.
  unfold rho, shift in shifted. unfold wk_ty. rewrite (ren_ty_as_sub (Nat.add (length E))).
  exact shifted.
Qed.
End Application.

Section Last.
Context (g : nat) (C R K : ty) (F e : tm).
Local Definition X := R[^ [e]].
Local Definition rho i := var (1+i).
Local Definition lift := sub (up_sub 2 rho) F.
Local Definition slice := lift[! [var 0;wk 1 e]].

Lemma dependent_pair_last_at t : slice[! [t]] = F[! [t;e]].
Proof.
  unfold slice, lift, rho. rewrite subst_instantiated_source.
  cbn [sub_args map length].
  assert (drop : sub (up_sub 2 (at_ [t])) (sub (up_sub 2 (fun i => var (1+i))) F) = F).
  { transitivity (sub (up_sub 2 var) F).
    - apply sub_tm_comp, up_sub_comp. intro i. exact (SourceSubstitution.subst_args_cancel_wk [t] (var i)).
    - apply sub_tm_identity, up_sub_identity. intros i; reflexivity. }
  rewrite drop. now rewrite (SourceSubstitution.subst_args_cancel_wk [t]).
Qed.

Theorem dependent_pair_last_slice_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm (R :: C :: Gamma) F (wk_ty 2 K)) ->
  derivable Sigma (j_tm Gamma e C) ->
  derivable Sigma (j_ty Gamma X) ->
  derivable Sigma (j_tm (X :: Gamma) slice (wk_ty 1 K)).
Proof.
  intros checked Ft et Xt.
  pose proof (reflexivity_context_extend _ _ _ Xt) as frame.
  pose proof (dependent_pair_map_weaken C R F Sigma Gamma [X] K checked frame Ft) as weakened.
  cbn [length shift] in weakened. fold rho lift in weakened.
  pose proof (weaken_typed_term_aligned _ _ [X] _ _ checked frame et) as e'.
  pose proof (variable_derivable Sigma (X :: Gamma) 0 X frame eq_refl) as variable.
  assert (var_type : (sub_ty (up_sub 1 rho) R)[^ [wk 1 e]] = wk_ty 1 X).
  { unfold X,wk_ty. rewrite ren_ty_as_sub, DependentEqualityFields.instantiate_type_action.
    unfold rho. cbn [sub_args map length]. now rewrite <- (wk_as_sub 1 e). }
  rewrite <- var_type in variable.
  unfold wk_ty in e'. rewrite ren_ty_as_sub in e'. fold rho in e'.
  exact (dependent_pair_apply_typed (sub_ty rho C) (sub_ty (up_sub 1 rho) R) lift Sigma
    (X :: Gamma) (wk_ty 1 K) (wk 1 e) (var 0) checked weakened e' variable).
Qed.

Definition dependent_pair_last_congruence r s c :=
  square_result_congruence g X K slice r s c.

Theorem dependent_pair_last_congruence_typed Sigma Gamma r s c :
  definitions_ok Sigma ->
  derivable Sigma (j_ty Gamma K) ->
  derivable Sigma (j_tm (R :: C :: Gamma) F (wk_ty 2 K)) ->
  derivable Sigma (j_tm Gamma e C) ->
  derivable Sigma (j_tm Gamma r X) ->
  derivable Sigma (j_tm Gamma s X) ->
  derivable Sigma (j_tm Gamma c (cell Eq g X r s)) ->
  derivable Sigma (j_side (s_gap Eq g X)) ->
  (forall t, derivable Sigma (j_tm Gamma t K) -> derivable Sigma (j_tm Gamma (reflT K t) (eqT K t t))) ->
  derivable Sigma (j_tm Gamma (dependent_pair_last_congruence r s c)
    (eqT K (F[! [r;e]]) (F[! [s;e]]))).
Proof.
  intros checked Kt Ft et rt st ct gap refl.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked rt)) as Xt.
  pose proof (dependent_pair_last_slice_typed Sigma Gamma checked Ft et Xt) as slice_t.
  pose proof (constant_result_congruence_typed Sigma Gamma g X K slice r s c
    checked Xt Kt gap refl slice_t rt st ct) as result.
  rewrite (dependent_pair_last_at r), (dependent_pair_last_at s) in result. exact result.
Qed.
End Last.

Local Lemma typed_substitution_at_point Sigma Gamma A t :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma t A) ->
  typed_substitution_action Sigma (A :: Gamma) Gamma (at_ [t]).
Proof.
  intros checked tt. split.
  - apply reflexivity_context_extend. exact (Logic.proj2 (term_presupposition _ _ _ _ checked tt)).
  - split; [exact (term_context _ _ _ _ tt)|].
    intros [|i] U found.
    + cbn in found. injection found as <-.
      change (derivable Sigma (j_tm Gamma t ((wk_ty 1 A)[^ [t]]))).
      now rewrite EqualityPointElimination.substitute_at_one_weakening.
    + cbn in found.
      change (derivable Sigma (j_tm Gamma (at_ [t] (S i)) ((wk_ty (1 + S i) U)[^ [t]]))).
      rewrite <- wk_ty_plus, EqualityPointElimination.substitute_at_one_weakening,
        EqualityTelescopeFormation.point_lookup.
      exact (variable_derivable Sigma Gamma i U (term_context _ _ _ _ tt) found).
Qed.

Theorem dependent_pair_over_at_point_formed Sigma Gamma A C R t :
  definitions_ok Sigma ->
  derivable Sigma (j_ty (C :: A :: Gamma) R) ->
  derivable Sigma (j_tm Gamma t A) ->
  derivable Sigma (j_ty (C[^ [t]] :: Gamma) (sub_ty (up_sub 1 (at_ [t])) R)).
Proof.
  intros checked Rt tt.
  pose proof (derivable_substitution_aligned Sigma checked _ Rt (A :: Gamma) Gamma [C] (at_ [t])
    eq_refl (typed_substitution_at_point Sigma Gamma A t checked tt)) as moved.
  change (derivable Sigma (j_ty (sub_ty (up_sub 0 (at_ [t])) C :: Gamma) (sub_ty (up_sub 1 (at_ [t])) R))) in moved.
  now rewrite (sub_ty_ext _ _ _ (SignatureContextSubstitution.up_sub_zero _)) in moved.
Qed.

Theorem dependent_pair_map_at_point Sigma Gamma A C R K F t :
  definitions_ok Sigma ->
  derivable Sigma (j_tm (R :: C :: A :: Gamma) F K) ->
  derivable Sigma (j_tm Gamma t A) ->
  let rho := at_ [t] in
  derivable Sigma (j_tm (sub_ty (up_sub 1 rho) R :: C[^ [t]] :: Gamma)
    (sub (up_sub 2 rho) F) (sub_ty (up_sub 2 rho) K)).
Proof.
  intros checked Ft tt rho.
  pose proof (typed_substitution_at_point Sigma Gamma A t checked tt) as action.
  pose proof (derivable_substitution_aligned Sigma checked _ Ft (A :: Gamma) Gamma [R;C] rho eq_refl action) as image.
  change (derivable Sigma (j_tm (sub_ty (up_sub 1 rho) R :: sub_ty (up_sub 0 rho) C :: Gamma)
    (sub (up_sub 2 rho) F) (sub_ty (up_sub 2 rho) K))) in image.
  now rewrite (sub_ty_ext _ _ _ (SignatureContextSubstitution.up_sub_zero _)) in image.
Qed.
