(* Form a displayed comparison of two family maps (Def 19, §8). *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import DependentCellPairContext DependentPairPathTyping MorphismTelescopeFormation
  PasteSubstitution PullbackPairProjection RenamingSyntax ResultTypeFormation SourceSubstitution Substitution.
Import ListNotations.

Lemma family_condition_substitution f W E X p z :
  sub_ty (up_sub 1 f) (PullbackPairProjection.family_condition W E X z p) =
  PullbackPairProjection.family_condition (sub f W) (sub f E) (sub f X) (sub f z) (sub f p).
Proof.
  unfold PullbackPairProjection.family_condition.
  change (sub_ty (up_sub 1 f)
    (eqm (wk 1 W) (wk 1 X) (thenm (wk 1 W) (wk 1 E) (wk 1 X) (var 0) (wk 1 p)) (wk 1 z)) =
    eqm (wk 1 (sub f W)) (wk 1 (sub f X))
      (thenm (wk 1 (sub f W)) (wk 1 (sub f E)) (wk 1 (sub f X)) (var 0) (wk 1 (sub f p)))
      (wk 1 (sub f z))).
  rewrite subst_eqm, subst_thenm, !sub_wk_ambient. reflexivity.
Qed.

Lemma family_condition_weaken n W E X p z :
  ren_ty (wk_in 1 n) (PullbackPairProjection.family_condition W E X z p) =
  PullbackPairProjection.family_condition (wk n W) (wk n E) (wk n X) (wk n z) (wk n p).
Proof.
  unfold wk_in. rewrite ren_ty_as_sub.
  set (f := shift_variables n).
  assert (under : forall i, var (up_ren 1 (Nat.add n) i) = up_sub 1 f i).
  { intro i. symmetry. apply up_sub_ren_as_sub. }
  rewrite (sub_ty_ext _ _ _ under), family_condition_substitution.
  unfold f, shift_variables. now rewrite <- !wk_as_sub.
Qed.

Theorem family_map_comparison_context_formed Σ Γ W E X p z f g c d :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ E star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ p (mapT E X)) -> derivable Σ (j_tm Γ z (mapT W X)) ->
  derivable Σ (j_tm Γ f (mapT W E)) -> derivable Σ (j_tm Γ g (mapT W E)) ->
  derivable Σ (j_tm Γ c (eqm W X (thenm W E X f p) z)) ->
  derivable Σ (j_tm Γ d (eqm W X (thenm W E X g p) z)) ->
  let A := mapT W E in let B := PullbackPairProjection.family_condition W E X z p in
  let a := Pair A B f c in let b := Pair A B g d in
  derivable Σ (j_ctx (eq_snd_over a b :: eq_fst a b :: Γ)).
Proof.
  intros checked W_type E_type X_type p_type z_type f_type g_type c_type d_type A B a b.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked f_type)) as A_type.
  pose proof (family_condition_formed Σ Γ W E X p z checked W_type E_type X_type p_type z_type) as B_type.
  assert (cells : B <> star) by discriminate.
  assert (c_at : derivable Σ (j_tm Γ c (ty_at B f))).
  { unfold ty_at, B. now rewrite family_condition_instance. }
  assert (d_at : derivable Σ (j_tm Γ d (ty_at B g))).
  { unfold ty_at, B. now rewrite family_condition_instance. }
  exact (dependent_pair_comparison_context_formed Σ Γ A B f g c d
    checked A_type B_type cells f_type g_type c_at d_at).
Qed.
