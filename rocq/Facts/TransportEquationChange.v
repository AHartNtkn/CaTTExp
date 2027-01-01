(* Changing the endpoint path in the transported relative equation (Def 19, §8). *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ContractionReflexivity ContractionReflexivityTyping Def19FamilyBoundaryActions
  EndpointPathNormalForms EqualityTelescopeFormation PullbackPairProjection
  RenamingSound ResultTypeFormation SourceSubstitution SquareResultCongruence
  TermFormation TransportFamilyValueTyping TypedRenaming.
Import ListNotations.

Theorem transport_endpoint_change_typed Σ Γ W X a b c d l l' m n path :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ a (mapT W X)) -> derivable Σ (j_tm Γ b (mapT W X)) ->
  derivable Σ (j_tm Γ c (mapT W X)) -> derivable Σ (j_tm Γ d (mapT W X)) ->
  derivable Σ (j_tm Γ l (eqm W X b a)) -> derivable Σ (j_tm Γ l' (eqm W X b a)) ->
  derivable Σ (j_tm Γ m (eqm W X c b)) -> derivable Σ (j_tm Γ n (eqm W X d c)) ->
  derivable Σ (j_tm Γ path (eqq W X b a l l')) ->
  let H := eqm W X b a in let T := eqm W X d a in
  let body := three_endpoint_paths (wk 1 W) (wk 1 X) (wk 1 a) (wk 1 b) (wk 1 c) (wk 1 d)
    (var 0) (wk 1 m) (wk 1 n) in
  derivable Σ (j_tm Γ (projected_congruence H T l body l' path)
    (eqq W X d a (three_endpoint_paths W X a b c d l m n) (three_endpoint_paths W X a b c d l' m n))).
Proof.
  intros checked W_type X_type a_type b_type c_type d_type l_type l'_type m_type n_type path_type H T body.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked l_type)) as H_type.
  pose proof (three_endpoint_paths_typed _ _ _ _ _ _ _ _ _ _ _ W_type X_type a_type b_type c_type d_type
    l_type m_type n_type) as initial.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked initial)) as T_type.
  assert (ctx : derivable Σ (j_ctx (H :: Γ))) by (eapply derive; [apply r_ext|now constructor]).
  assert (body_type : derivable Σ (j_tm (H :: Γ) body (wk_ty 1 T))).
  { pose proof (fun t A typed => weaken_typed_term_aligned Σ Γ [H] t A checked ctx typed) as shift.
    exact (three_endpoint_paths_typed Σ (H :: Γ) _ _ _ _ _ _ _ _ _ (shift _ _ W_type) (shift _ _ X_type)
      (shift _ _ a_type) (shift _ _ b_type) (shift _ _ c_type) (shift _ _ d_type)
      (variable_derivable Σ _ 0 H ctx eq_refl) (shift _ _ m_type) (shift _ _ n_type)). }
  assert (gap : derivable Σ (j_side (s_gap Eq 1 H)))
    by (eapply derive; [apply r_side; cbn; auto|constructor]).
  assert (reflexive : forall t, derivable Σ (j_tm Γ t T) -> derivable Σ (j_tm Γ (reflT T t) (eqT T t t))).
  { intros t t_type. apply (refl_at_typed Σ Γ 1 T t t).
    change (derivable Σ (j_ty Γ (eqT T t t))).
    apply equality_type_formation_at_last_gap; assumption. }
  pose proof (constant_result_congruence_typed Σ Γ 1 H T body l l' path checked H_type T_type
    gap reflexive body_type l_type l'_type path_type) as change_.
  unfold body in change_.
  rewrite !Def19FamilyBoundaryActions.filler_three_paths_substitution in change_.
  pose proof (SourceSubstitution.subst_args_cancel_wk [l]) as at_l.
  pose proof (SourceSubstitution.subst_args_cancel_wk [l']) as at_l'.
  cbn [length] in at_l, at_l'. rewrite !at_l, !at_l' in change_.
  exact change_.
Qed.
