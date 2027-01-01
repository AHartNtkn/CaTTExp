(* The action of source restriction on the first component of a family map (Def 19, §8). *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ContractionReflexivity ContractionReflexivityTyping Def19FamilyBoundaryActions
 DependentPairPathTyping EqualityActionComputation EqualityTelescopeFormation FullStarSourceChangeTyping
 PasteSubstitution InverseResidualSubstitution Presupposition ProductProjectionTyping PullbackFormation PullbackPairProjection
 RenamingSound ResultTypeFormation SourceSubstitution SquareResultCongruence TransportFamilyRestriction
 TransportSourcePullback TypedRenaming.
Import ListNotations.

Definition restricted_family_map_body W H E X p a b h c :=
  let F := Fam Cart Before (repeat top 6 ++ [p;E]) in
  fst_ (restricted_family_map (wk_fam 1 F) (wk 1 W) (wk 1 H) (wk 1 X) (wk 1 h) (wk 1 a) (wk 1 b)
    (Pair star star (var 0) (wk 1 c))).

Lemma restricted_family_map_body_shape W H E X p a b h c :
  restricted_family_map_body W H E X p a b h c =
  thenm
    (gen (pull_sg (wk 1 E) (wk 1 W) (wk 1 X) (wk 1 p) (thenm (wk 1 W) (wk 1 H) (wk 1 X) (wk 1 h) (wk 1 b))) 0)
    (gen (pull_sg (wk 1 E) (wk 1 H) (wk 1 X) (wk 1 p) (wk 1 b)) 0)
    (wk 1 E) (pullback_source_map (wk 1 E) (wk 1 H) (wk 1 X) (wk 1 p) (wk 1 b) (wk 1 W) (wk 1 h))
    (var 0).
Proof. reflexivity. Qed.

Local Lemma restricted_family_map_body_instance W H E X p a b h c f :
  let P := gen (pull_sg E H X p b) in let M := P 0 in
  let N := gen (pull_sg E W X p (thenm W H X h b)) 0 in
  (restricted_family_map_body W H E X p a b h c)[! [f]] =
  thenm N M E (pullback_source_map E H X p b W h) f.
Proof.
  intros P M N.
  change ((thenm
    (gen (pull_sg (wk 1 E) (wk 1 W) (wk 1 X) (wk 1 p) (thenm (wk 1 W) (wk 1 H) (wk 1 X) (wk 1 h) (wk 1 b))) 0)
    (gen (pull_sg (wk 1 E) (wk 1 H) (wk 1 X) (wk 1 p) (wk 1 b)) 0)
    (wk 1 E) (pullback_source_map (wk 1 E) (wk 1 H) (wk 1 X) (wk 1 p) (wk 1 b) (wk 1 W) (wk 1 h))
    (var 0))[! [f]] = thenm N M E (pullback_source_map E H X p b W h) f).
  rewrite !subst_thenm, filler_source_map_substitution, !subst_pull_part, !subst_thenm.
  now rewrite !SourceSubstitution.subst_args_cancel_wk.
Qed.

Theorem restricted_family_map_path_typed Σ Γ W H E X p a b h c f g ζ :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ E star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ H star) -> derivable Σ (j_tm Γ W star) ->
  derivable Σ (j_tm Γ p (mapT E X)) -> derivable Σ (j_tm Γ h (mapT W H)) ->
  derivable Σ (j_tm Γ b (mapT H X)) ->
  let M := gen (pull_sg E H X p b) 0 in
  let N := gen (pull_sg E W X p (thenm W H X h b)) 0 in
  let A := mapT M E in let B := mapT N E in
  derivable Σ (j_tm Γ f A) -> derivable Σ (j_tm Γ g A) -> derivable Σ (j_tm Γ ζ (eqm M E f g)) ->
  let body := restricted_family_map_body W H E X p a b h c in
  let restrict := fun u => thenm N M E (pullback_source_map E H X p b W h) u in
  derivable Σ (j_tm Γ (projected_congruence A B f body g ζ) (eqm N E (restrict f) (restrict g))) /\
  derivable Σ (j_tm Γ (constant_result_congruence_beta 1 A B body f)
    (eqq N E (restrict f) (restrict f) (projected_congruence A B f body f (reflT A f)) (reflT B (restrict f)))).
Proof.
  intros checked E_type X_type H_type W_type p_type h_type b_type M N A B f_type g_type ζ_type body restrict.
  pose proof (pull_typed _ _ _ _ _ _ _ checked E_type H_type X_type p_type b_type) as M_type.
  pose proof (thenm_typed _ _ _ _ _ _ _ W_type H_type X_type h_type b_type) as bh_type.
  pose proof (pull_typed _ _ _ _ _ _ _ checked E_type W_type X_type p_type bh_type) as N_type.
  pose proof (Forall_inv (full_star_source_change_typed Σ Γ E H X p b W h checked E_type H_type X_type W_type
    p_type b_type h_type)) as map_type.
  pose proof (thenm_typed _ _ _ _ _ _ _ N_type M_type E_type map_type f_type) as projected.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked f_type)) as A_type.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked projected)) as B_type.
  pose proof (reflexivity_context_extend Σ Γ A A_type) as frame.
  assert (body_type : derivable Σ (j_tm (A :: Γ) body (wk_ty 1 B))).
  { pose proof (fun t T typed => weaken_typed_term_aligned Σ Γ [A] t T checked frame typed) as shift.
    pose proof (thenm_typed Σ (A :: Γ) (wk 1 N) (wk 1 M) (wk 1 E)
      (wk 1 (pullback_source_map E H X p b W h)) (var 0) (shift _ _ N_type) (shift _ _ M_type)
      (shift _ _ E_type) (shift _ _ map_type) (variable_derivable Σ _ 0 A frame eq_refl)) as typed.
    unfold N, M in typed.
    rewrite !wk_as_sub, filler_source_map_substitution, !subst_pull_part, subst_thenm, <- !wk_as_sub in typed.
    unfold B, N, wk_ty, mapT. rewrite ren_ty_as_sub, InverseResidualSubstitution.subst_maps. cbn [sub_args map].
    rewrite subst_pull_part, subst_thenm, <- !wk_as_sub.
    exact typed. }
  assert (reflexive : forall t, derivable Σ (j_tm Γ t B) -> derivable Σ (j_tm Γ (reflT B t) (eqT B t t))).
  { intros t t_type. apply (refl_at_typed Σ Γ 1 B t t).
    change (derivable Σ (j_ty Γ (eqT B t t))). now apply equality_type_formation_at_last_gap. }
  pose proof (constant_result_congruence_typed Σ Γ 1 A B body f g ζ checked A_type B_type
    (DependentPairPathTyping.unary_equality_gap Σ M E) reflexive body_type f_type g_type ζ_type) as action.
  pose proof (constant_result_congruence_beta_from_typed _ _ _ _ _ _ _ _ _ _ action) as beta.
  unfold body in action, beta.
  rewrite !restricted_family_map_body_instance in action.
  rewrite !restricted_family_map_body_instance in beta.
  split; [exact action|exact beta].
Qed.
