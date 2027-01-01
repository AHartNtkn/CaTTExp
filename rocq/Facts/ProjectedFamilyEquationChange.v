(* Action of projecting a pullback on its relative equation (Def 19, §8). *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import DependentPairPathTyping FamilyPairMovementCongruence
 PasteSubstitution ProjectedFamilyMapTyping PullbackPairProjection PullbackFormation ProductProjectionTyping
 RenamingSound ResultTypeFormation SourceSubstitution TermFormation TypedRenaming.
Import ListNotations.

Theorem projected_family_equation_change_typed Σ Γ E S_ X p a W z m c d q :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ E star) -> derivable Σ (j_tm Γ S_ star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ p (mapT E X)) ->
  derivable Σ (j_tm Γ a (mapT S_ X)) -> derivable Σ (j_tm Γ z (mapT W S_)) ->
  let P := gen (pull_sg E S_ X p a) in let U := P 0 in
  derivable Σ (j_tm Γ m (mapT W U)) ->
  let l := thenm W U S_ m (P 2) in let T := eqm W S_ l z in
  derivable Σ (j_tm Γ c T) -> derivable Σ (j_tm Γ d T) -> derivable Σ (j_tm Γ q (eqT T c d)) ->
  let g := thenm W S_ X z a in
  let f := thenm W U E m (P 1) in
  let B := PullbackPairProjection.family_condition W E X g p in let C := B[^ [f]] in
  let body := snd (projected_family_map (wk 1 E) (wk 1 S_) (wk 1 X) (wk 1 p) (wk 1 a)
    (wk 1 W) (wk 1 z) (wk 1 m) (var 0)) in
  derivable Σ (j_tm Γ (projected_congruence T C c body d q)
    (eqT C (snd (projected_family_map E S_ X p a W z m c)) (snd (projected_family_map E S_ X p a W z m d)))).
Proof.
  intros checked E_type S_type X_type W_type p_type a_type z_type P U m_type l T c_type d_type q_type g f B C body.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked c_type)) as T_type.
  assert (ctx : derivable Σ (j_ctx (T :: Γ))) by (eapply derive; [apply r_ext|now constructor]).
  destruct (projected_family_map_typed Σ Γ E S_ X p a W z m c checked E_type S_type X_type W_type
    p_type a_type z_type m_type c_type) as [_ projection].
  assert (C_type : derivable Σ (j_ty Γ C)).
  { unfold C, B. rewrite family_condition_instance.
    exact (Logic.proj2 (term_presupposition _ _ _ _ checked projection)). }
  assert (body_type : derivable Σ (j_tm (T :: Γ) body (wk_ty 1 C))).
  { pose proof (fun t A typed => weaken_typed_term_aligned Σ Γ [T] t A checked ctx typed) as shift.
    pose proof (shift _ _ m_type) as shifted_map.
    pose proof (variable_derivable Σ _ 0 T ctx eq_refl) as seed.
    unfold T, l, U, P in seed.
    change (derivable Σ (j_tm (T :: Γ) (var 0) (wk_ty 1 (eqm W S_
      (thenm W (gen (pull_sg E S_ X p a) 0) S_ m (gen (pull_sg E S_ X p a) 2)) z)))) in seed.
    unfold wk_ty in seed. rewrite !ren_ty_as_sub, subst_eqm, subst_thenm, !subst_pull_part,
      <- !wk_as_sub in seed.
    assert (shiftU : wk 1 U = gen (pull_sg (wk 1 E) (wk 1 S_) (wk 1 X) (wk 1 p) (wk 1 a)) 0).
    { unfold U, P. rewrite wk_as_sub, subst_pull_part, <- !wk_as_sub. reflexivity. }
    change (derivable Σ (j_tm (T :: Γ) (wk 1 m) (mapT (wk 1 W) (wk 1 U)))) in shifted_map.
    rewrite shiftU in shifted_map.
    destruct (projected_family_map_typed Σ (T :: Γ) (wk 1 E) (wk 1 S_) (wk 1 X) (wk 1 p) (wk 1 a)
      (wk 1 W) (wk 1 z) (wk 1 m) (var 0) checked (shift _ _ E_type) (shift _ _ S_type)
      (shift _ _ X_type) (shift _ _ W_type) (shift _ _ p_type) (shift _ _ a_type) (shift _ _ z_type)
      shifted_map seed) as [_ result].
    unfold C, B. rewrite family_condition_instance.
    unfold f, g, U, P, wk_ty. rewrite ren_ty_as_sub, subst_eqm, !subst_thenm, !subst_pull_part, <- !wk_as_sub.
    exact result. }
  refine (FamilyPairMovementCongruence.relative_map_equation_congruence_typed Σ Γ W E X W S_ p g f l z c d body _ _ q
    checked C_type body_type c_type d_type q_type _ _).
  all: unfold body; lazymatch goal with |- _[! [?u]] = _ =>
    pose proof (f_equal snd (projected_family_map_substitution (at_ [u]) (wk 1 E) (wk 1 S_) (wk 1 X) (wk 1 p) (wk 1 a) (wk 1 W) (wk 1 z) (wk 1 m) (var 0))) as instance;
    cbn [fst snd] in instance; rewrite instance end;
    rewrite !SourceSubstitution.subst_args_cancel_wk; reflexivity.
Qed.
