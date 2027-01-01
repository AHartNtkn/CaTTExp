(* Changing the relative equation in a source restriction (Def 19, §8). *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ConeSubstitution Substitution Def19FamilyBoundaryActions DependentPairPathTyping FamilyPairMovementCongruence
 PasteSubstitution PullbackFormation PullbackPairProjection ProductProjectionTyping RenamingSound
 ResultTypeFormation SourceSubstitution StructurePairSubstitution TransportFamilyRestriction TransportFamilyValueTyping TypedRenaming.
Import ListNotations.

Theorem restricted_family_equation_change_typed Σ Γ W H E X p a b h f c d τ :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ E star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ H star) -> derivable Σ (j_tm Γ W star) ->
  derivable Σ (j_tm Γ p (mapT E X)) -> derivable Σ (j_tm Γ h (mapT W H)) ->
  derivable Σ (j_tm Γ a (mapT H X)) -> derivable Σ (j_tm Γ b (mapT H X)) ->
  let P := gen (pull_sg E H X p b) in let M := P 0 in
  derivable Σ (j_tm Γ f (mapT M E)) ->
  let o := thenm M H X (P 2) a in let T := eqm M X (thenm M E X f p) o in
  derivable Σ (j_tm Γ c T) -> derivable Σ (j_tm Γ d T) -> derivable Σ (j_tm Γ τ (eqT T c d)) ->
  let Q := gen (pull_sg E W X p (thenm W H X h b)) in let N := Q 0 in
  let g := thenm N W X (Q 2) (thenm W H X h a) in
  let F := Fam Cart Before (repeat top 6 ++ [p; E]) in
  let restricted := fun c => restricted_family_map F W H X h a b (Pair star star f c) in
  let B := PullbackPairProjection.family_condition N E X g p in
  let C := B[^ [fst_ (restricted c)]] in
  let body := snd_ (restricted_family_map (wk_fam 1 F) (wk 1 W) (wk 1 H) (wk 1 X)
    (wk 1 h) (wk 1 a) (wk 1 b) (Pair star star (wk 1 f) (var 0))) in
  derivable Σ (j_tm Γ (projected_congruence T C c body d τ)
    (eqT C (snd_ (restricted c)) (snd_ (restricted d)))).
Proof.
  intros checked E_type X_type H_type W_type p_type h_type a_type b_type P M f_type
    o T c_type d_type τ_type Q N g F restricted B C body.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked c_type)) as T_type.
  assert (ctx : derivable Σ (j_ctx (T :: Γ))) by (eapply derive; [apply r_ext|now constructor]).
  destruct (restricted_family_map_typed Σ Γ F W H X h a b (Pair star star f c) checked E_type X_type H_type W_type
    p_type h_type a_type b_type f_type c_type) as [_ projection].
  assert (C_type : derivable Σ (j_ty Γ C)).
  { unfold C, B. rewrite family_condition_instance.
    exact (Logic.proj2 (term_presupposition _ _ _ _ checked projection)). }
  assert (body_type : derivable Σ (j_tm (T :: Γ) body (wk_ty 1 C))).
  { pose proof (fun t A typed => weaken_typed_term_aligned Σ Γ [T] t A checked ctx typed) as shift.
    pose proof (shift _ _ f_type) as f'.
    pose proof (variable_derivable Σ _ 0 T ctx eq_refl) as seed.
    unfold T, o, M, P in seed.
    unfold wk_ty in seed. rewrite ren_ty_as_sub, subst_eqm, !subst_thenm, !subst_pull_part, <- !wk_as_sub in seed.
    change (derivable Σ (j_tm (T :: Γ) (wk 1 f) (mapT (wk 1 M) (wk 1 E)))) in f'.
    unfold M, P in f'. rewrite (wk_as_sub 1 (gen (pull_sg E H X p b) 0)), subst_pull_part, <- !wk_as_sub in f'.
    destruct (restricted_family_map_typed Σ (T :: Γ) (wk_fam 1 F) (wk 1 W) (wk 1 H) (wk 1 X)
      (wk 1 h) (wk 1 a) (wk 1 b) (Pair star star (wk 1 f) (var 0)) checked
      (shift _ _ E_type) (shift _ _ X_type) (shift _ _ H_type) (shift _ _ W_type) (shift _ _ p_type)
      (shift _ _ h_type) (shift _ _ a_type) (shift _ _ b_type) f' seed) as [_ result].
    unfold C, B. rewrite family_condition_instance.
    unfold restricted, restricted_family_map, g, Q, N, M, P, wk_ty. cbv zeta iota delta [fst_ snd_].
    rewrite ren_ty_as_sub, subst_eqm, !subst_thenm, !filler_source_map_substitution, !subst_pull_part,
      !subst_thenm, <- !wk_as_sub.
    assert (N_shape : wk 1 (Q 0) = gen (pull_sg (wk 1 E) (wk 1 W) (wk 1 X) (wk 1 p)
      (thenm (wk 1 W) (wk 1 H) (wk 1 X) (wk 1 h) (wk 1 b))) 0).
    { unfold Q. rewrite wk_as_sub, subst_pull_part, subst_thenm, <- !wk_as_sub. reflexivity. }
    rewrite N_shape.
    exact result. }
  refine (FamilyPairMovementCongruence.relative_map_equation_congruence_typed Σ Γ N E X M X p g
    (fst_ (restricted c)) (thenm M E X f p) o c d body _ _ τ checked C_type body_type c_type d_type τ_type _ _).
  all: unfold body, restricted; lazymatch goal with |- _[! [?u]] = _ =>
    change (wk_fam 1 F) with (Fam Cart Before (map (wk 1) (repeat top 6 ++ [p; E])));
    pose proof (f_equal snd_ (filler_restriction_substitution (at_ [u]) Cart Before
      (map (wk 1) (repeat top 6 ++ [p; E])) (wk 1 W) (wk 1 H) (wk 1 X) (wk 1 h) (wk 1 a) (wk 1 b)
      (Pair star star (wk 1 f) (var 0)) eq_refl)) as at_u;
    cbv zeta in at_u; unfold sub_pair at 1 in at_u; cbn [snd_] in at_u; rewrite at_u;
    assert (fam_at : sub_fam (at_ [u]) (Fam Cart Before (map (wk 1) (repeat top 6 ++ [p; E]))) = F)
      by (unfold F; cbn [sub_fam tr_fam]; f_equal; rewrite map_map; transitivity (map (fun x => x) (repeat top 6 ++ [p; E])); [apply map_ext | apply map_id];
          exact (SourceSubstitution.subst_args_cancel_wk [u]));
    rewrite fam_at; unfold sub_pair; cbn [pT pS fst_ snd_];
    rewrite !SourceSubstitution.subst_args_cancel_wk; reflexivity end.
Qed.
