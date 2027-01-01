(* Restriction on both components of a family-map comparison (Def 19, §8). *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ContractionReflexivityTyping DependentPairPathTyping EqualityPointElimination
 ProductProjectionTyping PullbackConeComparison PullbackFormation PullbackPairProjection
 RestrictedFamilyEquationChange RestrictedFamilyMapPathTyping RestrictedFamilyPairMotive
 RestrictedFamilyPairPath RestrictedFamilyPairPointTyping ResultTypeFormation
 TransportFamilyRestriction.
Import ListNotations.

Theorem restricted_family_pair_path_typed Σ Γ W H E X p a b h f g c d ζ ξ :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ E star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ H star) -> derivable Σ (j_tm Γ W star) ->
  derivable Σ (j_tm Γ p (mapT E X)) -> derivable Σ (j_tm Γ h (mapT W H)) ->
  derivable Σ (j_tm Γ a (mapT H X)) -> derivable Σ (j_tm Γ b (mapT H X)) ->
  let P := gen (pull_sg E H X p b) in let M := P 0 in let A := mapT M E in
  let B := PullbackPairProjection.family_condition M E X (thenm M H X (P 2) a) p in
  derivable Σ (j_tm Γ f A) -> derivable Σ (j_tm Γ g A) ->
  derivable Σ (j_tm Γ c (B[^ [f]])) -> derivable Σ (j_tm Γ d (B[^ [g]])) ->
  derivable Σ (j_tm Γ ζ (eqm M E f g)) ->
  derivable Σ (j_tm Γ ξ (eqT (B[^ [g]]) (moved A B f c g ζ) d)) ->
  let Q := gen (pull_sg E W X p (thenm W H X h b)) in let N := Q 0 in let A' := mapT N E in
  let z := thenm N W X (Q 2) (thenm W H X h a) in
  let B' := PullbackPairProjection.family_condition N E X z p in
  let F := Fam Cart Before (repeat top 6 ++ [p;E]) in
  let raw := fun m q => restricted_family_map F W H X h a b (Pair star star m q) in
  let source := raw f c in let target := raw g d in
  let comparison := RestrictedFamilyPairPath.restricted_family_pair_path W H E X p a b h f g c d ζ ξ in
  derivable Σ (j_tm Γ (fst comparison) (eqm N E (fst_ source) (fst_ target))) /\
  derivable Σ (j_tm Γ (snd comparison)
    (eqT (B'[^ [fst_ target]]) (moved A' B' (fst_ source) (snd_ source) (fst_ target) (fst comparison)) (snd_ target))).
Proof.
  intros checked E_type X_type H_type W_type p_type h_type a_type b_type P M A B f_type g_type c_type d_type ζ_type ξ_type
    Q N A' z B' F raw source target comparison.
  set (body := restricted_family_map_body W H E X p a b h c).
  set (cm := moved A B f c g ζ).
  set (k := projected_congruence A A' f body g ζ).
  destruct (restricted_family_map_path_typed Σ Γ W H E X p a b h c f g ζ
    checked E_type X_type H_type W_type p_type h_type b_type f_type g_type ζ_type) as [path _].
  split; [exact path|].
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked f_type)) as A_type.
  pose proof (thenm_typed _ _ _ _ _ _ _ W_type H_type X_type h_type b_type) as bh_type.
  pose proof (pull_typed _ _ _ _ _ _ _ checked E_type H_type X_type p_type b_type) as M_type.
  pose proof (pull_typed _ _ _ _ _ _ _ checked E_type W_type X_type p_type bh_type) as N_type.
  destruct (pull_second_projection_and_cell_typed _ _ _ _ _ _ _ checked E_type H_type X_type p_type b_type)
    as [r_type _].
  pose proof (thenm_typed _ _ _ _ _ _ _ M_type H_type X_type r_type a_type) as o_type.
  pose proof (family_condition_formed Σ Γ M E X p (thenm M H X (P 2) a) checked M_type E_type X_type p_type o_type)
    as B_type.
  pose proof (moved_family_map_typed Σ Γ M E B f g c ζ checked f_type g_type ζ_type B_type
    ltac:(discriminate) c_type) as cm_type.
  pose proof c_type as c_eq. unfold B in c_eq, d_type, cm_type, ξ_type.
  rewrite family_condition_instance in c_eq, d_type, cm_type, ξ_type.
  set (motive := RestrictedFamilyPairPath.restricted_family_path_motive W H E X p a b h f c).
  set (center := RestrictedFamilyPairPath.restricted_family_path_point W H E X p a b h f c).
  pose proof (restricted_family_motive_formed Σ Γ W H E X p a b h f c
    checked E_type X_type H_type W_type p_type h_type a_type b_type f_type c_eq) as formed.
  assert (guard : derivable Σ (j_side (s_cells motive))).
  { eapply derive; [apply r_side|constructor]. unfold motive, RestrictedFamilyPairPath.restricted_family_path_motive.
    discriminate. }
  pose proof (restricted_family_path_point_typed Σ Γ W H E X p a b h f c
    checked E_type X_type H_type W_type p_type h_type a_type b_type f_type c_type) as at_center.
  assert (center_type : derivable Σ (j_tm Γ center (motive[^ eq_point_data 1 A f]))).
  { change (derivable Σ (j_tm Γ center (motive[^ [reflT A f;f]]))).
    unfold motive. rewrite restricted_family_motive_instance. exact at_center. }
  pose proof (equality_point_elimination_typed Σ Γ true 1 A f g ζ motive center A_type f_type
    (DependentPairPathTyping.unary_equality_gap Σ M E) formed guard center_type g_type ζ_type) as first.
  unfold motive in first. rewrite restricted_family_motive_instance in first.
  pose proof (restricted_family_equation_change_typed Σ Γ W H E X p a b h g cm d ξ
    checked E_type X_type H_type W_type p_type h_type a_type b_type g_type cm_type d_type ξ_type) as second.
  cbv zeta in first, second. fold P Q M N A A' z B B' F body raw source target k cm in first, second.
  unfold B' in first, second. rewrite family_condition_instance in first. repeat rewrite family_condition_instance in second.
  destruct (reflexivity_cell_premises _ _ _ _ _ _ _
    (Logic.proj2 (term_presupposition _ _ _ _ checked first))) as (codomain & left & middle & _).
  destruct (reflexivity_cell_premises _ _ _ _ _ _ _
    (Logic.proj2 (term_presupposition _ _ _ _ checked second))) as (_ & _ & right & _).
  destruct (reflexivity_cell_premises _ _ _ _ _ _ _ codomain) as (_ & posted & ending & _).
  unfold comparison, RestrictedFamilyPairPath.restricted_family_pair_path. cbv beta zeta iota delta [fst snd].
  fold P Q M N A A' z F body raw source target k cm motive center.
  change (eqm (wk 1 M) (wk 1 X) (thenm (wk 1 M) (wk 1 E) (wk 1 X) (var 0) (wk 1 p))
    (wk 1 (thenm M H X (P 2) a))) with B.
  change (eqm (wk 1 N) (wk 1 X) (thenm (wk 1 N) (wk 1 E) (wk 1 X) (var 0) (wk 1 p)) (wk 1 z)) with B'.
  unfold B, B'. repeat rewrite family_condition_instance.
  exact (PullbackConeComparison.square_chain_typed _ _ _ _ _ _ _ _ _ _ _ N_type X_type posted ending left middle right first second).
Qed.
