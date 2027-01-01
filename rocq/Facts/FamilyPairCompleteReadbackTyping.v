(* Reading back a comparison of family maps lifted into a pullback (Def 19, §8). *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import DependentPairPaths DependentPairPathTyping FamilyPairEqualityReadback
 FamilyPairPathComposition FamilyPairProjectionBetaTyping FamilyPairProjectionComparisonTyping MovedFamilyComposition
 ProductProjectionTyping ProjectedFamilyMapTyping PullbackFormation PullbackPairProjection.
Import ListNotations.

Theorem family_pair_complete_readback_typed Σ Γ E S_ X p a W z m0 c0 m1 c1 k κ :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ E star) -> derivable Σ (j_tm Γ S_ star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ p (mapT E X)) ->
  derivable Σ (j_tm Γ a (mapT S_ X)) -> derivable Σ (j_tm Γ z (mapT W S_)) ->
  let A := mapT W E in let g := thenm W S_ X z a in
  let B := PullbackPairProjection.family_condition W E X g p in
  derivable Σ (j_tm Γ m0 A) -> derivable Σ (j_tm Γ m1 A) ->
  derivable Σ (j_tm Γ c0 (B[^ [m0]])) -> derivable Σ (j_tm Γ c1 (B[^ [m1]])) ->
  let P := pull_sg E S_ X p a in
  let C := mapT W (gen P 0) in let D := PullbackPairProjection.family_condition W (gen P 0) S_ z (gen P 2) in
  let M0 := into_pull E S_ X p a W m0 z c0 in let M1 := into_pull E S_ X p a W m1 z c1 in
  let C0 := cone_beta P [c0;z;m0;W] 2 in let C1 := cone_beta P [c1;z;m1;W] 2 in
  derivable Σ (j_tm Γ k (eqT C M0 M1)) ->
  derivable Σ (j_tm Γ κ (eqT (D[^ [M1]]) (moved C D M0 C0 M1 k) C1)) ->
  let result := family_pair_complete_readback E S_ X p a W z m0 c0 m1 c1 k κ in
  derivable Σ (j_tm Γ (fst result) (eqm W E m0 m1)) /\
  derivable Σ (j_tm Γ (snd result) (eqT (B[^ [m1]]) (moved A B m0 c0 m1 (fst result)) c1)).
Proof.
  intros checked E_type S_type X_type W_type p_type a_type z_type A g B m0_type m1_type c0_type c1_type
    P C D M0 M1 C0 C1 k_type κ_type result.
  pose proof (thenm_typed _ _ _ _ _ _ _ W_type S_type X_type z_type a_type) as g_type.
  pose proof c0_type as c0_eq. pose proof c1_type as c1_eq.
  unfold B in c0_eq, c1_eq. rewrite family_condition_instance in c0_eq, c1_eq.
  pose proof (into_pull_typed Σ Γ E S_ X p a W m0 z c0 checked E_type S_type X_type p_type a_type
    W_type m0_type z_type c0_eq) as M0_type.
  pose proof (into_pull_typed Σ Γ E S_ X p a W m1 z c1 checked E_type S_type X_type p_type a_type
    W_type m1_type z_type c1_eq) as M1_type.
  pose proof (pull_projection_beta_typed Σ Γ E S_ X p a W m0 z c0 false checked
    E_type S_type X_type p_type a_type W_type m0_type z_type c0_eq) as C0_type.
  pose proof (pull_projection_beta_typed Σ Γ E S_ X p a W m1 z c1 false checked
    E_type S_type X_type p_type a_type W_type m1_type z_type c1_eq) as C1_type.
  assert (C0_at : derivable Σ (j_tm Γ C0 (D[^ [M0]]))) by (unfold D; now rewrite family_condition_instance).
  assert (C1_at : derivable Σ (j_tm Γ C1 (D[^ [M1]]))) by (unfold D; now rewrite family_condition_instance).
  destruct (family_pair_projection_comparison_typed Σ Γ E S_ X p a W z M0 M1 C0 C1 k κ
    checked E_type S_type X_type W_type p_type a_type z_type M0_type M1_type C0_at C1_at k_type κ_type)
    as [path mid].
  destruct (projected_family_map_typed Σ Γ E S_ X p a W z M0 C0 checked E_type S_type X_type
    W_type p_type a_type z_type M0_type C0_type) as [f0_type b0_type].
  destruct (projected_family_map_typed Σ Γ E S_ X p a W z M1 C1 checked E_type S_type X_type
    W_type p_type a_type z_type M1_type C1_type) as [f1_type b1_type].
  pose proof (family_pair_projection_beta_typed Σ Γ true E S_ X p a W z m0 c0 checked
    E_type S_type X_type p_type a_type W_type z_type m0_type c0_eq) as start.
  pose proof (family_pair_projection_beta_typed Σ Γ false E S_ X p a W z m1 c1 checked
    E_type S_type X_type p_type a_type W_type z_type m1_type c1_eq) as finish.
  cbv zeta iota in start, finish. fold P M0 M1 C0 C1 in start, finish.
  unfold result, family_pair_complete_readback. cbv zeta.
  fold P M0 M1 C0 C1.
  destruct (projected_family_map E S_ X p a W z M0 C0) as [f0 b0].
  destruct (projected_family_map E S_ X p a W z M1 C1) as [f1 b1].
  cbv iota zeta in start, finish |- *.
  destruct start as [start_path start_eq]. destruct finish as [end_path end_eq].
  destruct (family_pair_projection_beta true E S_ X p a W z m0 c0) as [h0 h0c].
  destruct (family_pair_projection_beta false E S_ X p a W z m1 c1) as [h1 h1c].
  cbn [fst snd fst_ snd_ pT pS eq_fst eq_snd] in *.
  assert (b0_at : derivable Σ (j_tm Γ b0 (B[^ [f0]]))) by (unfold B; now rewrite family_condition_instance).
  assert (b1_at : derivable Σ (j_tm Γ b1 (B[^ [f1]]))) by (unfold B; now rewrite family_condition_instance).
  pose proof (composed_family_map_path_typed Σ Γ W E m0 f0 f1 h0 _
    checked m0_type f0_type f1_type start_path path) as first_path.
  pose proof (compose_dependent_family_comparisons_typed Σ Γ W E X p g m0 f0 f1 c0 b0 b1 h0 _ h0c _
    checked W_type E_type X_type p_type g_type m0_type f0_type f1_type start_path path
    c0_type b0_at b1_at start_eq mid) as first_eq.
  split.
  - exact (composed_family_map_path_typed Σ Γ W E m0 f1 m1 _ h1
      checked m0_type f1_type m1_type first_path end_path).
  - exact (compose_dependent_family_comparisons_typed Σ Γ W E X p g m0 f1 m1 c0 b1 c1 _ h1 _ h1c
      checked W_type E_type X_type p_type g_type m0_type f1_type m1_type first_path end_path
      c0_type b1_at c1_type first_eq end_eq).
Qed.
