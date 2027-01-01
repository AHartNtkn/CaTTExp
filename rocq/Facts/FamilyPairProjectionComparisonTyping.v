(* Projecting both components of a comparison between pullback family maps (Def 19, §8). *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ContractionReflexivityTyping DependentPairPathTyping FamilyPairEqualityReadback
 ProductProjectionTyping ProjectedFamilyEquationChange ProjectedFamilyMapChange ProjectedFamilyMapTyping
 PullbackFormation PullbackPairProjection ResultTypeFormation SphereBridgeTyping PullbackConeComparison.
Import ListNotations.

Theorem family_pair_projection_comparison_typed Σ Γ E S_ X p a W z m n c d k κ :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ E star) -> derivable Σ (j_tm Γ S_ star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ p (mapT E X)) ->
  derivable Σ (j_tm Γ a (mapT S_ X)) -> derivable Σ (j_tm Γ z (mapT W S_)) ->
  let P := gen (pull_sg E S_ X p a) in let U := P 0 in let A := mapT W U in
  let B := PullbackPairProjection.family_condition W U S_ z (P 2) in
  derivable Σ (j_tm Γ m A) -> derivable Σ (j_tm Γ n A) ->
  derivable Σ (j_tm Γ c (B[^ [m]])) -> derivable Σ (j_tm Γ d (B[^ [n]])) ->
  derivable Σ (j_tm Γ k (eqm W U m n)) ->
  derivable Σ (j_tm Γ κ (eqT (B[^ [n]]) (moved A B m c n k) d)) ->
  let A' := mapT W E in let B' := PullbackPairProjection.family_condition W E X (thenm W S_ X z a) p in
  let source := projected_family_map E S_ X p a W z m c in
  let target := projected_family_map E S_ X p a W z n d in
  let k' := family_pair_projection_path E S_ X p a W z m n k in
  derivable Σ (j_tm Γ k' (eqm W E (fst source) (fst target))) /\
  derivable Σ (j_tm Γ (family_pair_projection_comparison E S_ X p a W z m n c d k κ)
    (eqT (B'[^ [fst target]]) (moved A' B' (fst source) (snd source) (fst target) k') (snd target))).
Proof.
  intros checked E_type S_type X_type W_type p_type a_type z_type P U A B m_type n_type c_type d_type
    k_type κ_type A' B' source target k'.
  pose proof (pull_typed _ _ _ _ _ _ _ checked E_type S_type X_type p_type a_type) as U_type.
  pose proof (pull_first_projection_typed _ _ _ _ _ _ _ checked E_type S_type X_type p_type a_type) as l_type.
  pose proof (sphere_post_equation_typed Σ Γ W U E m n k (P 1) checked W_type U_type E_type m_type n_type
    k_type l_type) as projected_path.
  split; [exact projected_path|].
  destruct (pull_second_projection_and_cell_typed _ _ _ _ _ _ _ checked E_type S_type X_type p_type a_type)
    as [r_type _].
  pose proof (family_condition_formed Σ Γ W U S_ (P 2) z checked W_type U_type S_type r_type z_type) as B_type.
  set (nc := moved A B m c n k).
  pose proof (moved_family_map_typed Σ Γ W U B m n c k checked m_type n_type k_type B_type
    ltac:(discriminate) c_type) as nc_type.
  unfold B in c_type, d_type, nc_type, κ_type. rewrite family_condition_instance in c_type, d_type, nc_type, κ_type.
  pose proof (projected_family_map_change_typed Σ Γ E S_ X p a W z m c n k checked E_type S_type X_type W_type
    p_type a_type z_type m_type n_type k_type c_type) as first.
  pose proof (projected_family_equation_change_typed Σ Γ E S_ X p a W z n nc d κ
    checked E_type S_type X_type W_type p_type a_type z_type n_type nc_type d_type κ_type) as second.
  cbv zeta in first, second.
  repeat rewrite family_condition_instance in first, second.
  destruct (reflexivity_cell_premises _ _ _ _ _ _ _
    (Logic.proj2 (term_presupposition _ _ _ _ checked first))) as (C_type & left & middle & _).
  destruct (reflexivity_cell_premises _ _ _ _ _ _ _
    (Logic.proj2 (term_presupposition _ _ _ _ checked second))) as (_ & _ & right & _).
  destruct (reflexivity_cell_premises _ _ _ _ _ _ _ C_type) as (_ & posted & finish & _).
  set (g := thenm W S_ X z a).
  set (y := thenm W U E n (P 1)).
  set (C := B'[^ [y]]).
  set (step := projected_congruence (B[^ [n]]) C nc
    (snd (projected_family_map (wk 1 E) (wk 1 S_) (wk 1 X) (wk 1 p) (wk 1 a) (wk 1 W) (wk 1 z)
      (wk 1 n) (var 0))) d κ).
  change (derivable Σ (j_tm Γ
    (glue (view C)
      [moved A' B' (fst source) (snd source) y k'; snd (projected_family_map E S_ X p a W z n nc); snd target]
      [(0,1,projected_family_map_change E S_ X p a W z m c n k);(1,2,step)] 0 2)
    (eqT C (moved A' B' (fst source) (snd source) y k') (snd target)))).
  unfold step, C, B, B'. repeat rewrite family_condition_instance.
  exact (PullbackConeComparison.square_chain_typed _ _ _ _ _ _ _ _ _ _ _ W_type X_type posted finish left middle right first second).
Qed.
