(* The reflexive case of restricting a family comparison (Def 19, §8). *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ContractionReflexivity ContractionReflexivityTyping DependentPairPathTyping
 EqualityActionComputation EqualityTelescopeFormation FamilyMapPastingTyping FamilyPairMovementCongruence
 ProductProjectionTyping SquareChainLastBackwardTyping PullbackFormation PullbackPairProjection RestrictedFamilyEquationChange
 RestrictedFamilyMapPathTyping RestrictedFamilyPairPath ResultTypeFormation SquareResultCongruence TransportFamilyRestriction
 TransportFamilyValueTyping.
Import ListNotations.

Theorem restricted_family_path_point_typed Σ Γ W H E X p a b h f c :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ E star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ H star) -> derivable Σ (j_tm Γ W star) ->
  derivable Σ (j_tm Γ p (mapT E X)) -> derivable Σ (j_tm Γ h (mapT W H)) ->
  derivable Σ (j_tm Γ a (mapT H X)) -> derivable Σ (j_tm Γ b (mapT H X)) ->
  let P := gen (pull_sg E H X p b) in let M := P 0 in
  let A := mapT M E in let o := thenm M H X (P 2) a in
  let B := PullbackPairProjection.family_condition M E X o p in
  derivable Σ (j_tm Γ f A) -> derivable Σ (j_tm Γ c (B[^ [f]])) ->
  let F := Fam Cart Before (repeat top 6 ++ [p;E]) in
  let Q := gen (pull_sg E W X p (thenm W H X h b)) in let N := Q 0 in
  let z := thenm N W X (Q 2) (thenm W H X h a) in
  let A' := mapT N E in let B' := PullbackPairProjection.family_condition N E X z p in
  let body := restricted_family_map_body W H E X p a b h c in
  let id_f := reflT A f in
  let z0 := projected_congruence A A' f body f id_f in
  let c0 := moved A B f c f id_f in
  let restricted := fun u => restricted_family_map F W H X h a b (Pair star star f u) in
  let u := fst_ (restricted c) in let C := snd_ (restricted c) in
  derivable Σ (j_tm Γ (RestrictedFamilyPairPath.restricted_family_path_point W H E X p a b h f c)
    (eqT (B'[^ [u]]) (moved A' B' u C u z0) (snd_ (restricted c0)))).
Proof.
  intros checked E_type X_type H_type W_type p_type h_type a_type b_type P M A o B f_type c_type
    F Q N z A' B' body id_f z0 c0 restricted u C.
  pose proof c_type as c_eq. unfold B in c_eq. rewrite family_condition_instance in c_eq.
  pose proof (thenm_typed _ _ _ _ _ _ _ W_type H_type X_type h_type a_type) as ah_type.
  pose proof (thenm_typed _ _ _ _ _ _ _ W_type H_type X_type h_type b_type) as bh_type.
  pose proof (pull_typed _ _ _ _ _ _ _ checked E_type H_type X_type p_type b_type) as M_type.
  pose proof (pull_typed _ _ _ _ _ _ _ checked E_type W_type X_type p_type bh_type) as N_type.
  destruct (pull_second_projection_and_cell_typed _ _ _ _ _ _ _ checked E_type H_type X_type p_type b_type)
    as [r_type _].
  destruct (pull_second_projection_and_cell_typed _ _ _ _ _ _ _ checked E_type W_type X_type p_type bh_type)
    as [r'_type _].
  pose proof (thenm_typed _ _ _ _ _ _ _ M_type H_type X_type r_type a_type) as o_type.
  pose proof (thenm_typed _ _ _ _ _ _ _ N_type W_type X_type r'_type ah_type) as z_type.
  pose proof (family_condition_formed Σ Γ M E X p o checked M_type E_type X_type p_type o_type) as B_type.
  pose proof (family_condition_formed Σ Γ N E X p z checked N_type E_type X_type p_type z_type) as B'_type.
  destruct (restricted_family_map_typed Σ Γ F W H X h a b (Pair star star f c) checked E_type X_type H_type W_type
    p_type h_type a_type b_type f_type c_eq) as [u_type C_type].
  fold restricted u C in u_type, C_type.
  assert (C_at : derivable Σ (j_tm Γ C (B'[^ [u]]))) by (unfold B'; now rewrite family_condition_instance).
  assert (id_f_type : derivable Σ (j_tm Γ id_f (eqm M E f f))).
  { apply (refl_at_typed Σ Γ 1 A f f). change (derivable Σ (j_ty Γ (eqT A f f))).
    exact (equality_type_formation_at_last_gap _ _ _ _ _ (Logic.proj2 (term_presupposition _ _ _ _ checked f_type)) f_type f_type). }
  set (id_u := reflT A' u).
  assert (id_u_type : derivable Σ (j_tm Γ id_u (eqm N E u u))).
  { apply (refl_at_typed Σ Γ 1 A' u u). change (derivable Σ (j_ty Γ (eqT A' u u))).
    exact (equality_type_formation_at_last_gap _ _ _ _ _ (Logic.proj2 (term_presupposition _ _ _ _ checked u_type)) u_type u_type). }
  destruct (restricted_family_map_path_typed Σ Γ W H E X p a b h c f f id_f checked E_type X_type H_type W_type
    p_type h_type b_type f_type f_type id_f_type) as [z0_type z0_beta].
  fold M N A A' body id_f u id_u z0 in z0_type, z0_beta.
  pose proof (moved_family_path_change_typed Σ Γ N E X p z u u C z0 id_u _
    checked N_type E_type X_type p_type z_type u_type u_type C_at z0_type id_u_type z0_beta) as first.
  pose proof (FamilyMapPastingTyping.beta_moved_family_map_typed Σ Γ N E B' u C
    checked u_type B'_type ltac:(discriminate) C_at) as second.
  pose proof (FamilyMapPastingTyping.beta_moved_family_map_typed Σ Γ M E B f c
    checked f_type B_type ltac:(discriminate) c_type) as beta_source.
  pose proof (moved_family_map_typed Σ Γ M E B f f c id_f checked f_type f_type id_f_type
    B_type ltac:(discriminate) c_type) as c0_type.
  unfold B in c0_type, beta_source. rewrite family_condition_instance in c0_type, beta_source.
  pose proof (restricted_family_equation_change_typed Σ Γ W H E X p a b h f c0 c _
    checked E_type X_type H_type W_type p_type h_type a_type b_type f_type c0_type c_eq beta_source) as third.
  cbv zeta in first, second, third. fold M N A A' B B' u C id_f id_u body z0 c0 in first, second, third.
  unfold B' in first, second, third.
  rewrite family_condition_instance in first, second.
  repeat rewrite family_condition_instance in third.
  destruct (reflexivity_cell_premises _ _ _ _ _ _ _
    (Logic.proj2 (term_presupposition _ _ _ _ checked first))) as (codomain & left & middle & _).
  destruct (reflexivity_cell_premises _ _ _ _ _ _ _
    (Logic.proj2 (term_presupposition _ _ _ _ checked third))) as (_ & last & _ & _).
  destruct (reflexivity_cell_premises _ _ _ _ _ _ _ codomain) as (_ & posted & _ & _).
  unfold RestrictedFamilyPairPath.restricted_family_path_point. cbv zeta.
  fold P M Q N F A A' o z B B' restricted u C body id_f id_u z0 c0.
  unfold B, B'. repeat rewrite family_condition_instance.
  unfold constant_result_congruence_beta, square_result_congruence in first.
  unfold body in first.
  repeat rewrite RestrictedFamilyMapPathTyping.restricted_family_map_body_instance in first.
  change (eqm (wk 1 M) (wk 1 X)
    (thenm (wk 1 M) (wk 1 E) (wk 1 X) (var 0) (wk 1 p)) (wk 1 o)) with B.
  change (eqm (wk 1 N) (wk 1 X)
    (thenm (wk 1 N) (wk 1 E) (wk 1 X) (var 0) (wk 1 p)) (wk 1 z)) with B'.
  unfold B, B'. repeat rewrite family_condition_instance.
  exact (square_chain_last_backward_typed _ _ _ _ _ _ _ _ _ _ _ _ _
    N_type X_type posted z_type left middle C_type last first second third).
Qed.
