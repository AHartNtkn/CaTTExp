(* Reading a family pair back from its lift into a pullback (Def 19, §8). *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import FamilyPairEqualityReadback FamilyPostedSquareTyping
  ProductProjectionTyping ProjectedFamilyMapTyping PullbackFormation PullbackPairProjection
  PullbackSquareProjectionCompatibility PullbackSquarePastingLaws.
Import ListNotations.

Theorem family_pair_projection_beta_typed Σ Γ (reverse : bool) E S_ X p a W z e c :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ E star) -> derivable Σ (j_tm Γ S_ star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ p (mapT E X)) -> derivable Σ (j_tm Γ a (mapT S_ X)) ->
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ z (mapT W S_)) ->
  derivable Σ (j_tm Γ e (mapT W E)) ->
  let ending := thenm W S_ X z a in
  derivable Σ (j_tm Γ c (eqm W X (thenm W E X e p) ending)) ->
  let P := pull_sg E S_ X p a in
  let m := into_pull E S_ X p a W e z c in
  let μ := cone_beta P [c;z;e;W] 2 in
  let '(f,q) := projected_family_map E S_ X p a W z m μ in
  let A := mapT W E in let B := PullbackPairProjection.family_condition W E X ending p in
  let input := Pair A B e c in let readback := Pair A B f q in
  let '(source,target) := if reverse then (input,readback) else (readback,input) in
  let path := family_pair_projection_beta reverse E S_ X p a W z e c in
  derivable Σ (j_tm Γ (fst path) (eq_fst source target)) /\
  derivable Σ (j_tm Γ (snd path) (eq_snd source target (fst path))).
Proof.
  intros checked E_type S_type X_type p_type a_type W_type z_type e_type ending c_type P m μ.
  pose proof (thenm_typed _ _ _ _ _ _ _ W_type S_type X_type z_type a_type) as ending_type.
  pose proof (into_pull_typed Σ Γ E S_ X p a W e z c checked E_type S_type X_type p_type a_type
    W_type e_type z_type c_type) as m_type.
  pose proof (pull_projection_beta_typed Σ Γ E S_ X p a W e z c true checked
    E_type S_type X_type p_type a_type W_type e_type z_type c_type) as epsilon_type.
  pose proof (pull_projection_beta_typed Σ Γ E S_ X p a W e z c false checked
    E_type S_type X_type p_type a_type W_type e_type z_type c_type) as mu_type.
  destruct (projected_family_map_typed Σ Γ E S_ X p a W z m μ checked E_type S_type X_type
    W_type p_type a_type z_type m_type mu_type) as [map_type equation_type].
  pose proof (pullback_square_projection_compatibility_typed E S_ X p a W e z c Σ Γ checked
    E_type S_type X_type p_type a_type W_type e_type z_type c_type) as square_type.
  unfold family_pair_projection_beta. cbv zeta.
  fold P m μ ending.
  destruct (projected_family_map E S_ X p a W z m μ) as [f q] eqn:projection.
  assert (f_shape : thenm W (gen P 0) E m (gen P 1) = f).
  { change (fst (projected_family_map E S_ X p a W z m μ) = f). now rewrite projection. }
  change (derivable Σ (j_tm Γ (cone_beta P [c;z;e;W] 1) (eqm W E (thenm W (gen P 0) E m (gen P 1)) e))) in epsilon_type. rewrite f_shape in epsilon_type.
  assert (square_shape : pullback_square_projection_compatibility_type E S_ X p a W e z c =
    eqq W X (thenm W E X f p) ending
      (PullbackSquarePastingLaws.chain W X (thenm W E X f p) (thenm W E X e p) ending
        (FamilyPairEqualityReadback.posted W E X p f e (cone_beta P [c;z;e;W] 1)) c) q).
  { pose proof (f_equal fst projection) as first.
    pose proof (f_equal snd projection) as second. cbn [fst snd] in first, second.
    rewrite <- first, <- second.
    unfold pullback_square_projection_compatibility_type, pasted_square_cancellation_type, projected_family_map.
    cbv beta zeta iota delta [PullbackSquareProjectionCompatibility.left PullbackSquareProjectionCompatibility.right PullbackSquareProjectionCompatibility.L PullbackSquareProjectionCompatibility.R PullbackSquareProjectionCompatibility.left_given PullbackSquareProjectionCompatibility.right_given PullbackSquareProjectionCompatibility.assoc_E PullbackSquareProjectionCompatibility.assoc_S PullbackSquareProjectionCompatibility.post_E PullbackSquareProjectionCompatibility.post_S PullbackSquareProjectionCompatibility.restricted PullbackSquareProjectionCompatibility.map_E PullbackSquareProjectionCompatibility.map_S PullbackSquareProjectionCompatibility.U PullbackSquareProjectionCompatibility.u PullbackSquareProjectionCompatibility.v PullbackSquareProjectionCompatibility.u_X PullbackSquareProjectionCompatibility.v_X PullbackSquareProjectionCompatibility.beta_E PullbackSquareProjectionCompatibility.beta_S PullbackSquareProjectionCompatibility.k PullbackSquareProjectionCompatibility.args PullbackSquareProjectionCompatibility.P].
    cbn [fst snd]. unfold m, μ, P, FamilyPairEqualityReadback.posted, Hm, into_pull.
    reflexivity. }
  rewrite square_shape in square_type.
  apply (family_pair_from_posted_square_typed Σ Γ reverse W E X p ending f e q c _ _
    checked W_type E_type X_type p_type ending_type map_type e_type equation_type c_type epsilon_type square_type).
Qed.
