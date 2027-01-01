(* Projecting a family map from a pullback with its equation (Def 19, §8). *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ConeSubstitution Def19FamilyBoundaryActions FullStarSourceSquareTyping PasteSubstitution ProductProjectionTyping PullbackFormation
  PullbackPairProjection PullbackSquarePastingLaws SelfPullCellCoherences SelfPullDataSubstitution
  SelfPullPasteFormation SelfPullSupportingCoherences SourceSubstitution SphereBridgeTyping.
Import ListNotations.

Lemma projected_family_map_substitution f E S_ X p a W z m c :
  (sub f (fst (projected_family_map E S_ X p a W z m c)),
   sub f (snd (projected_family_map E S_ X p a W z m c))) =
  projected_family_map (sub f E) (sub f S_) (sub f X) (sub f p) (sub f a)
    (sub f W) (sub f z) (sub f m) (sub f c).
Proof.
  unfold projected_family_map, PullbackSquarePastingLaws.chain. cbn [fst snd].
  rewrite subst_glue, subst_mH. cbn [map fst snd].
  rewrite subst_glue, subst_mH. cbn [map fst snd].
  rewrite filler_post_eqT_substitution, !subst_assoc3, subst_wh.
  cbn [sub_args map]. now rewrite !subst_thenm, !subst_pull_part.
Qed.

Theorem projected_family_map_typed Σ Γ E S_ X p a W z m c :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ E star) -> derivable Σ (j_tm Γ S_ star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ p (mapT E X)) ->
  derivable Σ (j_tm Γ a (mapT S_ X)) -> derivable Σ (j_tm Γ z (mapT W S_)) ->
  let P := gen (pull_sg E S_ X p a) in let U := P 0 in
  derivable Σ (j_tm Γ m (mapT W U)) ->
  derivable Σ (j_tm Γ c (eqm W S_ (thenm W U S_ m (P 2)) z)) ->
  let result := projected_family_map E S_ X p a W z m c in
  derivable Σ (j_tm Γ (fst result) (mapT W E)) /\
  derivable Σ (j_tm Γ (snd result) (eqm W X (thenm W E X (fst result) p) (thenm W S_ X z a))).
Proof.
  intros checked E_type S_type X_type W_type p_type a_type z_type P U m_type c_type result.
  pose proof (pull_typed _ _ _ _ _ _ _ checked E_type S_type X_type p_type a_type) as U_type.
  pose proof (pull_first_projection_typed _ _ _ _ _ _ _ checked E_type S_type X_type p_type a_type) as left.
  destruct (pull_second_projection_and_cell_typed _ _ _ _ _ _ _ checked E_type S_type X_type p_type a_type)
    as [right square].
  set (l := thenm W U E m (P 1)).
  set (r := thenm W U S_ m (P 2)).
  set (l_base := thenm U E X (P 1) p).
  set (r_base := thenm U S_ X (P 2) a).
  set (source := thenm W E X l p).
  set (dest := thenm W S_ X r a).
  set (end_ := thenm W S_ X z a).
  set (l_post := thenm W U X m l_base).
  set (r_post := thenm W U X m r_base).
  pose proof (thenm_typed _ _ _ _ _ _ _ W_type U_type E_type m_type left) as l_type.
  pose proof (thenm_typed _ _ _ _ _ _ _ W_type U_type S_type m_type right) as r_type.
  pose proof (thenm_typed _ _ _ _ _ _ _ U_type E_type X_type left p_type) as l_base_type.
  pose proof (thenm_typed _ _ _ _ _ _ _ U_type S_type X_type right a_type) as r_base_type.
  pose proof (thenm_typed _ _ _ _ _ _ _ W_type E_type X_type l_type p_type) as source_type.
  pose proof (thenm_typed _ _ _ _ _ _ _ W_type S_type X_type r_type a_type) as dest_type.
  pose proof (thenm_typed _ _ _ _ _ _ _ W_type S_type X_type z_type a_type) as end_type.
  pose proof (thenm_typed _ _ _ _ _ _ _ W_type U_type X_type m_type l_base_type) as l_post_type.
  pose proof (thenm_typed _ _ _ _ _ _ _ W_type U_type X_type m_type r_base_type) as r_post_type.
  pose proof (assoc3_typed _ _ _ _ _ _ _ _ _ W_type U_type E_type X_type m_type left p_type) as l_assoc.
  pose proof (assoc3_typed _ _ _ _ _ _ _ _ _ W_type U_type S_type X_type m_type right a_type) as r_assoc.
  pose proof (wh_typed _ _ _ _ _ _ _ _ _ checked W_type U_type X_type m_type l_base_type r_base_type square) as whisker.
  pose proof (three_typed Σ Γ W X source l_post r_post dest _ _ _
    W_type X_type source_type l_post_type r_post_type dest_type l_assoc whisker r_assoc) as pasted.
  pose proof (sphere_post_equation_typed Σ Γ W S_ X r z c a checked W_type S_type X_type
    r_type z_type c_type a_type) as closing.
  split; [exact l_type|].
  exact (full_star_map_chain_typed Σ Γ W X source dest end_ _ _
    W_type X_type source_type dest_type end_type pasted closing).
Qed.
