(* The identity map agrees with the repeated first projection if the two projections agree over the base. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CanonicalCylinderPostcomposition ContractionReflexivity ContractionReflexivityTyping
  CylinderEvaluationPostcomposition EqualityTelescopeFormation Presupposition ProductProjectionTyping PullbackConeSquareEndpointRebase
  PullbackEndpointCommutationPasting PullbackFormation PullbackSquareProjectionRestriction
  ResidualFormation ResultTypeFormation SphereBridgeTyping TermFormation UnaryArrowTransport.
From CaTTExp.Facts Require Import DiagonalIdentitySquare DiagonalRetractionPasting PullbackProjectionComparison.
Import ListNotations.
Local Definition chain := cylinder_endpoint_chain.
Local Definition suffix := PullbackEndpointCommutationPasting.append.
Local Definition post := DiagonalRetractionPasting.post.

Lemma reflexive_unary_map_typed Sigma Gamma W X f :
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma f (mapT W X)) ->
  derivable Sigma (j_tm Gamma (reflT (mapT W X) f) (eqm W X f f)).
Proof.
  intros W_type X_type f_type.
  assert (formed : derivable Sigma (j_ty Gamma (mapT W X))).
  { apply maps_formation_iff. split.
    - exact (term_context _ _ _ _ W_type).
    - split; [exact X_type|now constructor]. }
  unfold reflT. eapply (refl_at_typed Sigma Gamma 1).
  exact (equality_type_formation_at_last_gap Sigma Gamma _ _ _ formed f_type f_type).
Qed.

Section Comparison.
Context (X B p h v : tm).
Local Definition P := pull_sg X X B p p.
Local Definition W := gen P 0.
Local Definition a := gen P 1.
Local Definition b := gen P 2.
Local Definition z := gen P 3.
Local Definition I := id_ob W.
Local Definition a0 := thenm W W X I a.
Local Definition b0 := thenm W W X I b.
Local Definition on_p q := thenm W X B q p.
Local Definition L := unit_l W X a.
Local Definition ub := unit_l W X b.
Local Definition R := suffix W X b0 b a ub h.
Local Definition lp := post W X B a0 a p L.
Local Definition bp := post W X B b0 b p ub.
Local Definition rp := post W X B b0 a p R.
Local Definition hp := post W X B a b p h.
Local Definition S := cone_square_path W W X X B I a b p p z.
Local Definition S_eq := PullbackEndpointCommutationPasting.solve_right false W B (on_p a0) (on_p b0) (on_p b)
  (chain W B (on_p a0) (on_p a) (on_p b) lp z) S bp (identity_restriction W X B a b p z).
Local Definition R_eq := DiagonalRetractionPasting.posted_suffix W X B p b0 b a ub h.
Local Definition commute :=
  identity_commutes W B (on_p a0) (on_p b0) (on_p a) (on_p b) lp bp hp z S rp v S_eq R_eq.
Local Definition seed := reflT (mapT W B) (on_p a).
Definition diagonal_matching_lift := into_pull X X B p p W a a seed.
Definition diagonal_identity_comparison :=
  pullback_comparison_from_commuting_projections X X B p p W a a seed I L R commute.

Local Opaque thenm wh assoc3 postc glue pull_sg cone_beta.
Theorem diagonal_identity_comparison_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma X star) -> derivable Sigma (j_tm Gamma B star) ->
  derivable Sigma (j_tm Gamma p (mapT X B)) ->
  derivable Sigma (j_tm Gamma h (eqm W X a b)) ->
  derivable Sigma (j_tm Gamma v (eqq W B (on_p a) (on_p b) hp z)) ->
  derivable Sigma (j_tm Gamma diagonal_identity_comparison (eqm W W diagonal_matching_lift I)).
Proof.
  intros checked X_type B_type p_type h_type v_type.
  pose proof (pull_typed _ _ _ _ _ _ _ checked X_type X_type B_type p_type p_type) as W_type.
  pose proof (pull_first_projection_typed _ _ _ _ _ _ _ checked X_type X_type B_type p_type p_type) as a_type.
  destruct (pull_second_projection_and_cell_typed Sigma Gamma X X B p p checked X_type X_type B_type p_type p_type)
    as [b_type z_type].
  fold P W a b z in W_type, a_type, b_type, z_type.
  pose proof (object_identity_typed _ _ _ W_type) as I_type. fold I in I_type.
  pose proof (thenm_typed _ _ _ _ _ _ _ W_type W_type X_type I_type a_type) as a0_type. fold a0 in a0_type.
  pose proof (thenm_typed _ _ _ _ _ _ _ W_type W_type X_type I_type b_type) as b0_type. fold b0 in b0_type.
  assert (posted : forall y, derivable Sigma (j_tm Gamma y (mapT W X)) ->
    derivable Sigma (j_tm Gamma (on_p y) (mapT W B))).
  { intros y y_type. unfold on_p. now apply thenm_typed. }
  pose proof (posted _ a_type) as ap_type.
  pose proof (posted _ b_type) as bp_type.
  pose proof (posted _ a0_type) as a0p_type.
  pose proof (posted _ b0_type) as b0p_type.
  pose proof (DiagonalIdentitySquare.unit_l_typed _ _ _ _ _ checked W_type X_type a_type) as L_type. fold L in L_type.
  pose proof (DiagonalIdentitySquare.unit_l_typed _ _ _ _ _ checked W_type X_type b_type) as ub_type. fold ub in ub_type.
  assert (R_type : derivable Sigma (j_tm Gamma R (eqm W X b0 a))).
  { unfold R, suffix, PullbackEndpointCommutationPasting.append.
    apply cylinder_endpoint_chain_typed; try assumption. now apply reverse_map_equality_typed. }
  pose proof (reflexive_unary_map_typed _ _ _ _ _ W_type B_type ap_type) as seed_type. fold seed in seed_type.
  pose proof (sphere_post_equation_typed _ _ _ _ _ _ _ _ _ checked W_type X_type B_type a0_type a_type L_type p_type) as lp_type.
  pose proof (sphere_post_equation_typed _ _ _ _ _ _ _ _ _ checked W_type X_type B_type b0_type b_type ub_type p_type) as ubp_type.
  pose proof (sphere_post_equation_typed _ _ _ _ _ _ _ _ _ checked W_type X_type B_type b0_type a_type R_type p_type) as rp_type.
  pose proof (sphere_post_equation_typed _ _ _ _ _ _ _ _ _ checked W_type X_type B_type a_type b_type h_type p_type) as hp_type.
  assert (S_type : derivable Sigma (j_tm Gamma S (eqm W B (on_p a0) (on_p b0)))).
  { exact (restricted_given_square_typed _ _ _ _ _ _ _ _ _ _ _ _ _ checked
      W_type W_type X_type X_type B_type I_type a_type b_type p_type p_type z_type). }
  pose proof (identity_restriction_typed W X B a b p z Sigma Gamma checked
    W_type X_type B_type a_type b_type p_type z_type) as normalized.
  pose proof (cylinder_endpoint_chain_typed _ _ _ _ _ _ _ _ _
    W_type B_type a0p_type ap_type bp_type lp_type z_type) as chain_lp.
  pose proof (PullbackEndpointCommutationPasting.solve_right_typed _ _ false _ _ _ _ _ _ _ _ _ checked
    W_type B_type a0p_type b0p_type bp_type chain_lp S_type ubp_type normalized) as S_eq_type.
  pose proof (DiagonalRetractionPasting.posted_suffix_typed _ _ _ _ _ _ _ _ _ _ _
    W_type X_type B_type p_type b0_type b_type a_type ub_type h_type) as R_eq_type.
  pose proof (identity_commutes_typed Sigma Gamma W B (on_p a0) (on_p b0) (on_p a) (on_p b) lp bp hp z S rp v S_eq R_eq
    W_type B_type a0p_type b0p_type ap_type bp_type lp_type ubp_type hp_type z_type S_type rp_type v_type S_eq_type R_eq_type)
    as commute_type.
  exact (pullback_comparison_from_commuting_projections_typed Sigma Gamma X X B p p W a a seed I L R commute
    checked X_type X_type B_type p_type p_type W_type a_type a_type seed_type I_type L_type R_type commute_type).
Qed.
End Comparison.
