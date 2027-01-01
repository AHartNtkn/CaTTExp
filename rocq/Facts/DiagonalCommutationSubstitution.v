(* Substitution for the commuting diagonal projection square. *)
From Stdlib Require Import Lia.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ConeSubstitution CylinderEvaluationPostcomposition DiagonalPathSubstitution DiagonalRestrictedLegs
  DiagonalRetractionPasting DiagonalSquarePasting DiagonalSquareRestriction NamedTermSubstitution
  PasteSubstitution PullConeSubstitution PullbackConeComparison PullbackEndpointCommutationPasting
  PullbackFormation PullbackSquareProjectionRestriction PullbackSquareSubstitution
  SelfPullDataSubstitution SourceSubstitution UnaryArrowTransport.
Import ListNotations.
Local Opaque thenm postc glue pull_sg cone_beta.
From CaTTExp.Facts Require Import DiagonalRestrictionSubstitution.

Local Lemma sub_chain rho W X a b c h k :
  sub rho (cylinder_endpoint_chain W X a b c h k) =
  cylinder_endpoint_chain (sub rho W) (sub rho X) (sub rho a) (sub rho b) (sub rho c) (sub rho h) (sub rho k).
Proof. unfold cylinder_endpoint_chain. now rewrite subst_glue, subst_mH. Qed.

Local Lemma solve_right_substitution rho which W X a b c l r suffix same :
  sub rho (PullbackEndpointCommutationPasting.solve_right which W X a b c l r suffix same) =
  PullbackEndpointCommutationPasting.solve_right which (sub rho W) (sub rho X) (sub rho a) (sub rho b) (sub rho c)
    (sub rho l) (sub rho r) (sub rho suffix) (sub rho same).
Proof.
  unfold PullbackEndpointCommutationPasting.solve_right. cbv zeta.
  rewrite DiagonalRestrictionSubstitution.sub_square_chain.
  unfold PullbackEndpointCommutationPasting.append, PullbackEndpointCommutationPasting.append_comparison, PullbackEndpointCommutationPasting.cancel, PullbackEndpointCommutationPasting.chain,
    PullbackEndpointCommutationPasting.reverse.
  rewrite !subst_gencoh. cbn [sub_args map].
  now rewrite !sub_chain, !reverse_map_equality_substitution.
Qed.

Lemma diagonal_restricted_legs_commute_substitution rho X B p W c k z :
  sub rho (diagonal_restricted_legs_commute X B p W c k z) =
  diagonal_restricted_legs_commute (sub rho X) (sub rho B) (sub rho p)
    (sub rho W) (sub rho c) (sub rho k) (sub rho z).
Proof.
  unfold diagonal_restricted_legs_commute, restriction_commutes.
  rewrite subst_gencoh. cbn [sub_args map].
  cbv [DiagonalRestrictedLegs.T_eq DiagonalRestrictedLegs.S_eq DiagonalRestrictedLegs.chain
    DiagonalRestrictedLegs.L_eq DiagonalRestrictedLegs.R_eq].
  rewrite !solve_right_substitution, diagonal_square_restriction_substitution.
  rewrite cone_square_endpoint_rebase_substitution, !sub_chain.
  unfold DiagonalRetractionPasting.posted_path.
  rewrite !subst_gencoh. cbn [sub_args map].
  cbv [DiagonalRestrictedLegs.rho_eq DiagonalSquarePasting.restricted_refl].
  rewrite subst_gencoh. cbn [sub_args map].
  cbv [DiagonalRestrictedLegs.lp DiagonalRestrictedLegs.rp DiagonalRestrictedLegs.hp
    DiagonalRestrictedLegs.kp DiagonalRestrictedLegs.up DiagonalRestrictedLegs.post DiagonalRetractionPasting.post].
  rewrite !DiagonalPathSubstitution.post_equation_substitution.
  rewrite diagonal_restricted_first_substitution, diagonal_restricted_second_substitution.
  cbv [DiagonalRestrictedLegs.move DiagonalRestrictedLegs.chain
    DiagonalRestrictedLegs.S DiagonalRestrictedLegs.T DiagonalRestrictedLegs.rho].
  rewrite !cone_square_path_substitution, !sub_chain.
  cbv [DiagonalRestrictedLegs.on_p DiagonalRestrictedLegs.a0 DiagonalRestrictedLegs.b0
    DiagonalRestrictedLegs.a1 DiagonalRestrictedLegs.b1 DiagonalRestrictedLegs.m
    DiagonalRestrictedLegs.wa DiagonalRestrictedLegs.wb DiagonalRestrictedLegs.u
    DiagonalRestrictedLegs.post DiagonalRetractionPasting.post
    DiagonalRestrictedLegs.da DiagonalRestrictedLegs.db DiagonalRestrictedLegs.da_beta DiagonalRestrictedLegs.db_beta
    DiagonalRestrictedLegs.seed DiagonalRestrictedLegs.ix DiagonalRestrictedLegs.d
    DiagonalRestrictedLegs.D DiagonalRestrictedLegs.a DiagonalRestrictedLegs.b DiagonalRestrictedLegs.z DiagonalRestrictedLegs.P].
  rewrite !DiagonalPathSubstitution.post_equation_substitution, !subst_wh, !subst_assoc3, !subst_unit_r.
  rewrite !subst_thenm, !diagonal_substitution, !subst_pull_part.
  rewrite !pull_cone_beta_substitution by (cbn; lia).
  cbn [sub_args map]. now rewrite !DiagonalPathSubstitution.sub_diagonal_seed, !subst_identity.
Qed.
