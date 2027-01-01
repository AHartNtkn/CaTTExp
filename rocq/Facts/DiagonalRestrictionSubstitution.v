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

Lemma restricted_given_square_substitution rho W V E S B g e x p t z :
  sub rho (restricted_given_square W V E S B g e x p t z) =
  restricted_given_square (sub rho W) (sub rho V) (sub rho E) (sub rho S) (sub rho B)
    (sub rho g) (sub rho e) (sub rho x) (sub rho p) (sub rho t) (sub rho z).
Proof.
  unfold restricted_given_square, PullbackSquareProjectionRestriction.rebase. cbv zeta.
  now rewrite subst_three, subst_mH, subst_wh, !subst_assoc3, !subst_thenm.
Qed.

Local Lemma sub_rebase rho W V X g a b A B u l r :
  sub rho (PullbackSquareProjectionRestriction.rebase W V X g a b A B u l r) =
  PullbackSquareProjectionRestriction.rebase (sub rho W) (sub rho V) (sub rho X) (sub rho g)
    (sub rho a) (sub rho b) (sub rho A) (sub rho B) (sub rho u) (sub rho l) (sub rho r).
Proof.
  unfold PullbackSquareProjectionRestriction.rebase.
  now rewrite subst_three, subst_mH, subst_wh, !subst_thenm.
Qed.

Local Lemma sub_square_chain rho W X a b l m r h k :
  sub rho (PullbackConeComparison.square_chain W X a b l m r h k) =
  PullbackConeComparison.square_chain (sub rho W) (sub rho X) (sub rho a) (sub rho b)
    (sub rho l) (sub rho m) (sub rho r) (sub rho h) (sub rho k).
Proof. unfold PullbackConeComparison.square_chain. now rewrite subst_gencoh. Qed.

Local Lemma sub_restrict_chain rho W X a b c h k :
  sub rho (PullbackSquareProjectionRestriction.chain W X a b c h k) =
  PullbackSquareProjectionRestriction.chain (sub rho W) (sub rho X) (sub rho a) (sub rho b)
    (sub rho c) (sub rho h) (sub rho k).
Proof.
  unfold PullbackSquareProjectionRestriction.chain, PullbackSquarePastingLaws.chain.
  rewrite subst_glue, subst_mH. reflexivity.
Qed.

Lemma projected_square_restriction_substitution rho E S B p q V e x z W g :
  sub rho (pullback_square_projection_restriction E S B p q V e x z W g) =
  pullback_square_projection_restriction (sub rho E) (sub rho S) (sub rho B)
    (sub rho p) (sub rho q) (sub rho V) (sub rho e) (sub rho x) (sub rho z) (sub rho W) (sub rho g).
Proof.
  unfold pullback_square_projection_restriction. rewrite !sub_square_chain.
  unfold PullbackSquareProjectionRestriction.left_comp, PullbackSquareProjectionRestriction.right_comp,
    PullbackSquareProjectionRestriction.middle_comp,
    PullbackSquareProjectionRestriction.rebracket, PullbackSquareProjectionRestriction.restricted_square_comparison,
    PullbackSquareProjectionRestriction.interchange.
  rewrite !subst_gencoh. cbn [sub_args map].
  rewrite !subst_gencoh. cbn [sub_args map].
  rewrite pullback_square_projection_compatibility_substitution.
  unfold PullbackSquareProjectionRestriction.left_route, PullbackSquareProjectionRestriction.right_route,
    PullbackSquareProjectionRestriction.left_norm, PullbackSquareProjectionRestriction.right_norm,
    PullbackSquareProjectionRestriction.left_orig, PullbackSquareProjectionRestriction.right_orig,
    PullbackSquareProjectionRestriction.left_restricted, PullbackSquareProjectionRestriction.right_restricted,
    PullbackSquareProjectionRestriction.given_restricted, PullbackSquareProjectionRestriction.restricted_cone_square.
  rewrite !sub_restrict_chain, !sub_rebase.
  rewrite !restricted_given_square_substitution, !subst_reflT, !restricted_given_square_substitution.
  cbv [PullbackSquareProjectionRestriction.ordinary_cone_square
    PullbackSquareProjectionRestriction.A  PullbackSquareProjectionRestriction.B  PullbackSquareProjectionRestriction.C
    PullbackSquareProjectionRestriction.D
    PullbackSquareProjectionRestriction.a_assoc  PullbackSquareProjectionRestriction.e_assoc
    PullbackSquareProjectionRestriction.b_assoc  PullbackSquareProjectionRestriction.x_assoc
    PullbackSquareProjectionRestriction.l  PullbackSquareProjectionRestriction.r
    PullbackSquareProjectionRestriction.a  PullbackSquareProjectionRestriction.b
    PullbackSquareProjectionRestriction.ap  PullbackSquareProjectionRestriction.ep
    PullbackSquareProjectionRestriction.bt  PullbackSquareProjectionRestriction.xt
    PullbackSquareProjectionRestriction.kp  PullbackSquareProjectionRestriction.kt
    PullbackSquareProjectionRestriction.up  PullbackSquareProjectionRestriction.vt
    PullbackSquareProjectionRestriction.eta_E  PullbackSquareProjectionRestriction.eta_S
    PullbackSquareProjectionRestriction.post  PullbackSquareProjectionRestriction.k
    PullbackSquareProjectionRestriction.args  PullbackSquareProjectionRestriction.u
    PullbackSquareProjectionRestriction.v'  PullbackSquareProjectionRestriction.U  PullbackSquareProjectionRestriction.P].
  rewrite !sub_restrict_chain, !subst_three, !subst_mH.
  rewrite !DiagonalPathSubstitution.post_equation_substitution, !subst_wh, !subst_eqm.
  rewrite !subst_assoc3. rewrite !subst_thenm. rewrite !subst_pull_part.
  rewrite !pull_cone_beta_substitution by (cbn; lia).
  rewrite !PullbackSquareSubstitution.sub_pull_lift.
  reflexivity.
Qed.

Lemma diagonal_square_restriction_substitution rho X B p W g :
  sub rho (diagonal_square_restriction X B p W g) =
  diagonal_square_restriction (sub rho X) (sub rho B) (sub rho p) (sub rho W) (sub rho g).
Proof.
  unfold diagonal_square_restriction.
  rewrite projected_square_restriction_substitution, !subst_identity.
  now rewrite DiagonalPathSubstitution.sub_diagonal_seed.
Qed.
