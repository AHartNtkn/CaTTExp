(* Ambient substitution for the square comparisons in the relative-zero fields. *)
From Stdlib Require Import Lia.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ConeSubstitution CylinderEndpointPostcompositionCoherences CylinderEvaluationPostcomposition
  DiagonalRestrictedLegs DiagonalRetractionPasting DiagonalSquareRestriction NamedTermSubstitution PasteSubstitution
  PostcompositionSubstitution PullConeSubstitution PullbackConeSquareEndpointRebase PullbackFormation SelfPullDataSubstitution SourceSubstitution.
Import ListNotations.

Lemma cone_square_path_substitution rho W U E S X f e q p t z :
  sub rho (cone_square_path W U E S X f e q p t z) =
  cone_square_path (sub rho W) (sub rho U) (sub rho E) (sub rho S) (sub rho X)
    (sub rho f) (sub rho e) (sub rho q) (sub rho p) (sub rho t) (sub rho z).
Proof.
  unfold cone_square_path. cbv zeta.
  rewrite subst_three, subst_mH, !subst_wh, !subst_assoc3, !subst_thenm.
  reflexivity.
Qed.

Local Lemma post_equation_substitution rho W X B a b p h :
  sub rho (term (postc (Cel (Hm W X a b) h) B p)) =
  term (postc (Cel (Hm (sub rho W) (sub rho X) (sub rho a) (sub rho b)) (sub rho h))
    (sub rho B) (sub rho p)).
Proof.
  pose proof (f_equal term (postc_substitution rho (Hm W X a b) h B p ltac:(discriminate))) as action.
  change (sub rho (term (postc (Cel (Hm W X a b) h) B p)) =
    term (postc (Cel (sub_hom rho (Hm W X a b)) (sub rho h)) (sub rho B) (sub rho p))) in action.
  now rewrite subst_hm in action.
Qed.

Lemma cone_map_change_substitution rho W V U E X g k f e p delta :
  sub rho (projected_cone_map_change W V U E X g k f e p delta) =
  projected_cone_map_change (sub rho W) (sub rho V) (sub rho U) (sub rho E) (sub rho X)
    (sub rho g) (sub rho k) (sub rho f) (sub rho e) (sub rho p) (sub rho delta).
Proof.
  unfold projected_cone_map_change, PullbackConeSquareEndpointRebase.post, CylinderEndpointPostcompositionCoherences.post_eq.
  cbv zeta. rewrite post_equation_substitution.
  unfold PullbackConeSquareEndpointRebase.chain, cylinder_endpoint_chain.
  rewrite subst_glue, subst_mH. cbn [sub_args map].
  rewrite post_equation_substitution, subst_assoc3, !subst_thenm.
  reflexivity.
Qed.

Lemma cone_square_endpoint_rebase_substitution rho W V U E S X g k f e q p t delta z :
  sub rho (cone_square_endpoint_rebase W V U E S X g k f e q p t delta z) =
  cone_square_endpoint_rebase (sub rho W) (sub rho V) (sub rho U) (sub rho E) (sub rho S) (sub rho X)
    (sub rho g) (sub rho k) (sub rho f) (sub rho e) (sub rho q) (sub rho p) (sub rho t)
    (sub rho delta) (sub rho z).
Proof.
  unfold cone_square_endpoint_rebase, PullbackConeSquareEndpointRebase.rebase.
  rewrite subst_gencoh. cbn [sub_args map].
  unfold PullbackConeSquareEndpointRebase.left_change, PullbackConeSquareEndpointRebase.right_change,
    PullbackConeSquareEndpointRebase.left_change_eq, PullbackConeSquareEndpointRebase.right_change_eq.
  rewrite !cone_map_change_substitution.
  unfold PullbackConeSquareEndpointRebase.leg_change.
  rewrite !subst_gencoh. cbn [sub_args map].
  unfold PullbackConeSquareEndpointRebase.left_at_f, PullbackConeSquareEndpointRebase.right_at_f,
    PullbackConeSquareEndpointRebase.left_at_k, PullbackConeSquareEndpointRebase.right_at_k,
    PullbackConeSquareEndpointRebase.left_restricted, PullbackConeSquareEndpointRebase.right_restricted,
    PullbackConeSquareEndpointRebase.ep, PullbackConeSquareEndpointRebase.qt,
    PullbackConeSquareEndpointRebase.e_k, PullbackConeSquareEndpointRebase.q_k.
  now rewrite !subst_assoc3, !subst_thenm.
Qed.

Local Lemma sub_chain rho W X a b c h k :
  sub rho (cylinder_endpoint_chain W X a b c h k) =
  cylinder_endpoint_chain (sub rho W) (sub rho X) (sub rho a) (sub rho b) (sub rho c) (sub rho h) (sub rho k).
Proof.
  unfold cylinder_endpoint_chain. rewrite subst_glue, subst_mH. reflexivity.
Qed.

Local Lemma sub_diagonal_seed rho X B p :
  sub rho (diagonal_square_seed X B p) =
  diagonal_square_seed (sub rho X) (sub rho B) (sub rho p).
Proof.
  unfold diagonal_square_seed. now rewrite subst_reflT, subst_thenm, subst_identity.
Qed.

Local Opaque thenm postc glue pull_sg cone_beta.
Local Ltac restricted_leg_action :=
  unfold diagonal_restricted_first, diagonal_restricted_second, DiagonalRestrictedLegs.path, DiagonalRetractionPasting.path,
    DiagonalRetractionPasting.chain, DiagonalRestrictedLegs.move,
    DiagonalRestrictedLegs.chain, DiagonalRestrictedLegs.post, DiagonalRetractionPasting.post,
    DiagonalRestrictedLegs.a0, DiagonalRestrictedLegs.b0, DiagonalRestrictedLegs.a1,
    DiagonalRestrictedLegs.b1, DiagonalRestrictedLegs.m, DiagonalRestrictedLegs.wa,
    DiagonalRestrictedLegs.wb, DiagonalRestrictedLegs.u, DiagonalRestrictedLegs.da, DiagonalRestrictedLegs.db,
    DiagonalRestrictedLegs.da_beta, DiagonalRestrictedLegs.db_beta, DiagonalRestrictedLegs.seed,
    DiagonalRestrictedLegs.ix, DiagonalRestrictedLegs.d,
    DiagonalRestrictedLegs.D, DiagonalRestrictedLegs.a, DiagonalRestrictedLegs.b, DiagonalRestrictedLegs.P;
  cbv zeta;
  rewrite !sub_chain, !post_equation_substitution, !subst_wh, !subst_assoc3, !subst_unit_r;
  rewrite !subst_thenm, !diagonal_substitution;
  rewrite !pull_cone_beta_substitution by (cbn; lia);
  cbn [sub_args map];
  try rewrite !sub_diagonal_seed; try rewrite !subst_identity; rewrite !subst_pull_part;
  reflexivity.

Lemma diagonal_restricted_first_substitution rho X B p W c k z :
  sub rho (diagonal_restricted_first X B p W c k z) =
  diagonal_restricted_first (sub rho X) (sub rho B) (sub rho p)
    (sub rho W) (sub rho c) (sub rho k) (sub rho z).
Proof. restricted_leg_action. Qed.

Lemma diagonal_restricted_second_substitution rho X B p W c k z :
  sub rho (diagonal_restricted_second X B p W c k z) =
  diagonal_restricted_second (sub rho X) (sub rho B) (sub rho p)
    (sub rho W) (sub rho c) (sub rho k) (sub rho z).
Proof. restricted_leg_action. Qed.
