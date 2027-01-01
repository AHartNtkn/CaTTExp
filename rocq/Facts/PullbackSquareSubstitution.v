(* Ambient substitution for the checked comparison of a projected pullback square. *)
From Stdlib Require Import Lia.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import
  ConePartsSubstitution ConeSubstitution DiagonalPathSubstitution NamedTermSubstitution
  PasteSubstitution PullConeSubstitution PullbackSquareComponent PullbackSquareNaturality
  PullbackSquarePasting PullbackSquarePastingLaws PullbackSquareProjectionCompatibility
  SelfPullDataSubstitution SourceSubstitution.
Import ListNotations.
Local Opaque thenm postc glue pull_sg cone_beta.

Local Lemma sub_pull_lift rho E S B p q args i :
  sub rho (lft (pull_sg E S B p q) args i) =
  lft (pull_sg (sub rho E) (sub rho S) (sub rho B) (sub rho p) (sub rho q)) (sub_args rho args) i.
Proof.
  change (lft (sub_sg rho (pull_sg E S B p q)) (sub_args rho args) i =
    lft (pull_sg (sub rho E) (sub rho S) (sub rho B) (sub rho p) (sub rho q)) (sub_args rho args) i).
  now rewrite subst_pull_sg.
Qed.

Local Lemma sub_square_carried rho E S B p q W a b z k h j :
  sub rho (pullback_morphism_square_carried E S B p q W a b z k h j) =
  pullback_morphism_square_carried (sub rho E) (sub rho S) (sub rho B)
    (sub rho p) (sub rho q) (sub rho W) (sub rho a) (sub rho b) (sub rho z)
    (sub rho k) (sub rho h) (sub rho j).
Proof.
  unfold pullback_morphism_square_carried, PullbackSquareComponent.P, PullbackSquareComponent.args,
    PullbackSquareComponent.U, PullbackSquareComponent.a, PullbackSquareComponent.b.
  pose proof (pull_part_at_substitution rho E S B p q [z;b;a;W] 3 eq_refl ltac:(lia)) as part.
  rewrite (carried_substitution _ _ _ part).
  cbn [sub_args map]. now rewrite !subst_pull_part.
Qed.

Lemma pullback_restricted_square_substitution rho E S B p q W a b z :
  sub rho (pullback_restricted_square E S B p q W a b z) =
  pullback_restricted_square (sub rho E) (sub rho S) (sub rho B)
    (sub rho p) (sub rho q) (sub rho W) (sub rho a) (sub rho b) (sub rho z).
Proof.
  unfold pullback_restricted_square. rewrite subst_glue, subst_hm. cbn [sub_args map].
  unfold PullbackSquarePasting.pasted, PullbackSquarePasting.carried, pullback_square_carried,
    PullbackSquarePasting.restricted, PullbackSquarePasting.A, PullbackSquarePasting.B.
  rewrite PullbackSquareNaturality.paste_substitution, PullbackSquareNaturality.naturality_substitution,
    sub_square_carried, !subst_wh.
  unfold PullbackSquarePasting.left, PullbackSquarePasting.right, PullbackSquarePasting.k,
    PullbackSquarePasting.i, PullbackSquarePasting.j, PullbackSquarePasting.U, PullbackSquarePasting.a,
    PullbackSquarePasting.b, PullbackSquarePasting.P, PullbackSquarePasting.args,
    PullbackSquareComponent.k, PullbackSquareComponent.i, PullbackSquareComponent.j,
    PullbackSquareComponent.P, PullbackSquareComponent.args.
  rewrite !subst_thenm, !subst_pull_part, !sub_pull_lift. reflexivity.
Qed.

Lemma pullback_square_projection_compatibility_substitution rho E S B p q W a b z :
  sub rho (pullback_square_projection_compatibility E S B p q W a b z) =
  pullback_square_projection_compatibility (sub rho E) (sub rho S) (sub rho B)
    (sub rho p) (sub rho q) (sub rho W) (sub rho a) (sub rho b) (sub rho z).
Proof.
  unfold pullback_square_projection_compatibility, pasted_square_cancellation.
  rewrite subst_gencoh. cbn [sub_args map].
  rewrite pullback_restricted_square_substitution.
  unfold PullbackSquareProjectionCompatibility.left_paste, PullbackSquareProjectionCompatibility.right_paste,
    PullbackSquareProjectionCompatibility.left_comparison, PullbackSquareProjectionCompatibility.right_comparison.
  rewrite !subst_Lc.
  unfold pasted_pullback_leg_comparison.
  rewrite !subst_gencoh. cbn [sub_args map].
  unfold PullbackSquareProjectionCompatibility.post_E, PullbackSquareProjectionCompatibility.post_S.
  rewrite !DiagonalPathSubstitution.post_equation_substitution.
  unfold PullbackSquareProjectionCompatibility.left, PullbackSquareProjectionCompatibility.right,
    PullbackSquareProjectionCompatibility.L, PullbackSquareProjectionCompatibility.R,
    PullbackSquareProjectionCompatibility.left_given, PullbackSquareProjectionCompatibility.right_given,
    PullbackSquareProjectionCompatibility.assoc_E, PullbackSquareProjectionCompatibility.assoc_S,
    PullbackSquareProjectionCompatibility.restricted, PullbackSquareProjectionCompatibility.map_E,
    PullbackSquareProjectionCompatibility.map_S, PullbackSquareProjectionCompatibility.u_X,
    PullbackSquareProjectionCompatibility.v_X, PullbackSquareProjectionCompatibility.beta_E,
    PullbackSquareProjectionCompatibility.beta_S, PullbackSquareProjectionCompatibility.args_E,
    PullbackSquareProjectionCompatibility.args_S, PullbackSquareProjectionCompatibility.part_E,
    PullbackSquareProjectionCompatibility.part_S, PullbackSquareProjectionCompatibility.k,
    PullbackSquareProjectionCompatibility.h, PullbackSquareProjectionCompatibility.j,
    PullbackSquareProjectionCompatibility.U, PullbackSquareProjectionCompatibility.u,
    PullbackSquareProjectionCompatibility.v, PullbackSquareProjectionCompatibility.P,
    PullbackSquareProjectionCompatibility.args.
  pose proof (pull_part_at_substitution rho E S B p q [z;b;a;W] 1 eq_refl ltac:(lia)) as first.
  pose proof (pull_part_at_substitution rho E S B p q [z;b;a;W] 2 eq_refl ltac:(lia)) as second.
  rewrite !(carried_substitution _ _ _ first), !(carried_substitution _ _ _ second),
    !(drop_substitution _ _ _ first), !(drop_substitution _ _ _ second).
  rewrite !subst_wh, !subst_assoc3, !subst_thenm.
  rewrite !pull_cone_beta_substitution by (cbn;lia).
  cbn [sub_args map]. now rewrite !subst_pull_part, !sub_pull_lift.
Qed.
