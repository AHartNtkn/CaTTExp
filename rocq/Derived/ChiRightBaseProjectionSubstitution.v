(* Substitute the right base projection and its pointwise comparison. *)
From Stdlib Require Import Lia.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ConeSubstitution FibrationSubstitution LiftRenaming
  PasteSubstitution PullbackLiftTotalArrow SelfPullDataSubstitution SourceSubstitution UnaryArrowTransport.
From CaTTExp.Derived Require Import ChiRightBaseCoordinate ChiRightRestrictionNaturality LastMapNaturalitySubstitution.
Import ListNotations.

Lemma right_base_cone_substitution rho v s E X p T a W h z k :
  sub rho (right_base_cone v s E X p T a W h z k) =
  right_base_cone v s (sub rho E) (sub rho X) (sub rho p) (sub rho T) (sub rho a)
    (sub rho W) (sub rho h) (sub rho z) (sub rho k).
Proof.
  unfold right_base_cone, right_base_arrow. cbv zeta.
  cbn [sub tr_tm sub_args map].
  rewrite lsg_substitution, !subst_thenm.
  destruct v; cbn [PullbackLiftTotalArrow.move_lift_leg];
    rewrite move_unary_arrow_substitution, reverse_map_equality_substitution,
      subst_reflT, subst_assoc3, !subst_thenm; reflexivity.
Qed.

Lemma right_base_projection_substitution rho v s E X p T u a ell :
  sub rho (right_base_projection v s E X p T u a ell) =
  right_base_projection v s (sub rho E) (sub rho X) (sub rho p) (sub rho T)
    (sub rho u) (sub rho a) (sub rho ell).
Proof.
  unfold right_base_projection.
  rewrite right_base_cone_substitution.
  change (sub rho (gen (Rsg v s E X p T u a ell) 0)) with (gen (sub_sg rho (Rsg v s E X p T u a ell)) 0).
  change (sub rho (gen (Rsg v s E X p T u a ell) 1)) with (gen (sub_sg rho (Rsg v s E X p T u a ell)) 1).
  change (sub rho (gen (Rsg v s E X p T u a ell) 2)) with (gen (sub_sg rho (Rsg v s E X p T u a ell)) 2).
  change (sub rho (gen (Rsg v s E X p T u a ell) 4)) with (gen (sub_sg rho (Rsg v s E X p T u a ell)) 4).
  now rewrite rsg_substitution.
Qed.

Lemma right_base_cone_naturality_substitution rho v s E X p T u a ell W h z m k r :
  sub rho (right_base_cone_naturality v s E X p T u a ell W h z m k r) =
  right_base_cone_naturality v s (sub rho E) (sub rho X) (sub rho p) (sub rho T) (sub rho u)
    (sub rho a) (sub rho ell) (sub rho W) (sub rho h) (sub rho z) (sub rho m) (sub rho k) (sub rho r).
Proof.
  destruct (ChiRightRestrictionNaturality.right_cone_widths v s E X p T u a ell) as [width _].
  unfold right_base_cone_naturality. cbv zeta.
  rewrite natural_last_map_substitution by (rewrite width; cbn; lia).
  rewrite LiftRenaming.gens_substitution, LiftRenaming.lifts_substitution.
  cbn [sub_args map].
  change (sub rho (gen (Lsg v s T X (thenm T E X a p)) 0)) with
    (gen (sub_sg rho (Lsg v s T X (thenm T E X a p))) 0).
  rewrite rsg_substitution, lsg_substitution, subst_thenm, width.
  unfold ChiRightBaseCoordinate.body.
  rewrite right_base_cone_substitution, !sub_wk_ambient.
  reflexivity.
Qed.
