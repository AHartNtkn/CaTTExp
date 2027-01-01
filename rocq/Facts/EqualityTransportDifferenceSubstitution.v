(* Literal action on the computation cells for right division. *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ConeSubstitution EqualityActionComputation EqualityPathTransport
  EqualityTransportDifference NamedTermSubstitution RenamingSyntax SourceSubstitution StructureSourceSubstitution Substitution SubstitutionContractions.
Import ListNotations.

Lemma equality_point_transport_beta_substitution rho left g A u C base :
  sub rho (equality_point_transport_beta left g A u C base) =
  equality_point_transport_beta left g (sub_ty rho A) (sub rho u) (sub_ty (up_sub 1 rho) C) (sub rho base).
Proof.
  unfold equality_point_transport_beta.
  rewrite SubstitutionContractions.substitute_conb_syntax.
  change (conb (ordinary_motive (ePt left g (sub_ty rho A) (sub rho u)))
    (sub_ty (up_sub 2 rho) (wk_ty 1 C)) (sub rho base) =
    conb (ordinary_motive (ePt left g (sub_ty rho A) (sub rho u)))
    (wk_ty 1 (sub_ty (up_sub 1 rho) C)) (sub rho base)).
  rewrite (sub_ty_ext (wk_ty 1 C) (up_sub 2 rho) (up_sub 1 (up_sub 1 rho)))
    by (intro n; symmetry; apply up_sub_nested).
  now rewrite subst_wk_ty.
Qed.

Lemma equality_path_rebase_same_substitution rho g A u v h :
  sub rho (equality_path_rebase_same g A u v h) =
  equality_path_rebase_same g (sub_ty rho A) (sub rho u) (sub rho v) (sub rho h).
Proof.
  unfold equality_path_rebase_same, EqualityPathTransport.rebased_motive, EqualityPathTransport.same_path_beta.
  rewrite SubstitutionContractions.substitute_con_syntax.
  cbn [motive_tel tel_size sub_args map sub_motive sub_tel tr_motive tr_tel].
  rewrite subst_eqT, !equality_path_rebase_substitution, !subst_wk_ty, !sub_wk_ambient.
  rewrite equality_point_transport_beta_substitution, eq_point_type_substitution.
  unfold EqualityPathTransport.identity_path.
  now rewrite ConeSubstitution.refl_hom_substitution, subst_inverse_hom.
Qed.

Lemma equality_path_difference_congruence_substitution rho g A u v w k r s b :
  sub rho (equality_path_difference_congruence g A u v w k r s b) =
  equality_path_difference_congruence g (sub_ty rho A) (sub rho u) (sub rho v) (sub rho w)
    (sub rho k) (sub rho r) (sub rho s) (sub rho b).
Proof.
  unfold equality_path_difference_congruence, EqualityTransportDifference.action.
  rewrite constant_result_congruence_substitution, equality_path_rebase_substitution.
  now rewrite subst_wk_ty, !sub_wk_ambient.
Qed.

Lemma equality_transport_difference_substitution rho g A v w r u h :
  sub rho (equality_transport_difference g A v w r u h) =
  equality_transport_difference g (sub_ty rho A) (sub rho v) (sub rho w) (sub rho r) (sub rho u) (sub rho h).
Proof.
  unfold equality_transport_difference, EqualityTransportDifference.readback_motive,
    EqualityTransportDifference.center_result, EqualityTransportDifference.shifted,
    EqualityTransportDifference.center_action, EqualityTransportDifference.center_beta,
    EqualityTransportDifference.center, EqualityTransportDifference.left_family, EqualityTransportDifference.family.
  rewrite SubstitutionContractions.substitute_con_syntax.
  cbn [motive_tel tel_size sub_args map sub_motive sub_tel tr_motive tr_tel].
  rewrite subst_eqT, !equality_path_rebase_substitution, !equality_point_transport_substitution,
    !equality_path_difference_congruence_substitution, !equality_point_transport_beta_substitution,
    !equality_point_transport_substitution, !eq_point_type_substitution,
    !equality_path_rebase_same_substitution, !subst_wk_ty, !sub_wk_ambient.
  unfold EqualityTransportDifference.edge, EqualityTransportDifference.loop.
  rewrite !ConeSubstitution.refl_hom_substitution, !subst_inverse_hom.
  assert (cell_action : sub_ty (up_sub 2 rho) (cell Eq g (wk_ty 2 A) (var 1) (wk 2 v)) =
    cell Eq g (sub_ty (up_sub 2 rho) (wk_ty 2 A)) (var 1) (sub (up_sub 2 rho) (wk 2 v))) by reflexivity.
  now rewrite cell_action, subst_wk_ty, sub_wk_ambient.
Qed.
