(* Literal substitution of the chosen beta for the native over transport. *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ConeSubstitution DependentEqualityFields DiagonalPathSubstitution
  EqualityPathTransport EqualityTransportDifferenceSubstitution PasteSubstitution PullbackFormation RelativeZeroBaseComparison RelativeZeroFieldTransport
  RelativeZeroNativeCenter RelativeZeroOverSubstitution RelativeZeroOverTransport SubstitutionContractions.
Import ListNotations.
Local Opaque thenm postc glue pull_sg cone_beta.

Lemma relative_zero_transport_with_center_beta_substitution rho W X B p a b z' e0 branch :
  sub rho (relative_zero_transport_with_center_beta W X B p a b z' e0 branch) =
  relative_zero_transport_with_center_beta (sub rho W) (sub rho X) (sub rho B) (sub rho p)
    (sub rho a) (sub rho b) (sub rho z') (sub rho e0) (sub rho branch).
Proof.
  unfold relative_zero_transport_with_center_beta.
  rewrite SubstitutionContractions.substitute_conb_syntax.
  change (sub_motive rho (ordinary_motive (ePt true 1 (RelativeZeroOverTransport.A W X B p a b) z'))) with
    (ordinary_motive (ePt true 1 (sub_ty rho (RelativeZeroOverTransport.A W X B p a b)) (sub rho z'))).
  cbn [motive_tel tel_size].
  rewrite DependentEqualityFields.instantiate_type_action.
  cbn [length sub_args map].
  now rewrite RelativeZeroOverTransport.base_action, RelativeZeroOverTransport.second_action,
    RelativeZeroOverTransport.chosen_action.
Qed.

Section Components.
Context (rho : nat -> tm) (W X B p a b z e r : tm).
Local Abbreviation W' := (sub rho W).
Local Abbreviation X' := (sub rho X).
Local Abbreviation B' := (sub rho B).
Local Abbreviation p' := (sub rho p).
Local Abbreviation a' := (sub rho a).
Local Abbreviation b' := (sub rho b).
Local Abbreviation z' := (sub rho z).
Local Abbreviation e' := (sub rho e).
Local Abbreviation r' := (sub rho r).


Local Lemma first_path_action :
  sub rho (RelativeZeroNativeCenter.first_path W X B p a b z) = RelativeZeroNativeCenter.first_path W' X' B' p' a' b' z'.
Proof. exact (RelativeZeroFieldTransport.relative_zero_path_substitution rho W X B p a b z true). Qed.
Local Lemma second_path_action :
  sub rho (RelativeZeroNativeCenter.second_path W X B p a b z) = RelativeZeroNativeCenter.second_path W' X' B' p' a' b' z'.
Proof. exact (RelativeZeroFieldTransport.relative_zero_path_substitution rho W X B p a b z false). Qed.
Local Lemma ambient_action :
  sub_ty rho (RelativeZeroNativeCenter.A W X B p a b) = RelativeZeroNativeCenter.A W' X' B' p' a' b'.
Proof.
  unfold RelativeZeroNativeCenter.A,RelativeZeroNativeCenter.D,RelativeZeroNativeCenter.d. now rewrite subst_eqm, !subst_thenm, !diagonal_substitution, !pull_substitution.
Qed.
Local Lemma posted_type_action :
  sub_ty rho (RelativeZeroNativeCenter.K W X B p a b z) = RelativeZeroNativeCenter.K W' X' B' p' a' b' z'.
Proof.
  unfold RelativeZeroNativeCenter.K.
  now rewrite subst_eqq, !subst_thenm, !RelativeZeroNativeCenter.sub_post_path, first_path_action, second_path_action.
Qed.
Local Lemma start_action :
  sub rho (RelativeZeroNativeCenter.first0 W X B p a b z e) = RelativeZeroNativeCenter.first0 W' X' B' p' a' b' z' e'.
Proof.
  unfold RelativeZeroNativeCenter.first0. now rewrite relative_zero_field_transport_substitution, subst_reflT, ambient_action.
Qed.
Local Lemma image_action t :
  sub rho (term (RelativeZeroNativeCenter.post W X B p a b z t)) = term (RelativeZeroNativeCenter.post W' X' B' p' a' b' z' (sub rho t)).
Proof.
  unfold RelativeZeroNativeCenter.post. now rewrite RelativeZeroNativeCenter.sub_post_square, first_path_action, second_path_action.
Qed.
Local Lemma in_base_action :
  sub rho (RelativeZeroNativeCenter.in_base W X B p a b z e) = RelativeZeroNativeCenter.in_base W' X' B' p' a' b' z' e'.
Proof.
  unfold RelativeZeroNativeCenter.in_base, RelativeZeroNativeCenter.beta.
  now rewrite RelativeZeroNativeCenter.sub_post_cube, first_path_action, second_path_action, start_action, relative_zero_transport_beta_substitution.
Qed.
Local Lemma second_action :
  sub rho (RelativeZeroNativeCenter.center_second W X B p a b z e r) = RelativeZeroNativeCenter.center_second W' X' B' p' a' b' z' e' r'.
Proof.
  unfold RelativeZeroNativeCenter.center_second. now rewrite relative_zero_transport_with_center_substitution,
    relative_zero_native_center_substitution, subst_reflT, ambient_action.
Qed.

Lemma relative_zero_native_center_comparison_substitution :
  sub rho (relative_zero_native_center_comparison W X B p a b z e r) =
  relative_zero_native_center_comparison W' X' B' p' a' b' z' e' r'.
Proof.
  unfold relative_zero_native_center_comparison, RelativeZeroNativeCenter.forward, RelativeZeroNativeCenter.rebase_beta, RelativeZeroNativeCenter.readback_beta,
    RelativeZeroNativeCenter.compared_base, RelativeZeroNativeCenter.center_difference, RelativeZeroNativeCenter.center_second_beta, RelativeZeroNativeCenter.span, RelativeZeroNativeCenter.first_image, RelativeZeroNativeCenter.original_image, RelativeZeroNativeCenter.base.
  rewrite !equality_path_rebase_substitution, !equality_transport_difference_substitution,
    !equality_path_difference_congruence_substitution, relative_zero_transport_with_center_beta_substitution,
    !relative_zero_native_center_substitution, subst_reflT.
  rewrite !subst_eqT, !posted_type_action, !in_base_action, !image_action, !start_action.
  now rewrite !second_action, !relative_zero_base_comparison_substitution.
Qed.
End Components.
