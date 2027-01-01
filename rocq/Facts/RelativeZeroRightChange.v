(* Two comparisons of the lower field determine the right change once the left changes agree. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import EqualityEndpointTransportCoherentRight EqualityPathTransport
  RelativeZeroFieldTransport RelativeZeroProjectionBeta RelativeZeroTransportNormalization ResultTypeFormation.

Section Recover.
Context (W X B p a b z0 z field final lambda mu c d left_agreement : tm).
Local Definition T := RelativeZeroTransportNormalization.T W X B p a b.
Local Definition A := eqm W X a b.
Local Definition first := normalized_projection true W X B p a b.
Local Definition second := normalized_projection false W X B p a b.
Local Definition Field := relative_zero_field_type W X B p a b.
Local Definition actual q := relative_zero_field_transport W X B p a b z0 z q field.
Local Definition normal q := normalized_field_transport W X B p a b z0 field z q.
Local Definition normalizes q := relative_zero_transport_normalization W X B p a b z0 field z q.
Local Definition induced q := normalized_leg_change W X B p a b z0 true z q.
Local Definition induced_other q := normalized_leg_change W X B p a b z0 false z q.
Local Definition compare_actual :=
  equality_path_rebase false 1 (Field z) (actual lambda) final (actual mu) c d.
Local Definition compare_to_normal :=
  equality_path_rebase true 1 (Field z) (actual lambda) (actual mu) (normal mu) compare_actual (normalizes mu).
Local Definition normal_first_to_normal_second :=
  equality_path_rebase true 1 (Field z) (normal lambda) (actual lambda) (normal mu)
    (equality_path_rebase false 1 (Field z) (normal lambda) (normal lambda) (actual lambda)
      (reflT (Field z) (normal lambda)) (normalizes lambda))
    compare_to_normal.
Definition relative_zero_recovers_right :=
  equality_endpoint_transport_coherent_right 1 (mapT W X) a b (first z0) (second z0) (first z) (second z) field
    (induced lambda) (induced mu) (induced_other lambda) (induced_other mu)
    left_agreement normal_first_to_normal_second.

Definition relative_zero_right_change_comparison_type right :=
  eqT (cell Eq 1 (Field z) (normal lambda) (normal mu))
    (equality_endpoint_transport_comparison 1 (mapT W X) a b (first z0) (second z0) (first z) (second z) field
      (induced lambda) (induced mu) (induced_other lambda) (induced_other mu)
      left_agreement right)
    normal_first_to_normal_second.

Theorem relative_zero_recovers_right_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) ->
  derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma B star) ->
  derivable Sigma (j_tm Gamma p (mapT X B)) ->
  derivable Sigma (j_tm Gamma a (mapT W X)) ->
  derivable Sigma (j_tm Gamma b (mapT W X)) ->
  derivable Sigma (j_tm Gamma z0 T) ->
  derivable Sigma (j_tm Gamma z T) ->
  derivable Sigma (j_tm Gamma field (Field z0)) ->
  derivable Sigma (j_tm Gamma final (Field z)) ->
  derivable Sigma (j_tm Gamma lambda (eqT T z0 z)) ->
  derivable Sigma (j_tm Gamma mu (eqT T z0 z)) ->
  derivable Sigma (j_tm Gamma c (eqT (Field z) (actual lambda) final)) ->
  derivable Sigma (j_tm Gamma d (eqT (Field z) (actual mu) final)) ->
  derivable Sigma (j_tm Gamma left_agreement (eqT (cell Eq 1 A (first z) (first z0)) (induced lambda) (induced mu))) ->
  derivable Sigma (j_tm Gamma relative_zero_recovers_right
    (eqT (cell Eq 1 A (second z) (second z0)) (induced_other lambda) (induced_other mu))) /\
  exists agreement, derivable Sigma (j_tm Gamma agreement (relative_zero_right_change_comparison_type relative_zero_recovers_right)).
Proof.
  intros checked W_type X_type B_type p_type a_type b_type z0_type z_type field_type final_type
    lambda_type mu_type c_type d_type agreement_type.
  assert (projected_type : forall which q, derivable Sigma (j_tm Gamma q T) ->
    derivable Sigma (j_tm Gamma (normalized_projection which W X B p a b q) A)).
  { intros. now apply RelativeZeroProjectionBeta.normalized_projection_typed. }
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked (projected_type true z z_type))) as A_type.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked final_type)) as Field_type.
  assert (Field_gap : derivable Sigma (j_side (s_gap Eq 1 (Field z))))
    by (eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]).
  assert (changes_type : forall which q, derivable Sigma (j_tm Gamma q (eqT T z0 z)) ->
    derivable Sigma (j_tm Gamma (normalized_leg_change W X B p a b z0 which z q)
      (cell Eq 1 A (normalized_projection which W X B p a b z) (normalized_projection which W X B p a b z0)))).
  { intros which q q_type.
    exact (Logic.proj1 (normalized_leg_change_with_beta W X B p a b z0 Sigma Gamma which z q
      checked W_type X_type B_type p_type a_type b_type z0_type z_type q_type)). }
  assert (actual_type : forall q, derivable Sigma (j_tm Gamma q (eqT T z0 z)) ->
    derivable Sigma (j_tm Gamma (actual q) (Field z))).
  { intros. now apply relative_zero_field_transport_typed. }
  assert (normal_type : forall q, derivable Sigma (j_tm Gamma q (eqT T z0 z)) ->
    derivable Sigma (j_tm Gamma (normal q) (Field z))).
  { intros. now apply normalized_field_transport_typed. }
  assert (normalizes_type : forall q, derivable Sigma (j_tm Gamma q (eqT T z0 z)) ->
    derivable Sigma (j_tm Gamma (normalizes q) (cell Eq 1 (Field z) (actual q) (normal q)))).
  { intros. now apply relative_zero_transport_normalization_typed. }
  pose proof (formed_higher_reflexivity_typed _ _ _ _ _ _ _ Field_type (normal_type _ lambda_type)) as identity.
  pose proof (equality_path_rebase_typed Sigma Gamma false 1 (Field z) (actual lambda) final (actual mu) c d
    checked Field_type Field_gap (actual_type _ lambda_type) final_type (actual_type _ mu_type) c_type d_type) as actual_eq.
  pose proof (equality_path_rebase_typed Sigma Gamma true 1 (Field z) (actual lambda) (actual mu) (normal mu)
    compare_actual (normalizes mu) checked Field_type Field_gap
    (actual_type _ lambda_type) (actual_type _ mu_type) (normal_type _ mu_type) actual_eq
    (normalizes_type _ mu_type)) as step.
  pose proof (equality_path_rebase_typed Sigma Gamma false 1 (Field z) (normal lambda) (normal lambda) (actual lambda)
    (reflT (Field z) (normal lambda)) (normalizes lambda)
    checked Field_type Field_gap (normal_type _ lambda_type) (normal_type _ lambda_type) (actual_type _ lambda_type)
    identity (normalizes_type _ lambda_type)) as rev_normalizes.
  pose proof (equality_path_rebase_typed Sigma Gamma true 1 (Field z) (normal lambda) (actual lambda) (normal mu)
    _ compare_to_normal checked Field_type Field_gap (normal_type _ lambda_type) (actual_type _ lambda_type)
    (normal_type _ mu_type) rev_normalizes step) as normal_eq.
  exact (equality_endpoint_transport_coherent_right_typed 1 (mapT W X) a b (first z0) (second z0) (first z) (second z) field
    (induced lambda) (induced mu) (induced_other lambda) (induced_other mu) left_agreement normal_first_to_normal_second
    Sigma Gamma checked A_type (projected_type true z0 z0_type) (projected_type false z0 z0_type)
    (projected_type true z z_type) (projected_type false z z_type) field_type
    (changes_type true _ lambda_type) (changes_type true _ mu_type)
    (changes_type false _ lambda_type) (changes_type false _ mu_type) agreement_type normal_eq).
Qed.
End Recover.
