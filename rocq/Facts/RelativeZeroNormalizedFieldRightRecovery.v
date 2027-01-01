(* Exact first-field and left-leg actions determine the right-leg action. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import EndpointTransportComparisonReflection EqualityPathTransport
  Presupposition RelativeOneObservationCongruence RelativeZeroFieldActionNormalization RelativeZeroFieldTransport
  RelativeZeroNormalizedFieldAction RelativeZeroNormalizedFieldActionElimination RelativeZeroProjectionBeta
  RelativeZeroTransportNormalization ResultTypeFormation.

Section Recover.
Context (W X B p a b z0 z field lambda mu delta other left_cap cap : tm).
Local Definition T := RelativeZeroFieldActionNormalization.T W X B p a b.
Local Definition A := RelativeZeroFieldActionNormalization.A W X B p a b z0 z.
Local Definition C1 := eqm W X a b.
Local Definition C := relative_zero_field_type W X B p a b z.
Local Definition norm := normalized_field_transport W X B p a b z0 field z.
Local Definition field_action := relative_zero_normalized_field_action W X B p a b z0 z field lambda mu.
Local Definition leg_action which := relative_one_leg_action W X B p a b z0 z which lambda mu.
Local Definition proj which t := normalized_projection which W X B p a b t.
Local Definition leg which := normalized_leg_change W X B p a b z0 which z.
Local Definition leg_type which := eqq W X a b (proj which z) (proj which z0).
Local Definition leg_path which := eqT (leg_type which) (leg which lambda) (leg which mu).
Local Definition span := eqT C (norm lambda) (norm mu).
Local Definition combined := RelativeZeroNormalizedFieldAction.compare W X B p a b z0 z field lambda mu.

Theorem relative_zero_normalized_field_right_recovery_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) ->
  derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma B star) ->
  derivable Sigma (j_tm Gamma p (mapT X B)) ->
  derivable Sigma (j_tm Gamma a (mapT W X)) ->
  derivable Sigma (j_tm Gamma b (mapT W X)) ->
  derivable Sigma (j_tm Gamma z0 T) ->
  derivable Sigma (j_tm Gamma z T) ->
  derivable Sigma (j_tm Gamma field (relative_zero_field_type W X B p a b z0)) ->
  derivable Sigma (j_tm Gamma lambda A) ->
  derivable Sigma (j_tm Gamma mu A) ->
  derivable Sigma (j_tm Gamma delta (eqT A lambda mu)) ->
  derivable Sigma (j_tm Gamma other (eqT A lambda mu)) ->
  derivable Sigma (j_tm Gamma left_cap (eqT (leg_path true) (leg_action true delta) (leg_action true other))) ->
  derivable Sigma (j_tm Gamma cap (eqT span (field_action delta) (field_action other))) ->
  exists right, derivable Sigma (j_tm Gamma right
    (eqT (leg_path false) (leg_action false delta) (leg_action false other))).
Proof.
  intros checked Wt Xt Bt pt at' bt z0t zt field_t lt mt dt ot left_t cap_t.
  destruct (normalized_field_action_agreement_inhabited W X B p a b z0 z field lambda Sigma Gamma mu delta
    checked Wt Xt Bt pt at' bt z0t zt field_t lt mt dt) as [d_comparison d_t].
  destruct (normalized_field_action_agreement_inhabited W X B p a b z0 z field lambda Sigma Gamma mu other
    checked Wt Xt Bt pt at' bt z0t zt field_t lt mt ot) as [o_comparison o_t].
  change (derivable Sigma (j_tm Gamma d_comparison
    (eqT span (field_action delta) (combined (leg_action true delta) (leg_action false delta))))) in d_t.
  change (derivable Sigma (j_tm Gamma o_comparison
    (eqT span (field_action other) (combined (leg_action true other) (leg_action false other))))) in o_t.
  pose proof (Logic.proj1 (relative_zero_normalized_field_action_typed W X B p a b z0 z field lambda mu Sigma Gamma delta
    checked Wt Xt Bt pt at' bt z0t zt field_t lt mt dt)) as delta_t.
  change (derivable Sigma (j_tm Gamma (field_action delta) span)) in delta_t.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked delta_t)) as span_type.
  assert (span_expansion : span = cell Eq 1 C (norm lambda) (norm mu)) by reflexivity.
  assert (span_shape : forall t u, eqT span t u = cell Eq 1 span t u).
  { intros. rewrite span_expansion in span_type |- *. exact (formed_higher_equality_type _ _ _ _ _ _ _ _ span_type). }
  assert (span_gap : derivable Sigma (j_side (s_gap Eq 1 span))).
  { rewrite span_expansion. eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]. }
  rewrite span_shape in d_t,o_t,cap_t.
  destruct (typed_cell_endpoints _ _ _ _ _ _ _ (Logic.proj2 (term_presupposition _ _ _ _ checked d_t))) as [fd cd].
  destruct (typed_cell_endpoints _ _ _ _ _ _ _ (Logic.proj2 (term_presupposition _ _ _ _ checked o_t))) as [fo co].
  pose proof (equality_path_rebase_typed Sigma Gamma false 1 span (combined (leg_action true delta)
    (leg_action false delta)) _ (field_action delta) (reflT span _) d_comparison
    checked span_type span_gap cd cd fd
    ltac:(rewrite <- span_shape; exact (formed_higher_reflexivity_typed _ _ _ _ _ _ _ span_type cd)) d_t) as back.
  pose proof (equality_path_rebase_typed Sigma Gamma true 1 span (field_action delta) (field_action other)
    (combined (leg_action true other) (leg_action false other)) cap o_comparison
    checked span_type span_gap fd fo co cap_t o_t) as fwd.
  pose proof (equality_path_rebase_typed Sigma Gamma true 1 span _ (field_action delta) _ _ _
    checked span_type span_gap cd fd co back fwd) as aligned.
  rewrite <- span_shape in aligned.
  pose proof (fun which t tt => Logic.proj1 (relative_one_leg_action_typed W X B p a b z0 z Sigma Gamma which
    lambda mu t checked Wt Xt Bt pt at' bt z0t zt lt mt tt)) as legs_t.
  pose proof (legs_t true delta dt) as l1.
  pose proof (legs_t true other ot) as l2.
  pose proof (legs_t false delta dt) as r1.
  pose proof (legs_t false other ot) as r2.
  destruct (typed_cell_endpoints _ _ _ _ _ _ _ (Logic.proj2 (term_presupposition _ _ _ _ checked l1))) as [lmt lnt].
  destruct (typed_cell_endpoints _ _ _ _ _ _ _ (Logic.proj2 (term_presupposition _ _ _ _ checked r1))) as [rmt rnt].
  change (derivable Sigma (j_tm Gamma (leg_action true delta)
    (cell Eq 1 (leg_type true) (leg true lambda) (leg true mu)))) in l1.
  change (derivable Sigma (j_tm Gamma (leg_action true other)
    (cell Eq 1 (leg_type true) (leg true lambda) (leg true mu)))) in l2.
  change (derivable Sigma (j_tm Gamma (leg_action false delta)
    (cell Eq 1 (leg_type false) (leg false lambda) (leg false mu)))) in r1.
  change (derivable Sigma (j_tm Gamma (leg_action false other)
    (cell Eq 1 (leg_type false) (leg false lambda) (leg false mu)))) in r2.
  pose proof (fun which t tt => RelativeZeroProjectionBeta.normalized_projection_typed Sigma Gamma which W X B p a b t
    checked Wt Xt Bt pt at' bt tt) as proj_type.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked (proj_type true z0 z0t))) as C1t.
  eexists. exact (endpoint_transport_comparison_reflect_right_typed 1 (mapT W X) a b
    (proj true z0) (proj false z0) (proj true z) (proj false z) field
    (leg true lambda) (leg true mu) (leg false lambda) (leg false mu)
    (leg_action true delta) (leg_action true other) (leg_action false delta) (leg_action false other) left_cap _ Sigma Gamma
    checked C1t (proj_type true z0 z0t) (proj_type false z0 z0t) (proj_type true z zt) (proj_type false z zt)
    field_t lmt lnt rmt rnt l1 l2 r1 r2 left_t aligned).
Qed.
End Recover.
