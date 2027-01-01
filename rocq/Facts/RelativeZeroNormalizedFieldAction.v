(* The normalized first field acts by the exact two normalized leg actions. *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ConeSubstitution EndpointTransportComparisonReflexivity EqualityActionComputation
  ConstantResultComposition EqualityEndpointTransportCoherentRight EqualityPathTransport EqualityPointElimination EqualityTelescopeFormation PasteSubstitution
  Presupposition PullbackFormation RelativeOneObservationCongruence RelativeZeroBaseComparison
  RelativeZeroFieldActionNormalization RelativeZeroFieldTransport RelativeZeroProjectionBeta
  RelativeZeroTransportNormalization ResultTypeFormation SourceSubstitution.
Import ListNotations.
Local Opaque thenm postc glue pull_sg cone_beta.

Section Compatibility.
Context (W X B p a b z0 z field lambda : tm).
Local Definition T := RelativeZeroFieldActionNormalization.T W X B p a b.
Local Definition A := RelativeZeroFieldActionNormalization.A W X B p a b z0 z.
Local Definition C0 := mapT W X.
Local Definition C1 := eqm W X a b.
Local Definition C := relative_zero_field_type W X B p a b z.
Local Definition proj which t := normalized_projection which W X B p a b t.
Local Definition leg which := normalized_leg_change W X B p a b z0 which z.
Local Definition act which := relative_one_leg_action W X B p a b z0 z which lambda.
Local Definition normalized := normalized_field_transport W X B p a b z0 field z.
Local Definition field_action := relative_zero_normalized_field_action W X B p a b z0 z field lambda.
Local Definition compare mu lc rc :=
  equality_endpoint_transport_comparison 1 C0 a b (proj true z0) (proj false z0) (proj true z) (proj false z) field
    (leg true lambda) (leg true mu) (leg false lambda) (leg false mu) lc rc.
Definition normalized_field_action_agreement_type mu delta :=
  eqT (eqT C (normalized lambda) (normalized mu)) (field_action mu delta)
    (compare mu (act true mu delta) (act false mu delta)).
Local Definition id := reflT A lambda.

Context (Sigma : list opaque) (Gamma : list ty).
Hypothesis checked : definitions_ok Sigma.
Hypothesis Wt : derivable Sigma (j_tm Gamma W star).
Hypothesis Xt : derivable Sigma (j_tm Gamma X star).
Hypothesis Bt : derivable Sigma (j_tm Gamma B star).
Hypothesis pt : derivable Sigma (j_tm Gamma p (mapT X B)).
Hypothesis at' : derivable Sigma (j_tm Gamma a (mapT W X)).
Hypothesis bt : derivable Sigma (j_tm Gamma b (mapT W X)).
Hypothesis z0t : derivable Sigma (j_tm Gamma z0 T).
Hypothesis zt : derivable Sigma (j_tm Gamma z T).
Hypothesis field_t : derivable Sigma (j_tm Gamma field (relative_zero_field_type W X B p a b z0)).
Hypothesis lt : derivable Sigma (j_tm Gamma lambda A).

Local Lemma projection_t which t :
  derivable Sigma (j_tm Gamma t T) -> derivable Sigma (j_tm Gamma (proj which t) C1).
Proof.
  intro tt. exact (RelativeZeroProjectionBeta.normalized_projection_typed Sigma Gamma which W X B p a b t checked Wt Xt Bt pt at' bt tt).
Qed.

Local Lemma comparison_formed mu delta :
  derivable Sigma (j_tm Gamma mu A) ->
  derivable Sigma (j_tm Gamma delta (eqT A lambda mu)) ->
  derivable Sigma (j_tm Gamma (compare mu (act true mu delta) (act false mu delta))
    (eqT C (normalized lambda) (normalized mu))).
Proof.
  intros mt dt.
  pose proof (fun which => Logic.proj1 (relative_one_leg_action_typed W X B p a b z0 z Sigma Gamma which
    lambda mu delta checked Wt Xt Bt pt at' bt z0t zt lt mt dt)) as action_t.
  destruct (typed_cell_endpoints _ _ _ _ _ _ _
    (Logic.proj2 (term_presupposition _ _ _ _ checked (action_t true)))) as [ll lm].
  destruct (typed_cell_endpoints _ _ _ _ _ _ _
    (Logic.proj2 (term_presupposition _ _ _ _ checked (action_t false)))) as [rl rm].
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked (projection_t true z0 z0t))) as C1t.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked rl)) as right_type.
  pose proof (action_t false) as ra.
  rewrite (formed_higher_equality_type _ _ _ _ _ _ _ _ right_type) in ra.
  exact (equality_endpoint_transport_comparison_typed 1 C0 a b (proj true z0) (proj false z0) (proj true z)
    (proj false z) field (leg true lambda) (leg true mu) (leg false lambda) (leg false mu) (act true mu delta)
    Sigma Gamma (act false mu delta) checked C1t (projection_t true z0 z0t) (projection_t false z0 z0t)
    (projection_t true z zt) (projection_t false z zt) field_t ll lm rl rm (action_t true) ra).
Qed.

Theorem normalized_field_action_agreement_formed mu delta :
  derivable Sigma (j_tm Gamma mu A) ->
  derivable Sigma (j_tm Gamma delta (eqT A lambda mu)) ->
  derivable Sigma (j_ty Gamma (normalized_field_action_agreement_type mu delta)).
Proof.
  intros mt dt.
  pose proof (Logic.proj1 (relative_zero_normalized_field_action_typed W X B p a b z0 z field lambda mu Sigma Gamma delta
    checked Wt Xt Bt pt at' bt z0t zt field_t lt mt dt)) as ft.
  unfold normalized_field_action_agreement_type.
  apply equality_type_formation_at_last_gap.
  - exact (Logic.proj2 (term_presupposition _ _ _ _ checked ft)).
  - exact ft.
  - exact (comparison_formed mu delta mt dt).
Qed.

Theorem normalized_field_action_agreement_center_inhabited :
  exists center, derivable Sigma (j_tm Gamma center (normalized_field_action_agreement_type lambda id)).
Proof.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked lt)) as At.
  pose proof (formed_higher_reflexivity_typed _ _ _ _ _ _ _ At lt) as idt.
  fold id in idt.
  destruct (relative_zero_normalized_field_action_typed W X B p a b z0 z field lambda lambda Sigma Gamma id
    checked Wt Xt Bt pt at' bt z0t zt field_t lt lt idt) as [ft f_beta].
  pose proof (fun which => relative_one_leg_action_typed W X B p a b z0 z Sigma Gamma which
    lambda lambda id checked Wt Xt Bt pt at' bt z0t zt lt lt idt) as both.
  destruct (both true) as [l_action l_beta].
  destruct (both false) as [r_action r_beta].
  destruct (typed_cell_endpoints _ _ _ _ _ _ _
    (Logic.proj2 (term_presupposition _ _ _ _ checked l_action))) as [ll _].
  destruct (typed_cell_endpoints _ _ _ _ _ _ _
    (Logic.proj2 (term_presupposition _ _ _ _ checked r_action))) as [rr _].
  pose proof (projection_t true z0 z0t) as lu.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked lu)) as C1t.
  assert (C1_gap : derivable Sigma (j_side (s_gap Eq 1 C1)))
    by (eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]).
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked ll)) as L_type.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked rr)) as R_type.
  rewrite (formed_higher_equality_type _ _ _ _ _ _ _ _ L_type) in l_action.
  rewrite (formed_higher_equality_type _ _ _ _ _ _ _ _ R_type) in r_action.
  destruct (endpoint_transport_pair_identity_inhabited 1 C1 (proj true z0) (proj false z0) (proj true z)
    (proj false z) field (leg true lambda) (leg false lambda) (act true lambda id) (act false lambda id)
    _ _ Sigma Gamma checked C1t C1_gap lu (projection_t false z0 z0t) (projection_t true z zt)
    (projection_t false z zt) field_t ll rr l_action r_action l_beta r_beta) as [c ct].
  pose proof (comparison_formed lambda id lt idt) as move_t.
  set (path := eqT C (normalized lambda) (normalized lambda)).
  change (derivable Sigma (j_tm Gamma (field_action lambda id) path)) in ft.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked ft)) as span_t.
  assert (path_expansion : path = cell Eq 1 C (normalized lambda) (normalized lambda)).
  { reflexivity. }
  assert (span_shape : forall u v, eqT path u v = cell Eq 1 path u v).
  { intros u v. rewrite path_expansion in span_t |- *.
    exact (formed_higher_equality_type _ _ _ _ _ _ u v span_t). }
  assert (path_gap : derivable Sigma (j_side (s_gap Eq 1 path))).
  { rewrite path_expansion. eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]. }
  assert (ct' : derivable Sigma (j_tm Gamma c
    (eqT path (compare lambda (act true lambda id) (act false lambda id)) (reflT C (normalized lambda))))).
  { unfold compare. rewrite equality_endpoint_transport_comparison_expansion.
    rewrite path_expansion. exact ct. }
  change (derivable Sigma (j_tm Gamma
    (constant_result_congruence_beta 1 A C
      (RelativeZeroFieldActionNormalization.open_normalized W X B p a b z0 z field) lambda)
    (eqT path (field_action lambda id) (reflT C (normalized lambda))))) in f_beta.
  fold path in move_t.
  rewrite span_shape in f_beta, ct'.
  destruct (typed_cell_endpoints _ _ _ _ _ _ _ (Logic.proj2 (term_presupposition _ _ _ _ checked f_beta))) as [_ refl_t].
  assert (inhabited : exists center, derivable Sigma (j_tm Gamma center
    (cell Eq 1 path (field_action lambda id) (compare lambda (act true lambda id) (act false lambda id))))).
  { eexists. exact (equality_path_rebase_typed Sigma Gamma false 1 path _ _ _ _ c
      checked span_t path_gap ft refl_t move_t f_beta ct'). }
  unfold normalized_field_action_agreement_type. fold path. now rewrite span_shape.
Qed.
End Compatibility.
