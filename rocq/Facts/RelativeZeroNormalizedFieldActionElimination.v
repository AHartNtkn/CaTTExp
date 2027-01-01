(* Extend the reflexive normalized-field action comparison along a typed cube. *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ConeSubstitution EqualityActionComputation EqualityEndpointTransportCoherentRight EqualityPathTransport
  EqualityPointElimination EqualityTelescopeFormation PasteSubstitution Presupposition PullbackFormation
  RelativeOneObservationCongruence RelativeZeroFieldActionNormalization RelativeZeroFieldTransport
  RelativeZeroNormalizedFieldAction RelativeZeroProjectionBeta RelativeZeroTransportNormalization
  RenamingSound RenamingSyntax ResultTypeFormation SourceSubstitution SquareResultCongruence TypedRenaming.
Import ListNotations.
Local Opaque thenm postc glue pull_sg cone_beta.

Local Lemma normalized_field_action_substitution rho W X B p a b z0 z field lambda mu delta :
  sub rho (relative_zero_normalized_field_action W X B p a b z0 z field lambda mu delta) =
  relative_zero_normalized_field_action (sub rho W) (sub rho X) (sub rho B) (sub rho p)
    (sub rho a) (sub rho b) (sub rho z0) (sub rho z) (sub rho field) (sub rho lambda) (sub rho mu) (sub rho delta).
Proof.
  unfold relative_zero_normalized_field_action, RelativeZeroFieldActionNormalization.A,
    RelativeZeroFieldActionNormalization.D, RelativeZeroFieldActionNormalization.d,
    RelativeZeroFieldActionNormalization.C, RelativeZeroFieldActionNormalization.open_normalized.
  now rewrite constant_result_congruence_substitution, subst_eqq, !subst_thenm, !pull_substitution,
    !diagonal_substitution, relative_zero_field_type_substitution, normalized_field_transport_substitution,
    !sub_wk_ambient.
Qed.

Local Lemma normalized_field_action_agreement_type_substitution rho W X B p a b z0 z field lambda mu delta :
  sub_ty rho (normalized_field_action_agreement_type W X B p a b z0 z field lambda mu delta) =
  normalized_field_action_agreement_type (sub rho W) (sub rho X) (sub rho B) (sub rho p)
    (sub rho a) (sub rho b) (sub rho z0) (sub rho z) (sub rho field) (sub rho lambda) (sub rho mu) (sub rho delta).
Proof.
  unfold normalized_field_action_agreement_type, RelativeZeroNormalizedFieldAction.field_action,
    RelativeZeroNormalizedFieldAction.compare, RelativeZeroNormalizedFieldAction.act,
    RelativeZeroNormalizedFieldAction.normalized, RelativeZeroNormalizedFieldAction.C0,
    RelativeZeroNormalizedFieldAction.C, RelativeZeroNormalizedFieldAction.proj, RelativeZeroNormalizedFieldAction.leg.
  rewrite !subst_eqT, relative_zero_field_type_substitution, !normalized_field_transport_substitution,
    normalized_field_action_substitution, equality_endpoint_transport_comparison_substitution,
    !normalized_projection_substitution, !normalized_leg_change_substitution, !relative_one_leg_action_substitution.
  reflexivity.
Qed.

Section Eliminate.
Context (W X B p a b z0 z field lambda : tm).
Local Definition T := RelativeZeroFieldActionNormalization.T W X B p a b.
Local Definition A := RelativeZeroFieldActionNormalization.A W X B p a b z0 z.
Local Definition E := [eq_point_type true 1 A lambda; A].
Local Definition source := normalized_field_action_agreement_type W X B p a b z0 z field lambda.
Local Definition motive := normalized_field_action_agreement_type
  (wk 2 W) (wk 2 X) (wk 2 B) (wk 2 p) (wk 2 a) (wk 2 b) (wk 2 z0) (wk 2 z)
  (wk 2 field) (wk 2 lambda) (var 1) (var 0).
Local Definition result mu delta center :=
  con (ordinary_motive (ePt true 1 A lambda)) motive center [delta;mu].

Local Lemma motive_at mu delta : motive[^ [delta;mu]] = source mu delta.
Proof.
  unfold motive, source. rewrite normalized_field_action_agreement_type_substitution.
  now rewrite !(SourceSubstitution.subst_args_cancel_wk [delta;mu]).
Qed.

Local Lemma T_shift : wk_ty 2 T = RelativeZeroFieldActionNormalization.T
  (wk 2 W) (wk 2 X) (wk 2 B) (wk 2 p) (wk 2 a) (wk 2 b).
Proof.
  unfold T, RelativeZeroFieldActionNormalization.T, RelativeOneObservationCongruence.carrier, wk_ty.
  cbv zeta. now rewrite ren_ty_as_sub, subst_eqm, !subst_thenm, !diagonal_substitution, !pull_substitution,
    <- !wk_as_sub.
Qed.
Local Lemma A_shift : wk_ty 2 A = RelativeZeroFieldActionNormalization.A
  (wk 2 W) (wk 2 X) (wk 2 B) (wk 2 p) (wk 2 a) (wk 2 b) (wk 2 z0) (wk 2 z).
Proof.
  unfold A, RelativeZeroFieldActionNormalization.A, RelativeZeroFieldActionNormalization.D,
    RelativeZeroFieldActionNormalization.d, wk_ty.
  now rewrite ren_ty_as_sub, subst_eqq, !subst_thenm, !diagonal_substitution, !pull_substitution, <- !wk_as_sub.
Qed.

Theorem normalized_field_action_agreement_inhabited Sigma Gamma mu delta :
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
  exists path, derivable Sigma (j_tm Gamma path (source mu delta)).
Proof.
  intros checked Wt Xt Bt pt at' bt z0t zt field_t lt mt dt.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked lt)) as At.
  assert (gap : derivable Sigma (j_side (s_gap Eq 1 A)))
    by (eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]).
  destruct (equality_point_argument_action Sigma Gamma true 1 A lambda mu delta
    checked At lt gap mt dt) as [frame _].
  change (derivable Sigma (j_ctx (E ++ Gamma))) in frame.
  pose proof (fun t U typed => weaken_typed_term_aligned Sigma Gamma E t U checked frame typed) as shift.
  pose proof (shift _ _ z0t) as z0'.
  pose proof (shift _ _ zt) as z'.
  pose proof (shift _ _ lt) as l'.
  pose proof (shift _ _ field_t) as field'.
  pose proof (variable_derivable Sigma (E ++ Gamma) 1 A frame eq_refl) as m'.
  pose proof (variable_derivable Sigma (E ++ Gamma) 0 (eq_point_type true 1 A lambda) frame eq_refl) as d'.
  cbn [E length] in z0', z', l', field'.
  change (derivable Sigma (j_tm (E ++ Gamma) (var 1) (wk_ty 2 A))) in m'.
  change (derivable Sigma (j_tm (E ++ Gamma) (var 0)
    (cell Eq 1 (wk_ty 1 (wk_ty 1 A)) (wk 1 (wk 1 lambda)) (var 1)))) in d'.
  rewrite wk_ty_plus, wk_add in d'.
  change (derivable Sigma (j_tm (E ++ Gamma) (var 0)
    (cell Eq 1 (wk_ty 2 A) (wk 2 lambda) (var 1)))) in d'.
  rewrite T_shift in z0', z'. rewrite A_shift in l', m', d'.
  unfold wk_ty in field'. rewrite ren_ty_as_sub, relative_zero_field_type_substitution, <- !wk_as_sub in field'.
  assert (motive_t : derivable Sigma (j_ty (E ++ Gamma) motive)).
  { exact (normalized_field_action_agreement_formed (wk 2 W) (wk 2 X) (wk 2 B) (wk 2 p)
      (wk 2 a) (wk 2 b) (wk 2 z0) (wk 2 z) (wk 2 field) (wk 2 lambda) Sigma (E ++ Gamma)
      checked (shift _ _ Wt) (shift _ _ Xt) (shift _ _ Bt) (shift _ _ pt) (shift _ _ at') (shift _ _ bt)
      z0' z' field' l' (var 1) (var 0) m' d'). }
  destruct (normalized_field_action_agreement_center_inhabited W X B p a b z0 z field lambda Sigma Gamma
    checked Wt Xt Bt pt at' bt z0t zt field_t lt) as [center center_t].
  assert (seed : derivable Sigma (j_tm Gamma center (motive[^ eq_point_data 1 A lambda]))).
  { unfold eq_point_data. rewrite motive_at. exact center_t. }
  assert (guard : derivable Sigma (j_side (s_cells motive)))
    by (eapply derive; [apply r_side|constructor]; discriminate).
  exists (result mu delta center). unfold result. rewrite <- motive_at.
  exact (equality_point_elimination_typed Sigma Gamma true 1 A lambda mu delta motive center
    At lt gap motive_t guard seed mt dt).
Qed.
End Eliminate.
