(* Computing the base projection of the comparison assembled from chosen projections. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ConeProjectionFormation Presupposition ProductProjectionTyping
  PullbackConeBaseComparison PullbackConeBaseNaturality PullbackConeComparison PullbackConeProjectionBeta PullbackConeUniqueness
  PullbackEndpointProjectionPasting PullbackFormation PullbackSquareNaturality SourceSubstitution.
Import ListNotations.

(* Resolve the displayed endpoint names before expanding the raw maps. *)
Local Opaque thenm assoc3 wh postc glue pull_sg cone_beta.

Section Projection.
Context (E S X p t W a b z k total_beta base_beta same : tm).
Local Definition P := pull_sg E S X p t.
Local Definition U := gen P 0.
Local Definition e := gen P 1.
Local Definition q := gen P 2.
Local Definition args := [z; b; a; W].
Local Definition map_E := thenm W U E k e.
Local Definition map_S := thenm W U S k q.
Local Definition h1 := pullback_cone_first_morphism E S X p t W a b z k total_beta.
Local Definition h2 := pullback_cone_second_morphism E S X p t W a b z k total_beta base_beta.
Local Definition h3 := pullback_cone_square_comparison E S X p t W a b z k h1 h2 same.

Local Definition cone := into_pull E S X p t W a b z.
Local Definition alpha := pullback_cone_from_projections E S X p t W a b z k total_beta base_beta same.
Local Definition center_base := thenm W U S cone q.
Local Definition center_beta := cone_beta P args 2.
Local Definition first_part := part_at P args 1.
Local Definition second_part := part_at P args 2.
Local Definition first_args := [k; U].
Local Definition second_args := [h1; k; e; U].
Local Definition first_drop := drop_ first_part first_args.
Local Definition second_drop := drop_ second_part second_args.
Local Definition carried_total := carried_ first_part first_args.
Local Definition carried_base := carried_ second_part second_args.
Local Definition carried_beta := PullbackConeBaseNaturality.projected_beta E S X p t W a b z k h1 h2.
Local Definition readout := readout_given_projection W S carried_base map_S b second_drop base_beta.

Definition pullback_cone_from_projections_base_computation :=
  pullback_cone_base_comparison E S X p t W a b z k h1 h2 h3 base_beta readout.
Definition pullback_cone_from_projections_base_computation_type :=
  eqq W S center_base map_S (term (postc (Cel (Hm W U cone k) alpha) S q))
    (endpoint_projection_expected W S center_base map_S b center_beta base_beta).

Local Lemma carried_span_shape :
  carried_beta = span (mH W S) carried_base map_S b h2 second_drop.
Proof.
  assert (shape : type_ second_part = mH W S).
  { change (mH W ((wk (length [a; W]) S)[! [a; W]]) = mH W S).
    now rewrite SourceSubstitution.subst_args_cancel_wk. }
  unfold carried_beta, PullbackConeBaseNaturality.projected_beta.
  change (span (type_ second_part) carried_base map_S b h2 second_drop =
    span (mH W S) carried_base map_S b h2 second_drop).
  now rewrite shape.
Qed.

Local Lemma alpha_shape :
  pullback_cone_to_center E S X p t W a b z [h3; h2; h1; k] = alpha.
Proof.
  unfold h3. rewrite pullback_cone_from_square_shape.
  reflexivity.
Qed.

Local Lemma projection_type_shape :
  pullback_cone_base_comparison_type E S X p t W a b z k h1 h2 h3 base_beta =
  pullback_cone_from_projections_base_computation_type.
Proof.
  unfold pullback_cone_base_comparison_type, PullbackConeBaseComparison.alpha_base, PullbackConeBaseComparison.alpha, PullbackConeBaseComparison.h.
  rewrite alpha_shape.
  cbv [pullback_cone_from_projections_base_computation_type center_base center_beta cone args map_S P U q
    PullbackConeBaseComparison.center_base PullbackConeBaseComparison.map_base PullbackConeBaseComparison.center_beta
    PullbackConeBaseComparison.cone PullbackConeBaseComparison.args PullbackConeBaseComparison.post_path
    PullbackConeBaseComparison.P PullbackConeBaseComparison.U PullbackConeBaseComparison.q
    PullbackEndpointProjectionPasting.post_path].
  reflexivity.
Qed.

Theorem pullback_cone_from_projections_base_computation_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma E star) -> derivable Sigma (j_tm Gamma S star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma p (mapT E X)) -> derivable Sigma (j_tm Gamma t (mapT S X)) ->
  derivable Sigma (j_tm Gamma W star) ->
  derivable Sigma (j_tm Gamma a (mapT W E)) -> derivable Sigma (j_tm Gamma b (mapT W S)) ->
  derivable Sigma (j_tm Gamma z (eqm W X (thenm W E X a p) (thenm W S X b t))) ->
  derivable Sigma (j_tm Gamma k (mapT W U)) ->
  derivable Sigma (j_tm Gamma total_beta (eqm W E map_E a)) ->
  derivable Sigma (j_tm Gamma base_beta (eqm W S map_S b)) ->
  derivable Sigma (j_tm Gamma same (pullback_cone_projection_square_agreement E S X p t W a b z k total_beta base_beta)) ->
  derivable Sigma (j_tm Gamma pullback_cone_from_projections_base_computation pullback_cone_from_projections_base_computation_type).
Proof.
  intros registry E_type S_type X_type p_type t_type W_type a_type b_type z_type k_type total_type base_type same_type.
  pose proof (pull_typed Sigma Gamma E S X p t registry E_type S_type X_type p_type t_type) as U_type.
  pose proof (pull_first_projection_typed Sigma Gamma E S X p t registry E_type S_type X_type p_type t_type) as e_type.
  destruct (pull_second_projection_and_cell_typed Sigma Gamma E S X p t registry E_type S_type X_type p_type t_type)
    as [q_type _].
  pose proof (thenm_typed Sigma Gamma W U E k e W_type U_type E_type k_type e_type) as map_E_type.
  pose proof (thenm_typed Sigma Gamma W U S k q W_type U_type S_type k_type q_type) as map_S_type.
  destruct (pull_first_part_drop_typed Sigma Gamma E S (var 0) W a b (var 0) U k
    registry E_type W_type a_type U_type k_type) as [first_carried first_type].
  pose proof (PullbackConeComparison.projection_to_morphism_typed W Sigma Gamma E a carried_total map_E first_drop
    total_beta registry W_type E_type a_type first_carried map_E_type first_type total_type) as h1_type.
  destruct (pull_second_part_drop_typed Sigma Gamma E S (var 0) W a b (var 0) U e k h1
    registry E_type S_type W_type a_type b_type U_type e_type k_type h1_type)
    as [second_carried second_type].
  pose proof (readout_given_projection_typed Sigma Gamma W S carried_base map_S b second_drop base_beta
    W_type S_type second_carried map_S_type b_type second_type base_type) as readout_type.
  change (derivable Sigma (j_tm Gamma readout (eqq W S map_S b
    (span (mH W S) carried_base map_S b h2 second_drop) base_beta))) in readout_type.
  rewrite <- carried_span_shape in readout_type.
  pose proof (pullback_cone_from_projections_typed E S X p t W a b z k total_beta base_beta Sigma Gamma same
    registry E_type S_type X_type p_type t_type W_type a_type b_type z_type k_type total_type base_type same_type) as alpha_type.
  assert (alpha_type_named : derivable Sigma (j_tm Gamma alpha (eqm W U cone k))) by exact alpha_type.
  rewrite <- alpha_shape in alpha_type_named.
  pose proof (pullback_cone_base_comparison_typed E S X p t W a b z k h1 h2 h3 base_beta readout Sigma Gamma
    registry E_type S_type X_type p_type t_type W_type a_type b_type z_type k_type alpha_type_named base_type readout_type)
    as result.
  rewrite projection_type_shape in result. exact result.
Qed.
End Projection.
