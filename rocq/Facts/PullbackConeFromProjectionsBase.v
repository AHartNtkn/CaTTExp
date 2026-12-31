(* Computing the selected projection of the comparison assembled from chosen projections. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ConeProjectionFormation Presupposition ProductProjectionTyping
  PullbackConeBaseComparison PullbackConeBaseNaturality PullbackConeComparison PullbackConeProjectionBeta PullbackConeUniqueness
  PullbackEndpointProjectionPasting PullbackFormation PullbackSquareNaturality SourceSubstitution.
Import ListNotations.

(* Resolve the displayed endpoint names before expanding the raw maps. *)
Local Opaque thenm assoc3 wh postc glue pull_sg cone_beta.

Section Projection.
Context (first : bool) (E S X p t W a b z k total_beta base_beta same : tm).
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
Local Definition Y := if first then E else S.
Local Definition j := if first then 1 else 2.
Local Definition projection := gen P j.
Local Definition map_image := thenm W U Y k projection.
Local Definition center_image := thenm W U Y cone projection.
Local Definition center_beta := cone_beta P args j.
Local Definition beta := if first then total_beta else base_beta.
Local Definition x := if first then a else b.
Local Definition first_part := part_at P args 1.
Local Definition second_part := part_at P args 2.
Local Definition first_args := [k; U].
Local Definition second_args := [h1; k; e; U].
Local Definition first_drop := drop_ first_part first_args.
Local Definition second_drop := drop_ second_part second_args.
Local Definition carried_total := carried_ first_part first_args.
Local Definition carried_base := carried_ second_part second_args.
Local Definition drop := if first then first_drop else second_drop.
Local Definition carried := if first then carried_total else carried_base.
Local Definition h_leg := if first then h1 else h2.
Local Definition carried_beta := PullbackConeBaseNaturality.projection_beta first E S X p t W a b z k h1 h2.
Local Definition readout := readout_given_projection W Y carried map_image x drop beta.

Definition pullback_cone_from_projections_computation :=
  pullback_cone_projection_comparison first E S X p t W a b z k h1 h2 h3 beta readout.
Definition pullback_cone_from_projections_computation_type :=
  eqq W Y center_image map_image (term (postc (Cel (Hm W U cone k) alpha) Y projection))
    (endpoint_projection_expected W Y center_image map_image x center_beta beta).

Local Lemma carried_span_shape :
  carried_beta = span (mH W Y) carried map_image x h_leg drop.
Proof.
  unfold carried_beta, PullbackConeBaseNaturality.projection_beta, carried, map_image, x, h_leg, drop, projection, j, Y.
  destruct first.
  - assert (shape : type_ first_part = mH W E).
    { change (mH W ((wk (length [W]) E)[! [W]]) = mH W E).
      now rewrite SourceSubstitution.subst_args_cancel_wk. }
    change (span (type_ first_part) carried_total map_E a h1 first_drop =
      span (mH W E) carried_total map_E a h1 first_drop).
    now rewrite shape.
  - assert (shape : type_ second_part = mH W S).
    { change (mH W ((wk (length [a; W]) S)[! [a; W]]) = mH W S).
      now rewrite SourceSubstitution.subst_args_cancel_wk. }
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
  pullback_cone_projection_comparison_type first E S X p t W a b z k h1 h2 h3 beta =
  pullback_cone_from_projections_computation_type.
Proof.
  unfold pullback_cone_projection_comparison_type, PullbackConeBaseComparison.alpha_image, PullbackConeBaseComparison.alpha, PullbackConeBaseComparison.h.
  rewrite alpha_shape.
  cbv [pullback_cone_from_projections_computation_type center_image center_beta cone args map_image P U projection Y j x
    PullbackConeBaseComparison.center_image PullbackConeBaseComparison.map_image PullbackConeBaseComparison.center_beta
    PullbackConeBaseComparison.cone PullbackConeBaseComparison.args PullbackConeBaseComparison.post_path
    PullbackConeBaseComparison.P PullbackConeBaseComparison.U PullbackConeBaseComparison.q
    PullbackConeBaseComparison.Y PullbackConeBaseComparison.j PullbackConeBaseComparison.x
    PullbackEndpointProjectionPasting.post_path].
  reflexivity.
Qed.

Theorem pullback_cone_from_projections_computation_typed Sigma Gamma :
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
  derivable Sigma (j_tm Gamma pullback_cone_from_projections_computation pullback_cone_from_projections_computation_type).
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
  assert (readout_type : derivable Sigma (j_tm Gamma readout (eqq W Y map_image x carried_beta beta))).
  { rewrite carried_span_shape.
    cbv [readout Y carried map_image x drop beta projection j h_leg].
    destruct first.
    - change (derivable Sigma (j_tm Gamma
        (readout_given_projection W E carried_total map_E a first_drop total_beta)
        (readout_given_projection_type W E carried_total map_E a first_drop total_beta))).
      exact (readout_given_projection_typed Sigma Gamma W E _ _ _ _ _ W_type E_type first_carried map_E_type a_type first_type total_type).
    - change (derivable Sigma (j_tm Gamma
        (readout_given_projection W S carried_base map_S b second_drop base_beta)
        (readout_given_projection_type W S carried_base map_S b second_drop base_beta))).
      exact (readout_given_projection_typed Sigma Gamma W S _ _ _ _ _ W_type S_type second_carried map_S_type b_type second_type base_type). }
  assert (beta_type : derivable Sigma (j_tm Gamma beta (eqm W Y map_image x))) by (unfold beta, map_image, x, projection, j, Y; destruct first; assumption).
  pose proof (pullback_cone_from_projections_typed E S X p t W a b z k total_beta base_beta Sigma Gamma same
    registry E_type S_type X_type p_type t_type W_type a_type b_type z_type k_type total_type base_type same_type) as alpha_type.
  assert (alpha_type_named : derivable Sigma (j_tm Gamma alpha (eqm W U cone k))) by exact alpha_type.
  rewrite <- alpha_shape in alpha_type_named.
  pose proof (pullback_cone_projection_comparison_typed first E S X p t W a b z k h1 h2 h3 beta readout Sigma Gamma
    registry E_type S_type X_type p_type t_type W_type a_type b_type z_type k_type alpha_type_named beta_type readout_type)
    as result.
  rewrite projection_type_shape in result. exact result.
Qed.
End Projection.
