(* Projection of the comparison from a pullback cone to a selected endpoint. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ProductProjectionTyping PullbackConeComparison PullbackConeFromProjectionsBase
  PullbackConeProjectionAgreement PullbackConeReadout PullbackConeReadoutBase PullbackEndpointProjectionPasting
  PullbackFormation PullbackSquareAt Presupposition ResultTypeFormation UnaryMapEquations.
Import ListNotations.

Local Opaque thenm postc pull_sg cone_beta.

Section Projection.
Context (first : bool) (E S X p t W stop actual total_beta base_beta same : tm).
Local Definition P := pull_sg E S X p t.
Local Definition B := gen P 0.
Local Definition Y := if first then E else S.
Local Definition j := if first then 1 else 2.
Local Definition projection := gen P j.
Local Definition total := thenm W B E stop (gen P 1).
Local Definition base := thenm W B S stop (gen P 2).
Local Definition square := pullback_square_at W B E S X stop (gen P 1) (gen P 2) p t (gen P 3).
Local Definition cone := pullback_cone_readout E S X p t W stop.
Local Definition leg := thenm W B Y stop projection.
Local Definition beta := if first then total_beta else base_beta.
Local Definition center_beta := cone_beta P [square; base; total; W] j.
Local Definition compare_stop := pullback_cone_readout_comparison E S X p t W stop.
Local Definition square_agreement :=
  pullback_cone_projection_agreement E S X p t W total base square actual total_beta base_beta same.
Local Definition compare_end :=
  pullback_cone_from_projections E S X p t W total base square actual total_beta base_beta square_agreement.
Local Definition end_projection :=
  pullback_cone_from_projections_computation first E S X p t W total base square actual total_beta base_beta square_agreement.
Local Definition stop_projection := pullback_cone_readout_computation first E S X p t W stop.

Definition pullback_cone_endpoint_path :=
  unary_map_span W B cone actual stop compare_end compare_stop.
Definition pullback_cone_endpoint_projection :=
  endpoint_projection_pasting W B Y projection cone actual stop compare_end compare_stop center_beta beta
    stop_projection end_projection.
Definition pullback_cone_endpoint_projection_type :=
  eqq W Y (thenm W B Y actual projection) leg
    (PullbackEndpointProjectionPasting.post_path W B Y projection actual stop pullback_cone_endpoint_path) beta.

Local Lemma cone_shape : into_pull E S X p t W total base square = cone.
Proof. reflexivity. Qed.

Local Lemma stop_projection_type_shape :
  eqq W Y (PullbackConeReadoutBase.center_image first E S X p t W stop) (PullbackConeReadoutBase.x first E S X p t W stop)
    (PullbackConeReadoutBase.alpha_image first E S X p t W stop) (PullbackConeReadoutBase.beta first E S X p t W stop) =
  eqq W Y (thenm W B Y cone projection) leg
    (PullbackEndpointProjectionPasting.post_path W B Y projection cone stop compare_stop) center_beta.
Proof.
  cbv [Y leg projection j center_beta PullbackConeReadoutBase.center_image PullbackConeReadoutBase.x
    PullbackConeReadoutBase.alpha_image PullbackConeReadoutBase.beta PullbackConeReadoutBase.projection
    PullbackConeReadoutBase.j PullbackConeReadoutBase.Y PullbackConeReadoutBase.alpha PullbackConeReadoutBase.cone
    PullbackConeReadoutBase.data PullbackConeReadoutBase.a PullbackConeReadoutBase.b PullbackConeReadoutBase.z
    PullbackConeReadoutBase.e PullbackConeReadoutBase.q PullbackConeReadoutBase.U PullbackConeReadoutBase.P
    PullbackEndpointProjectionPasting.post_path P B cone square total base compare_end compare_stop].
  destruct first; reflexivity.
Qed.

Local Lemma end_projection_type_shape :
  pullback_cone_from_projections_computation_type first E S X p t W total base square actual total_beta base_beta square_agreement =
  eqq W Y (thenm W B Y cone projection) (thenm W B Y actual projection)
    (PullbackEndpointProjectionPasting.post_path W B Y projection cone actual compare_end)
    (endpoint_projection_expected W Y (thenm W B Y cone projection) (thenm W B Y actual projection) leg center_beta beta).
Proof.
  unfold pullback_cone_from_projections_computation_type, PullbackConeFromProjectionsBase.center_image,
    PullbackConeFromProjectionsBase.cone.
  rewrite cone_shape.
  cbv [Y projection j leg center_beta beta PullbackConeFromProjectionsBase.map_image
    PullbackConeFromProjectionsBase.projection PullbackConeFromProjectionsBase.j PullbackConeFromProjectionsBase.Y
    PullbackConeFromProjectionsBase.x PullbackConeFromProjectionsBase.beta PullbackConeFromProjectionsBase.center_beta
    PullbackConeFromProjectionsBase.U PullbackConeFromProjectionsBase.P PullbackConeFromProjectionsBase.alpha
    PullbackConeFromProjectionsBase.args PullbackEndpointProjectionPasting.post_path P B cone square total base compare_end compare_stop].
  destruct first; reflexivity.
Qed.


Theorem pullback_cone_endpoint_projection_typed Σ Γ :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ E star) -> derivable Σ (j_tm Γ S star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ p (mapT E X)) -> derivable Σ (j_tm Γ t (mapT S X)) ->
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ stop (mapT W B)) ->
  derivable Σ (j_tm Γ actual (mapT W B)) ->
  derivable Σ (j_tm Γ total_beta (eqm W E (thenm W B E actual (gen P 1)) total)) ->
  derivable Σ (j_tm Γ base_beta (eqm W S (thenm W B S actual (gen P 2)) base)) ->
  derivable Σ (j_tm Γ same (pullback_cone_projection_commutes E S X p t W total base square actual total_beta base_beta)) ->
  derivable Σ (j_tm Γ pullback_cone_endpoint_projection pullback_cone_endpoint_projection_type).
Proof.
  intros registry E_type S_type X_type p_type t_type W_type stop_type end_type total_eq base_eq same_type.
  pose proof (pull_typed Σ Γ E S X p t registry E_type S_type X_type p_type t_type) as B_type.
  pose proof (pull_first_projection_typed Σ Γ E S X p t registry E_type S_type X_type p_type t_type) as e_type.
  destruct (pull_second_projection_and_cell_typed Σ Γ E S X p t registry E_type S_type X_type p_type t_type) as [q_type ps].
  pose proof (thenm_typed _ _ _ _ _ _ _ W_type B_type E_type stop_type e_type) as total_type.
  pose proof (thenm_typed _ _ _ _ _ _ _ W_type B_type S_type stop_type q_type) as base_type.
  pose proof (pullback_square_at_typed Σ Γ W B E S X stop (gen P 1) (gen P 2) p t (gen P 3)
    registry W_type B_type E_type S_type X_type stop_type e_type q_type p_type t_type ps) as square_type.
  pose proof (pullback_cone_projection_agreement_typed E S X p t W total base square actual total_beta base_beta same Σ Γ
    registry E_type S_type X_type p_type t_type W_type total_type base_type square_type end_type total_eq base_eq same_type) as agrees.
  pose proof (pullback_cone_from_projections_typed E S X p t W total base square actual total_beta base_beta Σ Γ
    square_agreement registry E_type S_type X_type p_type t_type W_type total_type base_type square_type end_type total_eq base_eq agrees) as end_eq.
  pose proof (pullback_cone_readout_comparison_typed E S X p t W stop Σ Γ registry E_type S_type X_type p_type t_type W_type stop_type) as stop_eq.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry stop_eq)) as eq_type.
  apply typed_cell_endpoints in eq_type as [cone_type _].
  pose proof (pullback_cone_from_projections_computation_typed first E S X p t W total base square actual total_beta base_beta
    square_agreement Σ Γ registry E_type S_type X_type p_type t_type W_type total_type base_type square_type
    end_type total_eq base_eq agrees) as end_projection_type.
  pose proof (pullback_cone_readout_computation_typed first E S X p t W stop Σ Γ
    registry E_type S_type X_type p_type t_type W_type stop_type) as stop_projection_type.
  pose proof (pull_projection_beta_typed Σ Γ E S X p t W total base square first
    registry E_type S_type X_type p_type t_type W_type total_type base_type square_type) as center_beta_type.
  rewrite cone_shape in center_beta_type.
  assert (center_beta_aligned : derivable Σ (j_tm Γ center_beta (eqm W Y (thenm W B Y cone projection) leg))).
  { cbv [center_beta Y j projection leg] in center_beta_type |- *.
    destruct first; exact center_beta_type. }
  change (derivable Σ (j_tm Γ stop_projection
    (eqq W Y (PullbackConeReadoutBase.center_image first E S X p t W stop)
      (PullbackConeReadoutBase.x first E S X p t W stop)
      (PullbackConeReadoutBase.alpha_image first E S X p t W stop)
      (PullbackConeReadoutBase.beta first E S X p t W stop)))) in stop_projection_type.
  rewrite stop_projection_type_shape in stop_projection_type.
  rewrite end_projection_type_shape in end_projection_type.
  assert (Y_type : derivable Σ (j_tm Γ Y star)) by (cbv [Y beta projection j leg]; destruct first; assumption).
  assert (projection_type : derivable Σ (j_tm Γ projection (mapT B Y))).
  { cbv [Y projection j]. destruct first.
    - exact (pull_first_projection_typed Σ Γ E S X p t registry E_type S_type X_type p_type t_type).
    - exact q_type. }
  assert (beta_type : derivable Σ (j_tm Γ beta (eqm W Y (thenm W B Y actual projection) leg)))
    by (cbv [Y beta projection j leg]; destruct first; assumption).
  pose proof (endpoint_projection_pasting_typed Σ Γ W B Y projection cone actual stop compare_end compare_stop center_beta beta
    stop_projection end_projection registry W_type B_type Y_type projection_type cone_type end_type stop_type end_eq stop_eq
    center_beta_aligned beta_type stop_projection_type end_projection_type) as projected.
  exact projected.
Qed.
End Projection.
