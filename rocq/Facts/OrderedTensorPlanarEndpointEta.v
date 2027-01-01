(* Replacing carrier-rebased endpoint paths by the planar β paths. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ArrowIntervalFormation CanonicalCylinderEndpointNormalization ContractionReflexivity
  CanonicalCylinderPostcomposition CoherenceSound ContractionReflexivityTyping EqualityTelescopeFormation CylinderEndpointProjection CylinderEndpointSpanComputation
  CylinderEvaluationPostcomposition CylinderPostcomposition DirectedPullbackCylinder OrderedTensorBeta OrderedTensorDirectBeta
  OrderedTensorEta OrderedTensorEtaEndpoint OrderedTensorSources PlanarEtaPathCancellation PlanarPostcompositionTyping Presupposition ResultTypeFormation
  RunSound SelfPullCellCoherences SubstitutionJudgment TermFormation UnaryArrowTransport.
Import ListNotations.
Local Abbreviation v := var.
Local Definition chain := cylinder_endpoint_chain.
Local Definition eta_type := OrderedTensorEtaEndpoint.natural_type.
Local Definition beta_path := OrderedTensorEtaEndpoint.beta_path.
Local Definition eval := CylinderEndpointProjection.evaluate.
Local Definition ap := CylinderEndpointProjection.evaluated_equation.
Local Definition ss := cylinder_inputs.
Local Definition V := OrderedTensorEtaEndpoint.tensor.
Local Definition generator := OrderedTensorEtaEndpoint.generator.
Local Definition carrier := OrderedTensorEtaEndpoint.carrier.
Local Definition planar := OrderedTensorEtaEndpoint.planar.
Local Definition delta := OrderedTensorEtaEndpoint.carry_to_planar.
Local Definition at_carrier side W X f which := eval side W I_ X (carrier side W X f) (Iend which).
Local Definition at_planar side W X f which := eval side W I_ X (planar side W X f) (Iend which).
Local Definition at_map side W X f which := thenm W (V side W) X (OrderedTensorEtaEndpoint.gen_end side W which) f.
Local Definition evaluated_delta side W X f which := ap side W I_ X (carrier side W X f) (planar side W X f)
  (delta side W X f) (Iend which).
Local Definition post_endpoint side W X f which :=
  cylinder_post_endpoint side W I_ (V side W) X (generator side W) f (Iend which).

Definition planar_endpoint_beta side W X m f beta which :=
  PlanarEtaPathCancellation.planar_path W X (at_planar side W X f which) (at_map side W X f which) (eval side W I_ X m (Iend which))
    (post_endpoint side W X f which) (ap side W I_ X (planar side W X f) m beta (Iend which)).

Local Lemma input_shape side W : ss side W = CylinderEndpointProjection.shape side W I_.
Proof. apply CanonicalCylinderPostcomposition.cylinder_input_shape. Qed.

Local Lemma planar_map_shape s W0 X0 f0 :
  OrderedTensorDirectBeta.planar_after (ss s W0) (V s W0) X0 (generator s W0) f0 = planar s W0 X0 f0.
Proof. now destruct s. Qed.

Local Lemma post_endpoint_shape side W X f which :
  cylinder_post_endpoint_type side W I_ (V side W) X (generator side W) f (Iend which) =
  eqm W X (at_planar side W X f which) (at_map side W X f which).
Proof.
  rewrite CanonicalCylinderPostcomposition.post_endpoint_type_shape.
  unfold at_planar, at_map, eval, OrderedTensorEtaEndpoint.gen_end, planar.
  change CylinderEndpointProjection.evaluate with CylinderPostcomposition.eval.
  now rewrite !CanonicalCylinderPostcomposition.interval_eval_shape.
Qed.

Record planar_endpoint_data Sigma Gamma side W X m f which : Prop := {
  endpoint_inputs_typed : Forall (fun Y => derivable Sigma (j_tm Gamma Y star)) (ss side W);
  endpoint_tensor_typed : derivable Sigma (j_tm Gamma (V side W) star);
  endpoint_interval_typed : derivable Sigma (j_tm Gamma I_ star);
  selected_interval_endpoint_typed : derivable Sigma (j_tm Gamma (Iend which) (maps [] I_));
  carrier_multimap_typed : derivable Sigma (j_tm Gamma (carrier side W X f) (maps (ss side W) X));
  planar_multimap_typed : derivable Sigma (j_tm Gamma (planar side W X f) (maps (ss side W) X));
  carrier_planar_path_typed : derivable Sigma (j_tm Gamma (delta side W X f)
    (eqT (maps (ss side W) X) (carrier side W X f) (planar side W X f)));
  endpoint_map_typed : derivable Sigma (j_tm Gamma (eval side W I_ X m (Iend which)) (mapT W X));
  carrier_endpoint_typed : derivable Sigma (j_tm Gamma (at_carrier side W X f which) (mapT W X));
  planar_endpoint_typed : derivable Sigma (j_tm Gamma (at_planar side W X f which) (mapT W X));
  tensor_endpoint_typed : derivable Sigma (j_tm Gamma (at_map side W X f which) (mapT W X));
  endpoint_comparison_typed : derivable Sigma (j_tm Gamma (evaluated_delta side W X f which)
    (eqm W X (at_carrier side W X f which) (at_planar side W X f which)));
  endpoint_postcomposition_typed : derivable Sigma (j_tm Gamma (post_endpoint side W X f which)
    (eqm W X (at_planar side W X f which) (at_map side W X f which)))
}.

Local Lemma planar_endpoint_data_typed Sigma Gamma side W X m f which :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma m (maps (ss side W) X)) -> derivable Sigma (j_tm Gamma f (mapT (V side W) X)) ->
  planar_endpoint_data Sigma Gamma side W X m f which.
Proof.
  intros registry W_type X_type m_type f_type.
  pose proof (term_context _ _ _ _ W_type) as context.
  destruct (free_arrow_typed Sigma Gamma context) as (I_type & ends & _).
  assert (sources_type : Forall (fun Y => derivable Sigma (j_tm Gamma Y star)) (ss side W)).
  { destruct side; cbn [ss cylinder_inputs cylinder_before cylinder_after]; now repeat constructor. }
  pose proof (OrderedTensorEta.ordered_tensor_object_typed Sigma Gamma (ss side W) registry context sources_type) as V_type.
  pose proof (ordered_tensor_generator_typed Sigma Gamma (ss side W) registry context sources_type) as gen_type.
  pose proof (Logic.proj1 (carrier_postcompose_typed_and_beta Sigma Gamma (ss side W) (V side W) X (generator side W) f
    registry sources_type V_type X_type gen_type f_type)) as carrier_type.
  pose proof (planar_postcomposition_typed Sigma Gamma (ss side W) (V side W) X (generator side W) f
    registry sources_type V_type X_type gen_type f_type) as planar_type.
  pose proof (carrier_planar_comparison_typed Sigma Gamma (ss side W) (V side W) X (generator side W) f
    registry sources_type V_type X_type gen_type f_type) as delta_type.
  assert (generator_binary : derivable Sigma (j_tm Gamma (generator side W) (maps (ss side W) (V side W)))) by exact gen_type.
  assert (planar_binary : derivable Sigma (j_tm Gamma (planar side W X f) (maps (ss side W) X))).
  { destruct side; exact planar_type. }
  assert (carrier_binary : derivable Sigma (j_tm Gamma (carrier side W X f) (maps (ss side W) X))) by exact carrier_type.
  assert (delta_binary : derivable Sigma (j_tm Gamma (delta side W X f)
    (eqT (maps (ss side W) X) (carrier side W X f) (planar side W X f)))).
  { destruct side; exact delta_type. }
  pose proof (CylinderEndpointProjection.endpoint_typed Sigma Gamma side W X m which registry m_type) as end_type.
  assert (m_endpoint : derivable Sigma (j_tm Gamma (eval side W I_ X m (Iend which)) (mapT W X))).
  { change (derivable Sigma (j_tm Gamma (CylinderPostcomposition.eval side W I_ X m (Iend which)) (mapT W X))).
    now rewrite CanonicalCylinderPostcomposition.interval_eval_shape. }
  pose proof generator_binary as gen_for_post.
  unfold ss in gen_for_post.
  rewrite (CanonicalCylinderPostcomposition.cylinder_input_shape side W) in gen_for_post.
  pose proof (cylinder_post_endpoint_typed Sigma Gamma side W I_ (V side W) X (generator side W) f (Iend which)
    W_type I_type V_type X_type gen_for_post f_type (ends which)) as post_type.
  rewrite post_endpoint_shape in post_type.
  pose proof carrier_binary as carrier_for_eval. pose proof planar_binary as planar_for_eval. pose proof delta_binary as delta_for_eval.
  rewrite input_shape in carrier_for_eval, planar_for_eval, delta_for_eval.
  pose proof (CylinderEndpointProjection.evaluated_equation_typed Sigma Gamma side W I_ X (carrier side W X f) (planar side W X f)
    (delta side W X f) (Iend which) W_type I_type X_type carrier_for_eval planar_for_eval delta_for_eval (ends which)) as evaluated_type.
  destruct (typed_cell_endpoints _ _ _ _ _ _ _ (Logic.proj2 (term_presupposition _ _ _ _ registry evaluated_type)))
    as [carrier_end planar_end].
  destruct (typed_cell_endpoints _ _ _ _ _ _ _ (Logic.proj2 (term_presupposition _ _ _ _ registry post_type))) as [_ tensor_end].
  constructor; try assumption. exact (ends which).
Qed.

Section Rebase.
Context (side : side) (W X m f planar_proof : tm) (which : bool).
Local Definition C := at_carrier side W X f which.
Local Definition P := at_planar side W X f which.
Local Definition Q := at_map side W X f which.
Local Definition D := eval side W I_ X m (Iend which).
Local Definition comparison := evaluated_delta side W X f which.
Local Definition post := post_endpoint side W X f which.
Local Definition carrier_map := carrier side W X f.
Local Definition planar_map := planar side W X f.
Local Definition refl := reflT (maps (ss side W) X) carrier_map.
Local Definition backward := equality_span_map (ss side W) X carrier_map planar_map carrier_map (delta side W X f) refl.
Local Definition carrier_proof := planar_to_carrier (ss side W) X f m planar_proof.
Local Definition refl_image := ap side W I_ X carrier_map carrier_map refl (Iend which).
Local Definition backward_image := ap side W I_ X planar_map carrier_map backward (Iend which).
Local Definition planar_image := ap side W I_ X planar_map m planar_proof (Iend which).
Local Definition carrier_image := ap side W I_ X carrier_map m carrier_proof (Iend which).
Local Definition refl_unit := CanonicalCylinderEndpointNormalization.ap_refl side W I_ X carrier_map (Iend which).
Local Definition backward_computation := cylinder_endpoint_span_comparison side W I_ X carrier_map planar_map carrier_map
  (delta side W X f) refl (Iend which).
Local Definition carrier_computation := cylinder_endpoint_span_comparison side W I_ X planar_map carrier_map m
  backward planar_proof (Iend which).
Local Definition backward_cancellation := endpoint_reverse_cancellation W X C P comparison refl_image backward_image refl_unit backward_computation.

Local Lemma carrier_proof_shape : carrier_proof =
  equality_span_map (ss side W) X planar_map carrier_map m backward planar_proof.
Proof.
  unfold carrier_proof, planar_to_carrier, reverse_carrier_planar, planar_map, carrier_map, backward, refl,
    OrderedTensorEtaEndpoint.transport, OrderedTensorEtaEndpoint.planar_map, OrderedTensorEtaEndpoint.comparison,
    OrderedTensorEtaEndpoint.carrier_refl, OrderedTensorEtaEndpoint.comparison_source, OrderedTensorEtaEndpoint.comparison_generator.
  now rewrite planar_map_shape.
Qed.

Lemma supplied_planar_argument_typed Sigma Gamma :
  derivable Sigma (j_tm Gamma carrier_proof (eqT (maps (ss side W) X) carrier_map m)) ->
  derivable Sigma (j_tm Gamma planar_proof (eqT (maps (ss side W) X) planar_map m)).
Proof.
  rewrite carrier_proof_shape.
  intro checked.
  exact (Logic.proj2 (binary_span_paths_typed Sigma Gamma (ss side W) X planar_map carrier_map m backward planar_proof checked)).
Qed.

Definition supplied_carrier_beta_rebase :=
  carrier_path_cancellation W X C P Q D comparison post planar_image backward_image carrier_image backward_cancellation carrier_computation.
Definition supplied_carrier_beta_rebase_type :=
  eqq W X Q D (beta_path side W X m f carrier_proof which) (planar_endpoint_beta side W X m f planar_proof which).

Local Lemma supplied_carrier_beta_rebase_type_shape :
  supplied_carrier_beta_rebase_type =
  PlanarEtaPathCancellation.normalize_type W X C P Q D comparison post carrier_image planar_image.
Proof.
  unfold supplied_carrier_beta_rebase_type, PlanarEtaPathCancellation.normalize_type,
    PlanarEtaPathCancellation.carrier_path, PlanarEtaPathCancellation.chain, PlanarEtaPathCancellation.reverse,
    planar_endpoint_beta, beta_path, OrderedTensorEtaEndpoint.beta_path, OrderedTensorEtaEndpoint.from_carrier,
    C, P, Q, D, comparison, post, carrier_image, planar_image, carrier_map, planar_map,
    at_carrier, at_planar, at_map, post_endpoint, evaluated_delta, V, carrier, planar, generator, delta,
    OrderedTensorEtaEndpoint.eval, OrderedTensorEtaEndpoint.eval_eq, eval, ap.
  reflexivity.
Qed.

Theorem supplied_carrier_beta_rebase_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma m (maps (ss side W) X)) -> derivable Sigma (j_tm Gamma f (mapT (V side W) X)) ->
  derivable Sigma (j_tm Gamma planar_proof (eqT (maps (ss side W) X) planar_map m)) ->
  derivable Sigma (j_tm Gamma supplied_carrier_beta_rebase supplied_carrier_beta_rebase_type).
Proof.
  intros registry W_type X_type m_type f_type planar_path.
  destruct (planar_endpoint_data_typed Sigma Gamma side W X m f which registry W_type X_type m_type f_type)
    as [sources_type V_type I_type j_type carrier_type planar_type delta_type D_type C_type P_type Q_type comparison_type post_type].
  pose proof planar_type as direct_planar_type.
  pose proof delta_type as direct_delta_type.
  rewrite <- planar_map_shape in direct_planar_type, direct_delta_type.
  pose proof (reverse_carrier_planar_typed (ss side W) X f Sigma Gamma registry carrier_type direct_planar_type direct_delta_type)
    as reverse_types.
  pose proof (Logic.proj1 reverse_types) as refl_type.
  pose proof (Logic.proj2 reverse_types) as backward_type.
  change (derivable Sigma (j_tm Gamma refl (eqT (maps (ss side W) X) carrier_map carrier_map))) in refl_type.
  unfold reverse_carrier_planar, OrderedTensorEtaEndpoint.planar_map, OrderedTensorEtaEndpoint.comparison_source,
    OrderedTensorEtaEndpoint.comparison_generator in backward_type.
  rewrite planar_map_shape in backward_type.
  change (derivable Sigma (j_tm Gamma backward (eqT (maps (ss side W) X) planar_map carrier_map))) in backward_type.
  rewrite input_shape in carrier_type, planar_type, delta_type, refl_type, backward_type, m_type, planar_path.
  pose proof (CanonicalCylinderEndpointNormalization.ap_refl_typed Sigma Gamma side W I_ X carrier_map (Iend which)
    W_type I_type X_type carrier_type j_type) as unit_type.
  pose proof (cylinder_endpoint_span_comparison_typed Sigma Gamma side W I_ X carrier_map planar_map carrier_map
    (delta side W X f) refl (Iend which) registry W_type I_type X_type carrier_type planar_type carrier_type
    delta_type refl_type j_type) as backward_eq.
  pose proof (cylinder_endpoint_span_comparison_typed Sigma Gamma side W I_ X planar_map carrier_map m
    backward planar_proof (Iend which) registry W_type I_type X_type planar_type carrier_type m_type
    backward_type planar_path j_type) as carrier_eq.
  unfold CylinderEndpointSpanComputation.span_ap_type, CylinderEndpointSpanComputation.inputs in backward_eq, carrier_eq.
  rewrite <- input_shape in backward_eq, carrier_eq.
  rewrite <- carrier_proof_shape in carrier_eq.
  unfold CanonicalCylinderEndpointNormalization.ap_refl_type, CanonicalCylinderEndpointNormalization.binary_carrier,
    CanonicalCylinderEndpointNormalization.shape in unit_type.
  rewrite <- input_shape in unit_type.
  pose proof (Logic.proj1 (typed_cell_endpoints _ _ _ _ _ _ _
    (Logic.proj2 (term_presupposition _ _ _ _ registry unit_type)))) as refl_image_type.
  pose proof (Logic.proj1 (typed_cell_endpoints _ _ _ _ _ _ _
    (Logic.proj2 (term_presupposition _ _ _ _ registry backward_eq)))) as backward_image_type.
  pose proof (Logic.proj1 (typed_cell_endpoints _ _ _ _ _ _ _
    (Logic.proj2 (term_presupposition _ _ _ _ registry carrier_eq)))) as carrier_image_type.
  pose proof (CylinderEndpointProjection.evaluated_equation_typed Sigma Gamma side W I_ X planar_map m planar_proof (Iend which)
    W_type I_type X_type planar_type m_type planar_path j_type) as planar_image_type.
  pose proof (endpoint_reverse_cancellation_typed Sigma Gamma W X C P comparison refl_image backward_image refl_unit backward_computation
    W_type X_type C_type P_type comparison_type refl_image_type backward_image_type unit_type backward_eq) as backward_checked.
  unfold supplied_carrier_beta_rebase.
  rewrite supplied_carrier_beta_rebase_type_shape.
  exact (carrier_path_cancellation_typed Sigma Gamma W X C P Q D comparison post planar_image backward_image carrier_image
    backward_cancellation carrier_computation W_type X_type C_type P_type Q_type D_type comparison_type post_type planar_image_type
    backward_image_type carrier_image_type backward_checked carrier_eq).
Qed.
End Rebase.

Section Center.
Context (side : side) (W X m : tm) (which : bool).
Local Definition center := bundle_multimap (ss side W) X m.
Local Definition carrier_center := carrier side W X center.
Local Definition planar_center := planar side W X center.
Local Definition canonical_carrier_beta := OrderedTensorEtaEndpoint.selected side W X m.
Local Definition canonical_planar_beta := bundle_multimap_direct_beta (ss side W) X m.
Local Definition carrier_beta_image := ap side W I_ X carrier_center m canonical_carrier_beta (Iend which).
Local Definition planar_beta_image := ap side W I_ X planar_center m canonical_planar_beta (Iend which).
Local Definition evaluated_center_beta := cylinder_endpoint_span_comparison side W I_ X carrier_center planar_center m
  (delta side W X center) canonical_carrier_beta (Iend which).

Definition canonical_carrier_beta_rebase :=
  carrier_beta_cancellation W X (at_carrier side W X center which) (at_planar side W X center which)
    (at_map side W X center which) (eval side W I_ X m (Iend which)) (evaluated_delta side W X center which)
    (post_endpoint side W X center which) carrier_beta_image planar_beta_image evaluated_center_beta.
Definition canonical_carrier_beta_rebase_type :=
  eqq W X (at_map side W X center which) (eval side W I_ X m (Iend which))
    (beta_path side W X m center canonical_carrier_beta which) (planar_endpoint_beta side W X m center canonical_planar_beta which).

Theorem canonical_carrier_beta_rebase_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma m (maps (ss side W) X)) ->
  derivable Sigma (j_tm Gamma canonical_carrier_beta_rebase canonical_carrier_beta_rebase_type).
Proof.
  intros registry W_type X_type m_type.
  destruct (free_arrow_typed Sigma Gamma (term_context _ _ _ _ W_type)) as (interval & _).
  assert (sources_typed : Forall (fun Y => derivable Sigma (j_tm Gamma Y star)) (ss side W)).
  { destruct side; cbn [ss cylinder_inputs cylinder_before cylinder_after]; now repeat constructor. }
  pose proof (bundle_multimap_typed Sigma Gamma (ss side W) X m registry sources_typed X_type m_type) as center_typed.
  destruct (planar_endpoint_data_typed Sigma Gamma side W X m center which registry W_type X_type m_type center_typed)
    as [_ _ I_type j_type carrier_type planar_type delta_type D_type C_type P_type Q_type comparison_type post_type].
  pose proof (bundle_multimap_carrier_beta_typed Sigma Gamma (ss side W) X m registry sources_typed X_type m_type) as carrier_beta.
  change (derivable Sigma (j_tm Gamma canonical_carrier_beta (eqT (maps (ss side W) X) carrier_center m))) in carrier_beta.
  rewrite input_shape in carrier_type, planar_type, delta_type, carrier_beta, m_type.
  pose proof (cylinder_endpoint_span_comparison_typed Sigma Gamma side W I_ X carrier_center planar_center m
    (delta side W X center) canonical_carrier_beta (Iend which) registry W_type I_type X_type carrier_type planar_type m_type
    delta_type carrier_beta j_type) as beta_eq.
  unfold CylinderEndpointSpanComputation.span_ap_type, CylinderEndpointSpanComputation.inputs in beta_eq.
  rewrite <- input_shape in beta_eq.
  assert (beta_shape : canonical_planar_beta = equality_span_map (ss side W) X carrier_center planar_center m
    (delta side W X center) canonical_carrier_beta).
  { unfold canonical_planar_beta, bundle_multimap_direct_beta, carrier_center, planar_center, delta, center, canonical_carrier_beta.
    now rewrite planar_map_shape. }
  rewrite <- beta_shape in beta_eq.
  destruct (typed_cell_endpoints _ _ _ _ _ _ _ (Logic.proj2 (term_presupposition _ _ _ _ registry beta_eq))) as [planar_image_type _].
  pose proof (CylinderEndpointProjection.evaluated_equation_typed Sigma Gamma side W I_ X carrier_center m canonical_carrier_beta (Iend which)
    W_type I_type X_type carrier_type m_type carrier_beta j_type) as carrier_image_type.
  exact (carrier_beta_cancellation_typed Sigma Gamma W X (at_carrier side W X center which) (at_planar side W X center which)
    (at_map side W X center which) (eval side W I_ X m (Iend which)) (evaluated_delta side W X center which)
    (post_endpoint side W X center which) carrier_beta_image planar_beta_image evaluated_center_beta
    W_type X_type C_type P_type Q_type D_type comparison_type post_type carrier_image_type planar_image_type beta_eq).
Qed.
End Center.

Module PlanarEta.
Section Endpoint.
Context (side : side) (W X m f beta : tm) (which : bool).
Local Definition U := V side W.
Local Definition center := bundle_multimap (ss side W) X m.
Local Definition carrier_beta := planar_to_carrier (ss side W) X f m beta.
Local Definition direct_beta := bundle_multimap_direct_beta (ss side W) X m.
Local Definition center_end := at_map side W X center which.
Local Definition f_end := at_map side W X f which.
Local Definition gen_end := OrderedTensorEtaEndpoint.gen_end side W which.
Local Definition m_end := eval side W I_ X m (Iend which).
Local Definition eta := ordered_tensor_planar_eta (ss side W) X m f beta.
Definition planar_eta_endpoint := wh W U X gen_end center f eta.
Local Definition old_f_path := beta_path side W X m f carrier_beta which.
Local Definition f_path := planar_endpoint_beta side W X m f beta which.
Local Definition old_center_path := beta_path side W X m center (OrderedTensorEtaEndpoint.selected side W X m) which.
Local Definition center_path := planar_endpoint_beta side W X m center direct_beta which.

Definition planar_eta_endpoint_type :=
  eqq W X center_end m_end (chain W X center_end f_end m_end planar_eta_endpoint f_path) center_path.
Definition planar_eta_endpoint_computation :=
  replace_endpoint_beta_paths W X center_end f_end m_end planar_eta_endpoint old_f_path f_path old_center_path center_path
    (tensor_eta_endpoint_computation side W X m f carrier_beta which)
    (supplied_carrier_beta_rebase side W X m f beta which) (canonical_carrier_beta_rebase side W X m which).

Local Lemma tensor_generator_endpoint_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) ->
  Forall (fun Y => derivable Sigma (j_tm Gamma Y star)) (ss side W) ->
  derivable Sigma (j_tm Gamma gen_end (mapT W U)).
Proof.
  intros registry W_type sources_type.
  pose proof (ordered_tensor_generator_typed Sigma Gamma (ss side W) registry (term_context _ _ _ _ W_type) sources_type)
    as gen_type.
  pose proof (CylinderEndpointProjection.endpoint_typed Sigma Gamma side W U (generator side W) which registry gen_type) as endpoint.
  unfold gen_end, OrderedTensorEtaEndpoint.gen_end.
  change CylinderEndpointProjection.evaluate with CylinderPostcomposition.eval.
  now rewrite CanonicalCylinderPostcomposition.interval_eval_shape.
Qed.

Local Opaque replace_endpoint_beta_paths tensor_eta_endpoint_computation planar_endpoint_beta
  supplied_carrier_beta_rebase canonical_carrier_beta_rebase.
Theorem planar_eta_endpoint_computation_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma m (maps (ss side W) X)) ->
  derivable Sigma (j_tm Gamma f (mapT U X)) ->
  derivable Sigma (j_tm Gamma beta (eqT (maps (ss side W) X) (planar side W X f) m)) ->
  derivable Sigma (j_tm Gamma planar_eta_endpoint_computation planar_eta_endpoint_type).
Proof.
  intros registry W_type X_type m_type f_type beta_type.
  destruct (planar_endpoint_data_typed Sigma Gamma side W X m f which registry W_type X_type m_type f_type)
    as [sources_type U_type _ _ carrier_type planar_type delta_type m_end_type _ _ f_end_type _ _].
  pose proof (bundle_multimap_typed Sigma Gamma (ss side W) X m registry sources_type X_type m_type) as center_type.
  pose proof (tensor_generator_endpoint_typed Sigma Gamma registry W_type sources_type) as gen_end_type.
  rewrite <- planar_map_shape in planar_type, delta_type.
  pose proof beta_type as planar_beta_type.
  rewrite <- planar_map_shape in planar_beta_type.
  pose proof (planar_to_carrier_typed (ss side W) X f Sigma Gamma m beta
    registry carrier_type planar_type delta_type m_type planar_beta_type) as carrier_beta_type.
  assert (eta_type : derivable Sigma (j_tm Gamma eta (eqm U X center f))).
  { unfold eta, center. now apply ordered_tensor_carrier_eta_typed. }
  pose proof (wh_typed Sigma Gamma W U X gen_end center f eta registry W_type U_type X_type
    gen_end_type center_type f_type eta_type) as whisk_type.
  pose proof (supplied_carrier_beta_rebase_typed side W X m f beta which Sigma Gamma registry
    W_type X_type m_type f_type beta_type) as f_eq.
  pose proof (canonical_carrier_beta_rebase_typed side W X m which Sigma Gamma registry W_type X_type m_type) as center_eq.
  destruct (typed_cell_endpoints _ _ _ _ _ _ _ (Logic.proj2 (term_presupposition _ _ _ _ registry f_eq)))
    as [old_f_type f_path_type].
  destruct (typed_cell_endpoints _ _ _ _ _ _ _ (Logic.proj2 (term_presupposition _ _ _ _ registry center_eq)))
    as [old_center_type center_path_type].
  destruct (typed_cell_endpoints _ _ _ _ _ _ _ (Logic.proj2 (term_presupposition _ _ _ _ registry whisk_type)))
    as [center_end_type _].
  pose proof (tensor_eta_endpoint_computation_typed Sigma Gamma side W X m f carrier_beta which
    registry W_type X_type m_type f_type carrier_beta_type) as natural_type.
  unfold planar_eta_endpoint_computation, planar_eta_endpoint_type.
  exact (replace_endpoint_beta_paths_typed Sigma Gamma W X center_end f_end m_end planar_eta_endpoint
    old_f_path f_path old_center_path center_path _ _ _ W_type X_type center_end_type f_end_type m_end_type whisk_type
    old_f_type f_path_type old_center_type center_path_type natural_type f_eq center_eq).
Qed.
End Endpoint.
End PlanarEta.
