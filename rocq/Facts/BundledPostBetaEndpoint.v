(* Restricting the bundled postcomposition β path to an interval endpoint. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ArrowIntervalFormation BinaryPostcompositionComparisons BundledCylinderPullback
  CylinderEndpointPostcompositionCoherences CylinderEndpointProjection CylinderEndpointSpanComputation CylinderPostcomposition
  DirectedPullbackCylinder OrderedTensorBeta OrderedTensorDirectBeta OrderedTensorEta OrderedTensorSources
  Presupposition PullbackLiftCylinderLegs ResultTypeFormation TensorUnit TermFormation UnaryMapEquations.
Import ListNotations.

Section BundledBeta.
Context (side : side) (W E X m p : tm) (which : bool).
Local Definition A := fst (PullbackLiftCylinderLegs.side_inputs side W).
Local Definition B := snd (PullbackLiftCylinderLegs.side_inputs side W).
Local Definition inputs := CylinderEndpointProjection.shape side W I_.
Local Definition V := ordered_tensor_source [A; B].
Local Definition generator := ordered_tensor_generator [A; B].
Local Definition f := bundle_multimap [A; B] E m.
Local Definition post := CylinderPostcomposition.post side W I_.
Local Definition shown := post V E generator f.
Local Definition left := post V X generator (thenm V E X f p).
Local Definition middle := post E X shown p.
Local Definition right := post E X m p.
Local Definition assoc := CylinderEndpointPostcompositionCoherences.binary_assoc_at side W I_ V E X generator f p.
Local Definition beta := bundle_multimap_direct_beta [A; B] E m.
Local Definition posted := CylinderEndpointPostcompositionCoherences.binary_post_eq_at side W I_ E X shown m beta p.
Local Definition at_end := Iend which.

Definition bundled_post_beta_endpoint_span :=
  cylinder_endpoint_span_comparison side W I_ X middle left right assoc posted at_end.
Definition bundled_post_beta_endpoint_assoc :=
  cylinder_endpoint_assoc side W I_ V E X generator f p at_end.
Definition bundled_post_beta_endpoint_post_eq :=
  cylinder_endpoint_post_eq side W I_ E X shown m beta p at_end.

Local Definition eval := fun u => CylinderEndpointProjection.evaluate side W I_ X u at_end.
Local Definition ap := fun u v eq => CylinderEndpointProjection.evaluated_equation side W I_ X u v eq at_end.
Definition bundled_post_beta_endpoint_span_type :=
  eqq W X (eval left) (eval right) (ap left right (bundled_binary_post_beta A B E X m p))
    (unary_map_span W X (eval middle) (eval left) (eval right) (ap middle left assoc) (ap middle right posted)).

Theorem bundled_post_beta_endpoint_computations_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma E star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma m (maps inputs E)) -> derivable Sigma (j_tm Gamma p (mapT E X)) ->
  derivable Sigma (j_tm Gamma bundled_post_beta_endpoint_span bundled_post_beta_endpoint_span_type) /\
  derivable Sigma (j_tm Gamma bundled_post_beta_endpoint_assoc
    (cylinder_endpoint_assoc_type side W I_ V E X generator f p at_end)) /\
  derivable Sigma (j_tm Gamma bundled_post_beta_endpoint_post_eq
    (cylinder_endpoint_post_eq_type side W I_ E X shown m beta p at_end)).
Proof.
  intros registry W_type E_type X_type m_type p_type.
  pose proof (term_context _ _ _ _ W_type) as context.
  destruct (free_arrow_typed Sigma Gamma context) as (I_type & endpoints & _).
  assert (shape : [A; B] = inputs).
  { unfold A, B, inputs, PullbackLiftCylinderLegs.side_inputs. now destruct side. }
  assert (A_type : derivable Sigma (j_tm Gamma A star)).
  { unfold A, PullbackLiftCylinderLegs.side_inputs. destruct side; assumption. }
  assert (B_type : derivable Sigma (j_tm Gamma B star)).
  { unfold B, PullbackLiftCylinderLegs.side_inputs. destruct side; assumption. }
  assert (sources_type : Forall (fun T => derivable Sigma (j_tm Gamma T star)) [A; B]) by now repeat constructor.
  assert (m_binary : derivable Sigma (j_tm Gamma m (maps [A; B] E))) by now rewrite shape.
  pose proof (OrderedTensorEta.ordered_tensor_object_typed Sigma Gamma [A; B] registry context sources_type) as V_type.
  pose proof (ordered_tensor_generator_typed Sigma Gamma [A; B] registry context sources_type) as gen_type.
  pose proof (bundle_multimap_typed Sigma Gamma [A; B] E m registry sources_type E_type m_binary) as f_type.
  pose proof (bundle_multimap_direct_beta_typed Sigma Gamma [A; B] E m registry sources_type E_type m_binary) as beta_type.
  assert (post_shape : forall T R a b, post T R a b = binary_comp A B T R a b).
  { unfold post, A, B, PullbackLiftCylinderLegs.side_inputs. now destruct side. }
  assert (beta_checked : derivable Sigma (j_tm Gamma beta (eqT (maps [A; B] E) shown m))).
  { unfold shown. now rewrite post_shape. }
  destruct (typed_cell_endpoints _ _ _ _ _ _ _ (Logic.proj2 (term_presupposition _ _ _ _ registry beta_checked))) as [shown_type _].
  pose proof (binary_assoc_typed Sigma Gamma A B V E X generator f p registry
    A_type B_type V_type E_type X_type gen_type f_type p_type) as assoc_type.
  pose proof (binary_post_equation_typed Sigma Gamma A B E X shown m beta p registry
    A_type B_type E_type X_type shown_type m_binary beta_checked p_type) as posted_type.
  assert (assoc_shape : assoc = binary_assoc A B V E X generator f p).
  { unfold assoc, A, B, PullbackLiftCylinderLegs.side_inputs. now destruct side. }
  assert (posted_shape : posted = binary_post_equation A B E X shown m beta p).
  { unfold posted, A, B, PullbackLiftCylinderLegs.side_inputs. now destruct side. }
  assert (assoc_checked : derivable Sigma (j_tm Gamma assoc (eqT (maps [A; B] X) middle left))).
  { rewrite assoc_shape. unfold middle, left, shown. now rewrite !post_shape. }
  assert (posted_checked : derivable Sigma (j_tm Gamma posted (eqT (maps [A; B] X) middle right))).
  { rewrite posted_shape. unfold middle, right. now rewrite !post_shape. }
  destruct (typed_cell_endpoints _ _ _ _ _ _ _ (Logic.proj2 (term_presupposition _ _ _ _ registry assoc_checked)))
    as [middle_type left_type].
  destruct (typed_cell_endpoints _ _ _ _ _ _ _ (Logic.proj2 (term_presupposition _ _ _ _ registry posted_checked)))
    as [_ right_type].
  assert (span_shape : equality_span_map inputs X middle left right assoc posted = bundled_binary_post_beta A B E X m p).
  { rewrite <- shape, assoc_shape, posted_shape. unfold middle, left, shown, right. now rewrite !post_shape. }
  change (derivable Sigma (j_tm Gamma generator (maps [A; B] V))) in gen_type.
  rewrite shape in gen_type, shown_type, beta_checked, assoc_checked, posted_checked, middle_type, left_type, right_type.
  pose proof (cylinder_endpoint_span_comparison_typed Sigma Gamma side W I_ X middle left right assoc posted at_end
    registry W_type I_type X_type middle_type left_type right_type assoc_checked posted_checked (endpoints which)) as span_type.
  unfold CylinderEndpointSpanComputation.span_ap_type, CylinderEndpointSpanComputation.inputs in span_type.
  unfold inputs in span_shape. rewrite span_shape in span_type.
  repeat split.
  - exact span_type.
  - exact (cylinder_endpoint_assoc_typed Sigma Gamma side W I_ V E X generator f p at_end
      W_type I_type V_type E_type X_type gen_type f_type p_type (endpoints which)).
  - exact (cylinder_endpoint_post_eq_typed Sigma Gamma side W I_ E X shown m beta p at_end
      W_type I_type E_type X_type shown_type m_type beta_checked p_type (endpoints which)).
Qed.
End BundledBeta.
