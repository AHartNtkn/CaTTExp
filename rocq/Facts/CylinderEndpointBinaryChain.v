(* The two binary spans implementing a path composite restrict to the unary path composite. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import BundledCylinderPullback CanonicalCylinderEndpointNormalization CoherenceSound
  ContractionReflexivity ContractionReflexivityTyping CylinderEndpointProjection CylinderEndpointSpanComputation CylinderEvaluationPostcomposition
  EqualityTelescopeFormation OrderedTensorDirectBeta Presupposition ResultTypeFormation RunSound SubstitutionJudgment
  TermFormation UnaryMapEquations.
Import ListNotations.
Local Abbreviation v := var.
Local Definition chain := cylinder_endpoint_chain.
Local Definition span := unary_map_span.
Local Definition inputs := CylinderEndpointProjection.shape.
Local Definition carrier side W J X := maps (inputs side W J) X.
Local Definition image := CylinderEndpointProjection.evaluate.
Local Definition ap := CylinderEndpointProjection.evaluated_equation.
Local Definition binary_chain side W J X a b c h k :=
  match side with
  | After => BundledCylinderPullback.binary_eq_chain W J X a b c h k
  | Before => BundledCylinderPullback.binary_eq_chain J W X a b c h k
  end.
Local Definition reversal side W J X a b h :=
  equality_span_map (inputs side W J) X a b a h (reflT (carrier side W J X) a).

Local Definition cancellation_parameters :=
  [star; star; mapT (v 0) (v 1); mapT (v 0) (v 1); mapT (v 0) (v 1);
   eqm (v 0) (v 1) (v 2) (v 3); eqm (v 0) (v 1) (v 3) (v 4);
   eqm (v 0) (v 1) (v 2) (v 2); eqm (v 0) (v 1) (v 3) (v 2); eqm (v 0) (v 1) (v 2) (v 4);
   eqq (v 0) (v 1) (v 2) (v 2) (v 7) (reflT (mapT (v 0) (v 1)) (v 2));
   eqq (v 0) (v 1) (v 3) (v 2) (v 8) (span (v 0) (v 1) (v 2) (v 3) (v 2) (v 5) (v 7));
   eqq (v 0) (v 1) (v 2) (v 4) (v 9) (span (v 0) (v 1) (v 3) (v 2) (v 4) (v 8) (v 6))].
Local Definition cancellation_type W X a b c h k actual := eqq W X a c actual (chain W X a b c h k).
Local Definition cancellation W X a b c h k r h_rev h_then_k r_eq h_rev_eq h_then_k_eq :=
  gencoh cancellation_parameters (cancellation_type (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 9))
    [W; X; a; b; c; h; k; r; h_rev; h_then_k; r_eq; h_rev_eq; h_then_k_eq].
Local Lemma empty_context : derivable [] (j_ctx []).
Proof. eapply derive; [apply r_empty|constructor]. Qed.
Local Lemma cancellation_typed Sigma Gamma W X a b c h k r h_rev h_then_k r_eq h_rev_eq h_then_k_eq :
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma a (mapT W X)) -> derivable Sigma (j_tm Gamma b (mapT W X)) -> derivable Sigma (j_tm Gamma c (mapT W X)) ->
  derivable Sigma (j_tm Gamma h (eqm W X a b)) -> derivable Sigma (j_tm Gamma k (eqm W X b c)) ->
  derivable Sigma (j_tm Gamma r (eqm W X a a)) -> derivable Sigma (j_tm Gamma h_rev (eqm W X b a)) ->
  derivable Sigma (j_tm Gamma h_then_k (eqm W X a c)) ->
  derivable Sigma (j_tm Gamma r_eq (eqq W X a a r (reflT (mapT W X) a))) ->
  derivable Sigma (j_tm Gamma h_rev_eq (eqq W X b a h_rev (span W X a b a h r))) ->
  derivable Sigma (j_tm Gamma h_then_k_eq (eqq W X a c h_then_k (span W X b a c h_rev k))) ->
  derivable Sigma (j_tm Gamma (cancellation W X a b c h k r h_rev h_then_k r_eq h_rev_eq h_then_k_eq)
    (cancellation_type W X a b c h k h_then_k)).
Proof.
  intros W_type X_type a_type b_type c_type h_type k_type r_type rev_type chain_type r_eq_type rev_eq_type chain_eq_type.
  set (D := tel_ctx cancellation_parameters).
  set (C := cancellation_type (v 12) (v 11) (v 10) (v 9) (v 8) (v 7) (v 6) (v 3)).
  set (args := [h_then_k_eq; h_rev_eq; r_eq; h_then_k; h_rev; r; k; h; c; b; a; X; W]).
  assert (formed : derivable Sigma (j_ty D C)).
  { change Sigma with ([] ++ Sigma); apply derivable_registry_extension.
    now apply (run_sound [] 50 [] _ empty_context); vm_compute. }
  change (derivable Sigma (j_tm Gamma (coh D C args) (C[^ args]))).
  apply reflexivity_apply_coherence; [exact formed|apply (coherent_b_sound 45); vm_compute; reflexivity|].
  apply substitution_iff; split; [exact (@type_context _ _ _ formed)|].
  repeat (apply arguments_ext_iff; split; [|assumption]).
  apply arguments_empty_iff; exact (@term_context _ _ _ _ W_type).
Qed.

Section BinaryChain.
Context (side : side) (W J X a b c h k j : tm).
Local Definition R := reflT (carrier side W J X) a.
Local Definition rev := reversal side W J X a b h.
Local Definition composite := binary_chain side W J X a b c h k.
Local Definition ev := fun f => image side W J X f j.
Local Definition ev_eq := fun f g eq => ap side W J X f g eq j.
Local Definition r_eq := CanonicalCylinderEndpointNormalization.ap_refl side W J X a j.
Local Definition rev_eq := cylinder_endpoint_span_comparison side W J X a b a h R j.
Local Definition composite_eq := cylinder_endpoint_span_comparison side W J X b a c rev k j.

Definition cylinder_endpoint_binary_chain :=
  cancellation W X (ev a) (ev b) (ev c) (ev_eq a b h) (ev_eq b c k) (ev_eq a a R) (ev_eq b a rev) (ev_eq a c composite)
    r_eq rev_eq composite_eq.
Definition cylinder_endpoint_binary_chain_type :=
  cancellation_type W X (ev a) (ev b) (ev c) (ev_eq a b h) (ev_eq b c k) (ev_eq a c composite).

Local Opaque cancellation.
Theorem cylinder_endpoint_binary_chain_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma J star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma a (carrier side W J X)) -> derivable Sigma (j_tm Gamma b (carrier side W J X)) ->
  derivable Sigma (j_tm Gamma c (carrier side W J X)) ->
  derivable Sigma (j_tm Gamma h (eqT (carrier side W J X) a b)) ->
  derivable Sigma (j_tm Gamma k (eqT (carrier side W J X) b c)) ->
  derivable Sigma (j_tm Gamma j (maps [] J)) ->
  derivable Sigma (j_tm Gamma cylinder_endpoint_binary_chain cylinder_endpoint_binary_chain_type).
Proof.
  intros registry W_type J_type X_type a_type b_type c_type h_type k_type j_type.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry a_type)) as formed.
  assert (R_type : derivable Sigma (j_tm Gamma R (eqT (carrier side W J X) a a))).
  { unfold R. apply (refl_at_typed Sigma Gamma (length (inputs side W J)) (carrier side W J X) a a).
    change (derivable Sigma (j_ty Gamma (eqT (carrier side W J X) a a))).
    now apply equality_type_formation_at_last_gap. }
  pose proof (equality_span_map_typed Sigma Gamma (inputs side W J) X a b a h R registry formed a_type b_type a_type h_type R_type)
    as rev_type.
  pose proof (CanonicalCylinderEndpointNormalization.ap_refl_typed Sigma Gamma side W J X a j W_type J_type X_type a_type j_type)
    as unit_type.
  pose proof (cylinder_endpoint_span_comparison_typed Sigma Gamma side W J X a b a h R j registry W_type J_type X_type
    a_type b_type a_type h_type R_type j_type) as rev_comp.
  pose proof (cylinder_endpoint_span_comparison_typed Sigma Gamma side W J X b a c rev k j registry W_type J_type X_type
    b_type a_type c_type rev_type k_type j_type) as chain_comp.
  assert (shape : composite = equality_span_map (inputs side W J) X b a c rev k) by (unfold composite, rev, reversal, carrier, inputs; destruct side; reflexivity).
  unfold CylinderEndpointSpanComputation.span_ap_type, CylinderEndpointSpanComputation.inputs in chain_comp.
  unfold inputs in shape.
  rewrite <- shape in chain_comp.
  destruct (typed_cell_endpoints _ _ _ _ _ _ _ (Logic.proj2 (term_presupposition _ _ _ _ registry unit_type))) as [r_image _].
  destruct (typed_cell_endpoints _ _ _ _ _ _ _ (Logic.proj2 (term_presupposition _ _ _ _ registry rev_comp))) as [rev_image _].
  destruct (typed_cell_endpoints _ _ _ _ _ _ _ (Logic.proj2 (term_presupposition _ _ _ _ registry chain_comp))) as [chain_image _].
  pose proof (CylinderEndpointProjection.evaluated_equation_typed Sigma Gamma side W J X a b h j W_type J_type X_type
    a_type b_type h_type j_type) as h_image.
  pose proof (CylinderEndpointProjection.evaluated_equation_typed Sigma Gamma side W J X b c k j W_type J_type X_type
    b_type c_type k_type j_type) as k_image.
  destruct (typed_cell_endpoints _ _ _ _ _ _ _ (Logic.proj2 (term_presupposition _ _ _ _ registry h_image))) as [a_image b_image].
  destruct (typed_cell_endpoints _ _ _ _ _ _ _ (Logic.proj2 (term_presupposition _ _ _ _ registry k_image))) as [_ c_image].
  exact (cancellation_typed Sigma Gamma W X (ev a) (ev b) (ev c) (ev_eq a b h) (ev_eq b c k) (ev_eq a a R)
    (ev_eq b a rev) (ev_eq a c composite) r_eq rev_eq composite_eq W_type X_type a_image b_image c_image
    h_image k_image r_image rev_image chain_image unit_type rev_comp chain_comp).
Qed.
End BinaryChain.
