(* The endpoint paths of the three contractions used by a canonical cylinder comparison. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CanonicalCylinderAgreement CanonicalCylinderEndpointMove
  CanonicalCylinderEndpointNormalization CanonicalCylinderPostcomposition CylinderContractionEndpoint
  CylinderEndpointSpanComputation CylinderEvaluationPostcomposition DirectedPullbackCylinder
  UnaryArrowTransport UnaryCanonicalCylinder.

Local Definition select (which : bool) (start finish : tm) := if which then finish else start.

Section Postcomposed.
Context (side : side) (W E X a b z p : tm) (which : bool).
Local Definition A := CanonicalCylinderPostcomposition.A W E X a p.
Local Definition B := CanonicalCylinderPostcomposition.B W E X b p.
Local Definition new := CanonicalCylinderPostcomposition.new side W E X a b z p.
Local Definition post := CanonicalCylinderPostcomposition.post side W E X a b z p.
Local Definition first := CanonicalCylinderPostcomposition.first side W E X a b z p.
Local Definition second := CanonicalCylinderPostcomposition.second side W E X a b z p.
Local Definition path := canonical_postcomposed_cylinder side W E X a b z p.
Local Definition center := unary_cylinder_part side W X A B new 0.
Local Definition at_end m := CylinderEndpointProjection.evaluate side W I_ X m (Iend which).
Local Definition supplied := select which first second.

Definition postcomposed_endpoint_word :=
  cylinder_endpoint_chain W X (at_end center) (select which A B) (at_end post)
    (unary_cylinder_part side W X A B new (if which then 2 else 1))
    (reverse_map_equality W X (at_end post) (select which A B) supplied).

Local Definition postcomposed_comparison : tm.
Proof.
  let value := eval unfold path, canonical_postcomposed_cylinder in path in
  lazymatch value with
  | unary_cylinder_to_center _ _ _ _ _ _ _ _ _ ?comparison => exact comparison
  end.
Defined.

Definition postcomposed_endpoint_computation :=
  cylinder_contraction_endpoint side W X A B new post first second postcomposed_comparison which.

Local Lemma postcomposed_endpoint_computation_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma path (canonical_postcomposed_cylinder_type side W E X a b z p)) ->
  derivable Sigma (j_tm Gamma postcomposed_endpoint_computation
    (eqq W X (at_end center) (at_end post)
      (CylinderEndpointProjection.evaluated_equation side W I_ X center post path (Iend which))
      postcomposed_endpoint_word)).
Proof.
  intros registry W_type X_type checked.
  exact (checked_cylinder_contraction_endpoint_typed Sigma Gamma side W X A B new post first second
    postcomposed_comparison which registry W_type X_type checked).
Qed.
End Postcomposed.

Section Canonical.
Context (side : side) (W E S X a b A B z w p t l r h : tm) (which : bool).

Local Definition left := CanonicalCylinderAgreement.left side W E X a b z p.
Local Definition right := CanonicalCylinderAgreement.right side W S X A B w t.
Local Definition zp := CanonicalCylinderAgreement.zp side W E X a b z p.
Local Definition wt := CanonicalCylinderAgreement.wt side W S X A B w t.
Local Definition pa := CanonicalCylinderAgreement.pa W E X a p.
Local Definition pb := CanonicalCylinderAgreement.pb W E X b p.
Local Definition tA := CanonicalCylinderAgreement.tA W S X A t.
Local Definition tB := CanonicalCylinderAgreement.tB W S X B t.
Local Definition pz := CanonicalCylinderAgreement.pz side W E X a b z p.
Local Definition tw := CanonicalCylinderAgreement.tw side W S X A B w t.
Local Definition start := CanonicalCylinderEndpointMove.start side W X pa pb tA pz l.
Local Definition finish := CanonicalCylinderEndpointMove.finish side W X pa pb tB pz r.
Local Definition joined := CanonicalCylinderEndpointMove.joined side W X pa pb tA tB pz tw l r h.
Local Definition base_change := CanonicalCylinderAgreement.change_base side W E S X a b A B z w p t l r h.
Local Definition left_beta := CanonicalCylinderAgreement.left_beta side W E X a b z p.
Local Definition right_beta := CanonicalCylinderAgreement.right_beta side W S X A B w t.
Local Definition variable_reflexivity := reflT (maps (cylinder_inputs side W) X) wt.
Local Definition erase := CanonicalCylinderAgreement.erase side W E S X a b A B z w p t l r h.
Local Definition compare_left := CanonicalCylinderAgreement.compare_left side W E S X a b A B z w p t l r h.
Local Definition agreement := canonical_cylinder_agreement side W E S X a b A B z w p t l r h.
Local Definition d := CanonicalCylinderEndpointNormalization.d side W E S X a b A B z w p t l r h which.
Local Definition e := CanonicalCylinderEndpointNormalization.e side W E X a b z p which.
Local Definition f := CanonicalCylinderEndpointNormalization.f side W S X A B w t which.
Local Definition canonical_at_end m := CylinderEndpointProjection.evaluate side W I_ X m (Iend which).
Local Definition V := canonical_at_end wt.
Local Definition U := canonical_at_end zp.
Local Definition L := canonical_at_end left.
Local Definition R := canonical_at_end right.

Definition base_change_endpoint_word :=
  cylinder_endpoint_chain W X V (select which tA tB) U
    (unary_cylinder_part side W X tA tB tw (if which then 2 else 1))
    (reverse_map_equality W X U (select which tA tB) (select which start finish)).
Definition base_change_endpoint_computation :=
  cylinder_contraction_endpoint side W X tA tB tw zp start finish joined which.
Definition left_endpoint_word := postcomposed_endpoint_word side W E X a b z p which.
Definition right_endpoint_word := postcomposed_endpoint_word side W S X A B w t which.
Definition left_endpoint_computation := postcomposed_endpoint_computation side W E X a b z p which.
Definition right_endpoint_computation := postcomposed_endpoint_computation side W S X A B w t which.

Local Opaque eqq unary_cylinder_part unary_cylinder_to_center cylinder_contraction_endpoint
  cylinder_endpoint_chain reverse_map_equality CylinderEndpointProjection.evaluate CylinderEndpointProjection.evaluated_equation.

Theorem canonical_cylinder_contraction_endpoints_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma agreement (canonical_cylinder_agreement_type side W E S X a b A B z w p t)) ->
  derivable Sigma (j_tm Gamma base_change_endpoint_computation (eqq W X V U d base_change_endpoint_word)) /\
  derivable Sigma (j_tm Gamma left_endpoint_computation (eqq W X U L e left_endpoint_word)) /\
  derivable Sigma (j_tm Gamma right_endpoint_computation (eqq W X V R f right_endpoint_word)).
Proof.
  intros registry W_type X_type checked.
  destruct (binary_span_paths_typed Sigma Gamma (cylinder_inputs side W) X wt left right compare_left right_beta checked)
    as [compare_left_typed right_beta_typed].
  destruct (binary_span_paths_typed Sigma Gamma (cylinder_inputs side W) X zp wt left erase left_beta compare_left_typed)
    as [erase_typed left_beta_typed].
  destruct (binary_span_paths_typed Sigma Gamma (cylinder_inputs side W) X wt zp wt base_change variable_reflexivity erase_typed)
    as [base_change_typed _].
  split; [|split].
  - pose proof (checked_cylinder_contraction_endpoint_typed Sigma Gamma side W X tA tB tw zp start finish joined which
      registry W_type X_type base_change_typed) as projected.
    unfold base_change_endpoint_computation, base_change_endpoint_word, V, U, canonical_at_end, select, d,
      CanonicalCylinderEndpointNormalization.d, CanonicalCylinderEndpointNormalization.at_eq,
      CanonicalCylinderEndpointNormalization.ap, CanonicalCylinderEndpointNormalization.end_value,
      CanonicalCylinderEndpointNormalization.base_change, CanonicalCylinderEndpointNormalization.wt,
      CanonicalCylinderEndpointNormalization.zp, CanonicalCylinderAgreement.change_base, canonical_cylinder_endpoint_move.
    unfold cylinder_contraction_endpoint_type, CylinderContractionEndpoint.center, CylinderContractionEndpoint.at_end,
      CylinderContractionEndpoint.to_center, CylinderContractionEndpoint.ap, CylinderContractionEndpoint.beta,
      CylinderContractionEndpoint.pick in projected. cbv zeta in projected.
    exact projected.
  - pose proof (postcomposed_endpoint_computation_typed side W E X a b z p which Sigma Gamma
      registry W_type X_type left_beta_typed) as projected.
    unfold left_endpoint_computation, left_endpoint_word, U, L, canonical_at_end, e,
      CanonicalCylinderEndpointNormalization.e, CanonicalCylinderEndpointNormalization.at_eq,
      CanonicalCylinderEndpointNormalization.ap, CanonicalCylinderEndpointNormalization.end_value,
      CanonicalCylinderEndpointNormalization.zp, CanonicalCylinderEndpointNormalization.left,
      CanonicalCylinderEndpointNormalization.left_beta.
    unfold center, at_end, path in projected.
    exact projected.
  - pose proof (postcomposed_endpoint_computation_typed side W S X A B w t which Sigma Gamma
      registry W_type X_type right_beta_typed) as projected.
    unfold right_endpoint_computation, right_endpoint_word, V, R, canonical_at_end, f,
      CanonicalCylinderEndpointNormalization.f, CanonicalCylinderEndpointNormalization.at_eq,
      CanonicalCylinderEndpointNormalization.ap, CanonicalCylinderEndpointNormalization.end_value,
      CanonicalCylinderEndpointNormalization.wt, CanonicalCylinderEndpointNormalization.right,
      CanonicalCylinderEndpointNormalization.right_beta.
    unfold center, at_end, path in projected.
    exact projected.
Qed.
End Canonical.
