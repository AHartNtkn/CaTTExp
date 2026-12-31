(* The first span in the canonical cylinder comparison restricts to an endpoint span. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ArrowIntervalFormation CanonicalCylinderAgreement CanonicalCylinderPostcomposition
  CylinderEndpointSpanComputation DirectedPullbackCylinder Presupposition ResultTypeFormation.

Section Endpoint.
Context (side : side) (W E S X a b A B z w p t l r h : tm) (which : bool).
Local Definition left := CanonicalCylinderAgreement.left side W E X a b z p.
Local Definition right := CanonicalCylinderAgreement.right side W S X A B w t.
Local Definition common := CanonicalCylinderAgreement.wt side W S X A B w t.
Local Definition compare_left := CanonicalCylinderAgreement.compare_left side W E S X a b A B z w p t l r h.
Local Definition right_beta := CanonicalCylinderAgreement.right_beta side W S X A B w t.

Definition canonical_cylinder_agreement_endpoint :=
  cylinder_endpoint_span_comparison side W I_ X common left right compare_left right_beta (Iend which).
Definition canonical_cylinder_agreement_endpoint_type :=
  CylinderEndpointSpanComputation.span_ap_type side W I_ X common left right compare_left right_beta (Iend which).

Lemma canonical_cylinder_agreement_endpoint_data_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma (canonical_cylinder_agreement side W E S X a b A B z w p t l r h)
    (canonical_cylinder_agreement_type side W E S X a b A B z w p t)) ->
  derivable Sigma (j_tm Gamma compare_left (eqT (maps (cylinder_inputs side W) X) common left)) /\
  derivable Sigma (j_tm Gamma right_beta (eqT (maps (cylinder_inputs side W) X) common right)) /\
  derivable Sigma (j_tm Gamma canonical_cylinder_agreement_endpoint canonical_cylinder_agreement_endpoint_type).
Proof.
  intros registry W_type X_type checked.
  destruct (free_arrow_typed Sigma Gamma (term_context _ _ _ _ W_type)) as (I_type & ends & _).
  assert (endpoints : forall s u v,
    derivable Sigma (j_ty Gamma (eqT (maps (cylinder_inputs s W) X) u v)) ->
    derivable Sigma (j_tm Gamma u (maps (cylinder_inputs s W) X)) /\
    derivable Sigma (j_tm Gamma v (maps (cylinder_inputs s W) X))).
  { intros [] u v formed; now apply typed_cell_endpoints in formed. }
  destruct (binary_span_paths_typed Sigma Gamma (cylinder_inputs side W) X common left right compare_left right_beta checked)
    as [left_path right_path].
  split; [exact left_path|]. split; [exact right_path|].
  destruct (endpoints side common left (Logic.proj2 (term_presupposition _ _ _ _ registry left_path))) as [common_type left_type].
  destruct (endpoints side common right (Logic.proj2 (term_presupposition _ _ _ _ registry right_path))) as [_ right_type].
  rewrite CanonicalCylinderPostcomposition.cylinder_input_shape in common_type, left_type, right_type, left_path, right_path.
  exact (cylinder_endpoint_span_comparison_typed Sigma Gamma side W I_ X common left right compare_left right_beta
    (Iend which) registry W_type I_type X_type common_type left_type right_type left_path right_path (ends which)).
Qed.

Theorem canonical_cylinder_agreement_endpoint_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma (canonical_cylinder_agreement side W E S X a b A B z w p t l r h)
    (canonical_cylinder_agreement_type side W E S X a b A B z w p t)) ->
  derivable Sigma (j_tm Gamma canonical_cylinder_agreement_endpoint canonical_cylinder_agreement_endpoint_type).
Proof.
  intros registry W_type X_type checked.
  exact (Logic.proj2 (Logic.proj2 (canonical_cylinder_agreement_endpoint_data_typed Sigma Gamma registry W_type X_type checked))).
Qed.
End Endpoint.
