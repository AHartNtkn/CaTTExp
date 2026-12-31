(* From agreement of the directed projections to agreement of the binary cylinders. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ArrowIntervalFormation CanonicalCylinderEndpointMove CanonicalCylinderPostcomposition
  ContractionReflexivity CylinderEndpointProjection DirectedPullbackCylinder EqualityTelescopeFormation
  FibrationUnaryWhiskering OrderedTensorDirectBeta PlanarPostcompositionTyping Presupposition ResultTypeFormation UnaryArrowTransport UnaryCanonicalCylinder.

Section Agreement.
Context (side : side) (W E S X : tm) (a b A B z w p t l r h : tm).

Local Definition inputs := cylinder_inputs side W.
Local Definition m := unary_cylinder_part side W E a b z 0.
Local Definition n := unary_cylinder_part side W S A B w 0.
Local Definition left := CylinderEndpointProjection.binary_post side W E X m p.
Local Definition right := CylinderEndpointProjection.binary_post side W S X n t.
Local Definition pa := thenm W E X a p.
Local Definition pb := thenm W E X b p.
Local Definition tA := thenm W S X A t.
Local Definition tB := thenm W S X B t.
Local Definition pz := post_lift_cell Cocart side W E X a b z p.
Local Definition tw := post_lift_cell Cocart side W S X A B w t.
Local Definition zp := unary_cylinder_part side W X pa pb pz 0.
Local Definition wt := unary_cylinder_part side W X tA tB tw 0.
Local Definition moved := move_unary_arrow (gap_at side) W X pa pb tA tB l r pz.

Local Definition left_beta := canonical_postcomposed_cylinder side W E X a b z p.
Local Definition right_beta := canonical_postcomposed_cylinder side W S X A B w t.
Local Definition change_base := canonical_cylinder_endpoint_move side W X pa pb tA tB pz tw l r h.
Local Definition span := equality_span_map inputs X.
Local Definition erase := span wt zp wt change_base (reflT (maps inputs X) wt).
Local Definition compare_left := span zp wt left erase left_beta.

Definition canonical_cylinder_agreement := span wt left right compare_left right_beta.
Definition canonical_cylinder_agreement_type := eqT (maps inputs X) left right.

Theorem canonical_cylinder_agreement_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma E star) ->
  derivable Sigma (j_tm Gamma S star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma a (mapT W E)) -> derivable Sigma (j_tm Gamma b (mapT W E)) ->
  derivable Sigma (j_tm Gamma A (mapT W S)) -> derivable Sigma (j_tm Gamma B (mapT W S)) ->
  derivable Sigma (j_tm Gamma z (cellT side W E a b)) ->
  derivable Sigma (j_tm Gamma w (cellT side W S A B)) ->
  derivable Sigma (j_tm Gamma p (mapT E X)) -> derivable Sigma (j_tm Gamma t (mapT S X)) ->
  derivable Sigma (j_tm Gamma l (eqm W X tA pa)) -> derivable Sigma (j_tm Gamma r (eqm W X tB pb)) ->
  derivable Sigma (j_tm Gamma h (eqT (cellT side W X tA tB) moved tw)) ->
  derivable Sigma (j_tm Gamma canonical_cylinder_agreement canonical_cylinder_agreement_type).
Proof.
  intros registry W_type E_type S_type X_type a_type b_type A_type B_type z_type w_type p_type t_type l_type r_type h_type.
  pose proof (canonical_postcomposed_cylinder_typed side W E X a b z p Sigma Gamma
    registry W_type E_type X_type a_type b_type z_type p_type) as left_eq.
  pose proof (canonical_postcomposed_cylinder_typed side W S X A B w t Sigma Gamma
    registry W_type S_type X_type A_type B_type w_type t_type) as right_eq.
  assert (parts : forall slot x y, derivable Sigma (j_ty Gamma (eqT (maps (cylinder_inputs slot W) X) x y)) ->
    derivable Sigma (j_tm Gamma x (maps (cylinder_inputs slot W) X)) /\
    derivable Sigma (j_tm Gamma y (maps (cylinder_inputs slot W) X))).
  { intros [] x y formed; now apply typed_cell_endpoints in formed. }
  destruct (parts side zp left (Logic.proj2 (term_presupposition _ _ _ _ registry left_eq))) as [zp_type left_type].
  destruct (parts side wt right (Logic.proj2 (term_presupposition _ _ _ _ registry right_eq))) as [wt_type right_type].
  pose proof (ProductProjectionTyping.thenm_typed Sigma Gamma W E X a p W_type E_type X_type a_type p_type) as pa_type.
  pose proof (ProductProjectionTyping.thenm_typed Sigma Gamma W E X b p W_type E_type X_type b_type p_type) as pb_type.
  pose proof (ProductProjectionTyping.thenm_typed Sigma Gamma W S X A t W_type S_type X_type A_type t_type) as tA_type.
  pose proof (ProductProjectionTyping.thenm_typed Sigma Gamma W S X B t W_type S_type X_type B_type t_type) as tB_type.
  pose proof (post_lift_cell_typed Sigma Gamma Cocart side W E X a b z p registry
    W_type E_type X_type a_type b_type z_type p_type) as pz_type.
  pose proof (post_lift_cell_typed Sigma Gamma Cocart side W S X A B w t registry
    W_type S_type X_type A_type B_type w_type t_type) as tw_type.
  pose proof (canonical_cylinder_endpoint_move_typed side W X pa pb tA tB pz tw l r h Sigma Gamma
    registry W_type X_type pa_type pb_type tA_type tB_type pz_type tw_type l_type r_type h_type) as base_eq.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry wt_type)) as formed.
  assert (refl_wt : derivable Sigma (j_tm Gamma (reflT (maps inputs X) wt) (eqT (maps inputs X) wt wt))).
  { unfold reflT. apply (refl_at_typed Sigma Gamma (length inputs) (maps inputs X) wt wt). exact (equality_type_formation_at_last_gap Sigma Gamma _ wt wt formed wt_type wt_type). }
  pose proof (equality_span_map_typed Sigma Gamma inputs X wt zp wt change_base _
    registry formed wt_type zp_type wt_type base_eq refl_wt) as erased.
  pose proof (equality_span_map_typed Sigma Gamma inputs X zp wt left erase left_beta
    registry formed zp_type wt_type left_type erased left_eq) as compared.
  exact (equality_span_map_typed Sigma Gamma inputs X wt left right compare_left right_beta
    registry formed wt_type left_type right_type compared right_eq).
Qed.
End Agreement.
