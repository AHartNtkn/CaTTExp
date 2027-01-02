(* Transport a directed generator readout across an equality of carrier maps. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CanonicalCylinderPostcomposition ContractionReflexivityTyping
  CylinderEvaluationPostcomposition DirectedLiftTransportComposition DirectedPrecompositionEquality
  FibrationUnaryWhiskering LaxCommaProjectionTransport LiftArrowTransformEquations Presupposition
  ProductProjectionTyping PullbackLiftTotalArrow RestrictedLiftProjection ResultTypeFormation SphereBridgeTyping.
Import ListNotations.
Local Opaque thenm pre_lift_cell PullbackLiftTotalArrow.move_lift_leg.
Section Readout.
Context (v : sign) (s : side) (W B E f returned a b old_a old_b : tm).
Context (original_arrow first_arrow lambda rho comparison readout : tm).
Local Definition at_g x := thenm W B E returned x.
Local Definition at_f x := thenm W B E f x.
Local Definition move := PullbackLiftTotalArrow.move_lift_leg v s W E.
Local Definition on_g := pre_lift_cell v s W B E returned a b original_arrow.
Local Definition source_move := move old_a old_b (at_g a) (at_g b) lambda rho first_arrow.
Local Definition pre_shift x :=
  PullbackEndpointProjectionPasting.post_path W B E x f returned comparison.
Local Definition ret_l := cylinder_endpoint_chain W E (at_f a) (at_g a) old_a (pre_shift a) lambda.
Local Definition ret_r := cylinder_endpoint_chain W E (at_f b) (at_g b) old_b (pre_shift b) rho.
Local Definition old := pre_lift_cell v s W B E f a b original_arrow.
Local Definition moved_g := move (at_g a) (at_g b) (at_f a) (at_f b) (pre_shift a) (pre_shift b) on_g.
Local Definition moved_readout := move (at_g a) (at_g b) (at_f a) (at_f b) (pre_shift a) (pre_shift b) source_move.
Local Definition pre_compare := directed_precomposition_equality v s W B E f returned comparison a b original_arrow.
Local Definition move_compare := lift_transport_arrow_equation v s W E (at_g a) (at_g b) (at_f a) (at_f b)
  (pre_shift a) (pre_shift b) on_g source_move readout.
Local Definition move_compose :=
  lift_endpoint_transport_composition v s W E old_a old_b (at_g a) (at_g b) (at_f a) (at_f b)
    first_arrow lambda rho (pre_shift a) (pre_shift b).
Definition directed_arrow_at_equal_map := move old_a old_b (at_f a) (at_f b) ret_l ret_r first_arrow.
Definition directed_arrow_at_equal_map_type := eqT (arrv v s W E (at_f a) (at_f b)) old directed_arrow_at_equal_map.
Definition directed_arrow_at_equal_map_comparison :=
  RestrictedLiftProjection.eq_chain v s W E (at_f a) (at_f b) old moved_readout directed_arrow_at_equal_map
    (RestrictedLiftProjection.eq_chain v s W E (at_f a) (at_f b) old moved_g moved_readout pre_compare move_compare)
    move_compose.

Theorem directed_arrow_at_equal_map_comparison_typed Σ Γ :
  definitions_ok Σ -> derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ B star) ->
  derivable Σ (j_tm Γ E star) -> derivable Σ (j_tm Γ f (mapT W B)) ->
  derivable Σ (j_tm Γ returned (mapT W B)) ->
  derivable Σ (j_tm Γ a (mapT B E)) -> derivable Σ (j_tm Γ b (mapT B E)) ->
  derivable Σ (j_tm Γ old_a (mapT W E)) -> derivable Σ (j_tm Γ old_b (mapT W E)) ->
  derivable Σ (j_tm Γ original_arrow (arrv v s B E a b)) ->
  derivable Σ (j_tm Γ first_arrow (arrv v s W E old_a old_b)) ->
  derivable Σ (j_tm Γ lambda (eqm W E (at_g a) old_a)) ->
  derivable Σ (j_tm Γ rho (eqm W E (at_g b) old_b)) ->
  derivable Σ (j_tm Γ comparison (eqm W B f returned)) ->
  derivable Σ (j_tm Γ readout (eqT (arrv v s W E (at_g a) (at_g b)) on_g source_move)) ->
  derivable Σ (j_tm Γ directed_arrow_at_equal_map_comparison directed_arrow_at_equal_map_type).
Proof.
  intros registry Wt Bt Et ft gt atype bt old_at old_bt original_t arrow_t lt rt compare_t readout_t.
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Bt Et ft atype) as fat.
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Bt Et ft bt) as fbt.
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Bt Et gt atype) as gat.
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Bt Et gt bt) as gbt.
  pose proof (sphere_post_equation_typed Σ Γ W B E f returned comparison a registry Wt Bt Et ft gt compare_t atype) as l_ft.
  pose proof (sphere_post_equation_typed Σ Γ W B E f returned comparison b registry Wt Bt Et ft gt compare_t bt) as r_ft.
  pose proof (directed_precomposition_equality_typed Σ Γ v s W B E f returned comparison a b original_arrow
    Wt Bt Et ft gt compare_t atype bt original_t) as e1.
  pose proof (lift_transport_arrow_equation_typed Σ Γ v s W E (at_g a) (at_g b) (at_f a) (at_f b)
    (pre_shift a) (pre_shift b) on_g source_move readout registry Wt Et gat gbt fat fbt l_ft r_ft readout_t) as e2.
  pose proof (lift_endpoint_transport_composition_typed Σ Γ v s W E old_a old_b (at_g a) (at_g b) (at_f a) (at_f b)
    first_arrow lambda rho (pre_shift a) (pre_shift b) Wt Et old_at old_bt gat gbt fat fbt arrow_t lt rt l_ft r_ft)
    as e3.
  pose proof (RestrictedLiftProjection.chain_typed_from_equations v s W Σ Γ E (at_f a) (at_f b)
    old moved_g moved_readout pre_compare move_compare registry Wt Et fat fbt e1 e2) as prefix.
  exact (RestrictedLiftProjection.chain_typed_from_equations v s W Σ Γ E (at_f a) (at_f b)
    old moved_readout directed_arrow_at_equal_map _ move_compose registry Wt Et fat fbt prefix e3).
Qed.
End Readout.
