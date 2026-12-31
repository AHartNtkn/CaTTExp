(* Recover the lax-comma endomorphism from its two coordinates and directed entry. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CanonicalCylinderPostcomposition ConeProjectionFormation
  DirectedArrowEquality FibrationUnaryWhiskering LaxCommaCellComponent LaxCommaProjectionTransport LaxCommaTransport
  ProductProjectionTyping PullbackConeComparison PullbackLiftTotalArrow SelfPullPasteFormation SelfPullSupportingCoherences SphereBridgeTyping
  UnaryArrowTransport UnaryMapEquations.
From CaTTExp.Derived Require Import ChiCommaEndomorphism ChiCommaMorphismEndpoints ChiTriangleTransportCancellation
  FibrationCommaTyping.
Import ListNotations.

Section Return.
Context (variance : sign) (side : side) (V E a k beta_first beta_second directed : tm).
Local Definition J := comma_sg variance side V E a.
Local Definition W := gen J 0.
Local Definition t := gen J 1.
Local Definition z := gen J 2.
Local Definition w := gen J 3.
Local Definition args := [w; z; t; W].
Local Definition old_source := thenm W V E t a.
Local Definition new_source := thenm W W E k old_source.
Local Definition new_target := thenm W W E k z.
Local Definition t_carried := thenm W W V k t.
Local Definition first_part := part_at J args 1.
Local Definition second_part := part_at J args 2.
Local Definition first_carried := carried_ first_part [k; W].
Local Definition first_drop := drop_ first_part [k; W].
Local Definition first :=
  PullbackConeComparison.projection_to_morphism W V t first_carried t_carried first_drop beta_first.
Local Definition second_carried := carried_ second_part [first; k; t; W].
Local Definition second_drop := drop_ second_part [first; k; t; W].
Local Definition second :=
  PullbackConeComparison.projection_to_morphism W E z second_carried new_target second_drop beta_second.
Local Definition start := chi_comma_source_back W W V E k t a t beta_first.
Local Definition finish := reverse_map_equality W E new_target z beta_second.
Local Definition start_forward := Lc W W V E k t a first_carried t first first_drop.
Local Definition finish_forward := span (mH W E) second_carried new_target z second second_drop.
Local Definition carried_arrow := lax_comma_morphism_carried_arrow variance side V E a W t z w k first second.
Local Definition restricted_arrow := pre_lift_cell variance side W W E k old_source z w.
Local Definition moved := lax_comma_moved_arrow variance side V E a W t z w W t z k first second.
Local Definition directed_type := eqT (arrv variance side W E old_source z)
  (PullbackLiftTotalArrow.move_lift_leg variance side W E new_source new_target old_source z start finish restricted_arrow) w.
Local Definition directed_from_move :=
  reverse_transport_readout variance side W E old_source z new_source new_target start_forward finish_forward start finish
    restricted_arrow w directed
    (chi_comma_source_loop W W V E k t a first_carried t first_drop beta_first)
    (chi_comma_target_loop W E second_carried new_target z second_drop beta_second).
Local Definition morphism_entry :=
  directed_arrow_equality_chain variance side W E new_source new_target carried_arrow moved restricted_arrow
    (lax_comma_natural_arrow variance side V E a W t z w W t z k first second) directed_from_move.

Definition chi_comma_return := chi_comma_endomorphism_return variance side V E a [morphism_entry; second; first; k].

Local Opaque thenm assoc3 wh postc glue cone_beta.

Local Lemma moved_shape : moved =
  PullbackLiftTotalArrow.move_lift_leg variance side W E old_source z new_source new_target start_forward finish_forward w.
Proof.
  unfold moved, lax_comma_moved_arrow, LaxCommaTransport.move_lax, old_source, new_source, new_target,
    start_forward, finish_forward, first_carried, second_carried, first_drop, second_drop, first_part, second_part.
  destruct variance; reflexivity.
Qed.

Local Lemma entry_shape :
  lax_comma_directed_morphism_type variance side V E a W t z w k first second =
    eqT (arrv variance side W E new_source new_target) carried_arrow restricted_arrow.
Proof.
  unfold lax_comma_directed_morphism_type, lax_comma_morphism_restricted_arrow, restricted_arrow.
  rewrite LaxCommaProjectionTransport.restricted_cell_type. reflexivity.
Qed.

Theorem chi_comma_return_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma V star) -> derivable Sigma (j_tm Gamma E star) ->
  derivable Sigma (j_tm Gamma a (mapT V E)) -> derivable Sigma (j_tm Gamma k (mapT W W)) ->
  derivable Sigma (j_tm Gamma beta_first (eqm W V t_carried t)) ->
  derivable Sigma (j_tm Gamma beta_second (eqm W E new_target z)) ->
  derivable Sigma (j_tm Gamma directed directed_type) ->
  derivable Sigma (j_tm Gamma chi_comma_return (eqm W W k (id_ob W))).
Proof.
  intros registry V_type E_type a_type k_type beta_first_type beta_second_type directed_checked.
  destruct (lax_comma_generators_typed Sigma Gamma variance side V E a registry V_type E_type a_type)
    as (W_type & t_type & z_type & w_type).
  pose proof (thenm_typed Sigma Gamma W W V k t W_type W_type V_type k_type t_type) as t_carried_type.
  pose proof (thenm_typed Sigma Gamma W W E k z W_type W_type E_type k_type z_type) as new_target_type.
  destruct (pull_first_part_drop_typed Sigma Gamma V E (var 0) W t z (var 0) W k
    registry V_type W_type t_type W_type k_type) as (first_carried_type & first_drop_type).
  pose proof (PullbackConeComparison.projection_to_morphism_typed W Sigma Gamma V t first_carried t_carried first_drop beta_first
    registry W_type V_type t_type first_carried_type t_carried_type first_drop_type beta_first_type) as first_type.
  destruct (pull_second_part_drop_typed Sigma Gamma V E (var 0) W t z (var 0) W t k first
    registry V_type E_type W_type t_type z_type W_type t_type k_type first_type) as (second_carried_type & second_drop_type).
  pose proof (PullbackConeComparison.projection_to_morphism_typed W Sigma Gamma E z second_carried new_target second_drop beta_second
    registry W_type E_type z_type second_carried_type new_target_type second_drop_type beta_second_type) as second_type.
  pose proof (thenm_typed Sigma Gamma W V E t a W_type V_type E_type t_type a_type) as old_source_type.
  pose proof (thenm_typed Sigma Gamma W W E k old_source W_type W_type E_type k_type old_source_type) as new_source_type.
  pose proof (Lc_typed Sigma Gamma W W V E k t a first_carried t first first_drop
    W_type W_type V_type E_type k_type t_type a_type first_carried_type t_type first_type first_drop_type) as source_forward_type.
  pose proof (unary_map_span_typed Sigma Gamma W E second_carried new_target z second second_drop
    registry W_type E_type second_carried_type new_target_type z_type second_type second_drop_type) as target_forward_type.
  pose proof (chi_comma_source_loop_typed Sigma Gamma W W V E k t a first_carried t first_drop beta_first
    W_type W_type V_type E_type k_type t_type a_type first_carried_type t_type first_drop_type beta_first_type) as source_cancel.
  pose proof (chi_comma_target_loop_typed Sigma Gamma W E second_carried new_target z second_drop beta_second
    W_type E_type second_carried_type new_target_type z_type second_drop_type beta_second_type) as target_cancel.
  pose proof (sphere_post_equation_typed Sigma Gamma W V E t_carried t beta_first a registry
    W_type V_type E_type t_carried_type t_type beta_first_type a_type) as posted_beta.
  pose proof (thenm_typed Sigma Gamma W V E t_carried a W_type V_type E_type t_carried_type a_type) as source_flat_type.
  pose proof (reverse_map_equality_typed Sigma Gamma W E (thenm W V E t_carried a) old_source _
    W_type E_type source_flat_type old_source_type posted_beta) as reversed_beta.
  pose proof (assoc3_typed Sigma Gamma W W V E k t a W_type W_type V_type E_type k_type t_type a_type) as associated.
  pose proof (cylinder_endpoint_chain_typed Sigma Gamma W E old_source (thenm W V E t_carried a) new_source _ _
    W_type E_type old_source_type source_flat_type new_source_type reversed_beta associated) as start_type.
  pose proof (reverse_map_equality_typed Sigma Gamma W E new_target z beta_second W_type E_type new_target_type z_type
    beta_second_type) as finish_type.
  pose proof (pre_lift_cell_typed Sigma Gamma variance side W W E k old_source z w registry
    W_type W_type E_type k_type old_source_type z_type w_type) as restriction_type.
  pose proof (reverse_transport_readout_typed variance side W E old_source z new_source new_target
    start_forward finish_forward start finish restricted_arrow w directed _ _ Sigma Gamma registry
    W_type E_type old_source_type z_type new_source_type new_target_type source_forward_type target_forward_type
    start_type finish_type restriction_type directed_checked source_cancel target_cancel) as directed_readout.
  change (derivable Sigma (j_tm Gamma directed_from_move
    (eqT (arrv variance side W E new_source new_target)
      (PullbackLiftTotalArrow.move_lift_leg variance side W E old_source z new_source new_target start_forward finish_forward w)
      restricted_arrow))) in directed_readout.
  rewrite <- moved_shape in directed_readout.
  pose proof (lax_comma_natural_arrow_typed Sigma Gamma variance side V E a W t z w W t z k first second
    registry V_type E_type a_type W_type t_type z_type w_type W_type t_type z_type k_type first_type second_type) as natural.
  destruct (LaxCommaProjectionTransport.directed_equality_endpoints Sigma Gamma variance side W E new_source new_target
    _ _ _ registry natural) as (carried_type & moved_type).
  pose proof (directed_arrow_equality_chain_typed Sigma Gamma variance side W E new_source new_target
    carried_arrow moved restricted_arrow _ _ registry W_type E_type new_source_type new_target_type
    carried_type moved_type restriction_type natural directed_readout) as entry.
  rewrite <- entry_shape in entry.
  exact (chi_comma_endomorphism_from_components_typed variance side V E a Sigma Gamma k first second morphism_entry
    registry V_type E_type a_type k_type first_type second_type entry).
Qed.
End Return.
