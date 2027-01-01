(* Recover a lax-comma morphism from its two coordinates and directed entry. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CanonicalCylinderPostcomposition ConeProjectionFormation
  DirectedArrowEquality FibrationUnaryWhiskering LaxCommaCellComponent LaxCommaProjectionTransport LaxCommaTransport
  ProductProjectionTyping PullbackConeComparison PullbackLiftTotalArrow SelfPullPasteFormation SelfPullSupportingCoherences SphereBridgeTyping
  UnaryArrowTransport UnaryMapEquations.
From CaTTExp.Derived Require Import ChiCommaEndomorphism ChiCommaMorphismEndpoints ChiTriangleTransportCancellation
  FibrationCommaTyping.
Import ListNotations.

Section Return.
Context (variance : sign) (side : side) (V E a W u y g k beta_first beta_second directed : tm).
Local Definition J := comma_sg variance side V E a.
Local Definition U := gen J 0.
Local Definition t := gen J 1.
Local Definition z := gen J 2.
Local Definition w := gen J 3.
Local Definition args := [g; y; u; W].
Local Definition old_source := thenm W V E u a.
Local Definition source_of_generator := thenm U V E t a.
Local Definition new_source := thenm W U E k source_of_generator.
Local Definition new_target := thenm W U E k z.
Local Definition t_carried := thenm W U V k t.
Local Definition first_part := part_at J args 1.
Local Definition second_part := part_at J args 2.
Local Definition first_carried := carried_ first_part [k; U].
Local Definition first_drop := drop_ first_part [k; U].
Local Definition first :=
  PullbackConeComparison.projection_to_morphism W V u first_carried t_carried first_drop beta_first.
Local Definition second_carried := carried_ second_part [first; k; t; U].
Local Definition second_drop := drop_ second_part [first; k; t; U].
Local Definition second :=
  PullbackConeComparison.projection_to_morphism W E y second_carried new_target second_drop beta_second.
Local Definition start := chi_comma_source_back W U V E k t a u beta_first.
Local Definition finish := reverse_map_equality W E new_target y beta_second.
Local Definition start_forward := Lc W U V E k t a first_carried u first first_drop.
Local Definition finish_forward := span (mH W E) second_carried new_target y second second_drop.
Local Definition carried_arrow := lax_comma_morphism_carried_arrow variance side V E a W u y g k first second.
Local Definition restricted_arrow := pre_lift_cell variance side W U E k source_of_generator z w.
Local Definition moved := lax_comma_moved_arrow variance side V E a W u y g U t z k first second.
Local Definition directed_cone_type := eqT (arrv variance side W E old_source y)
  (PullbackLiftTotalArrow.move_lift_leg variance side W E new_source new_target old_source y start finish restricted_arrow) g.
Local Definition directed_from_move :=
  reverse_transport_readout variance side W E old_source y new_source new_target start_forward finish_forward start finish
    restricted_arrow g directed
    (chi_comma_source_loop W U V E k t a first_carried u first_drop beta_first)
    (chi_comma_target_loop W E second_carried new_target y second_drop beta_second).
Local Definition morphism_entry :=
  directed_arrow_equality_chain variance side W E new_source new_target carried_arrow moved restricted_arrow
    (lax_comma_natural_arrow variance side V E a W u y g U t z k first second) directed_from_move.

Definition chi_comma_cone_to_map := chi_comma_cone_comparison variance side V E a W u y g [morphism_entry; second; first; k].

Local Opaque thenm assoc3 wh postc glue cone_beta.

Local Lemma moved_shape : moved =
  PullbackLiftTotalArrow.move_lift_leg variance side W E old_source y new_source new_target start_forward finish_forward g.
Proof.
  unfold moved, lax_comma_moved_arrow, LaxCommaTransport.move_lax, PullbackLiftTotalArrow.move_lift_leg,
    old_source, new_source, new_target, source_of_generator, start_forward, finish_forward,
    first_carried, second_carried, first_drop, second_drop, first_part, second_part,
    LaxCommaTransport.part, args, J. reflexivity.
Qed.

Local Lemma entry_shape :
  lax_comma_directed_morphism_type variance side V E a W u y g k first second =
    eqT (arrv variance side W E new_source new_target) carried_arrow restricted_arrow.
Proof.
  unfold lax_comma_directed_morphism_type, lax_comma_morphism_restricted_arrow, restricted_arrow.
  rewrite LaxCommaProjectionTransport.restricted_cell_type.
  unfold carried_arrow, new_source, new_target, source_of_generator, U, t, z, w, J.
  unfold LaxCommaCellComponent.T, LaxCommaCellComponent.a, LaxCommaCellComponent.b, LaxCommaCellComponent.Q.
  reflexivity.
Qed.

Local Lemma chi_comma_fields_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma V star) -> derivable Sigma (j_tm Gamma E star) ->
  derivable Sigma (j_tm Gamma a (mapT V E)) -> derivable Sigma (j_tm Gamma W star) ->
  derivable Sigma (j_tm Gamma u (mapT W V)) -> derivable Sigma (j_tm Gamma y (mapT W E)) ->
  derivable Sigma (j_tm Gamma g (arrv variance side W E old_source y)) ->
  derivable Sigma (j_tm Gamma k (mapT W U)) ->
  derivable Sigma (j_tm Gamma beta_first (eqm W V t_carried u)) ->
  derivable Sigma (j_tm Gamma beta_second (eqm W E new_target y)) ->
  derivable Sigma (j_tm Gamma directed directed_cone_type) ->
  derivable Sigma (j_tm Gamma first (lax_comma_first_morphism_type variance side V E a W u y g k)) /\
  derivable Sigma (j_tm Gamma second (lax_comma_second_morphism_type variance side V E a W u y g k first)) /\
  derivable Sigma (j_tm Gamma morphism_entry (lax_comma_directed_morphism_type variance side V E a W u y g k first second)).
Proof.
  intros registry V_type E_type a_type W_type u_type y_type g_type k_type beta_first_type beta_second_type directed_checked.
  destruct (lax_comma_generators_typed Sigma Gamma variance side V E a registry V_type E_type a_type)
    as (U_type & t_type & z_type & w_type).
  pose proof (thenm_typed Sigma Gamma W U V k t W_type U_type V_type k_type t_type) as t_carried_type.
  pose proof (thenm_typed Sigma Gamma W U E k z W_type U_type E_type k_type z_type) as new_target_type.
  destruct (pull_first_part_drop_typed Sigma Gamma V E (var 0) W u y (var 0) U k
    registry V_type W_type u_type U_type k_type) as (first_carried_type & first_drop_type).
  pose proof (PullbackConeComparison.projection_to_morphism_typed W Sigma Gamma V u first_carried t_carried first_drop beta_first
    registry W_type V_type u_type first_carried_type t_carried_type first_drop_type beta_first_type) as first_type.
  destruct (pull_second_part_drop_typed Sigma Gamma V E (var 0) W u y (var 0) U t k first
    registry V_type E_type W_type u_type y_type U_type t_type k_type first_type) as (second_carried_type & second_drop_type).
  pose proof (PullbackConeComparison.projection_to_morphism_typed W Sigma Gamma E y second_carried new_target second_drop beta_second
    registry W_type E_type y_type second_carried_type new_target_type second_drop_type beta_second_type) as second_type.
  pose proof (thenm_typed Sigma Gamma W V E u a W_type V_type E_type u_type a_type) as old_source_type.
  pose proof (thenm_typed Sigma Gamma U V E t a U_type V_type E_type t_type a_type) as generator_source_type.
  pose proof (thenm_typed Sigma Gamma W U E k source_of_generator W_type U_type E_type k_type generator_source_type)
    as new_source_type.
  pose proof (Lc_typed Sigma Gamma W U V E k t a first_carried u first first_drop
    W_type U_type V_type E_type k_type t_type a_type first_carried_type u_type first_type first_drop_type) as source_forward_type.
  pose proof (unary_map_span_typed Sigma Gamma W E second_carried new_target y second second_drop
    registry W_type E_type second_carried_type new_target_type y_type second_type second_drop_type) as target_forward_type.
  pose proof (chi_comma_source_loop_typed Sigma Gamma W U V E k t a first_carried u first_drop beta_first
    W_type U_type V_type E_type k_type t_type a_type first_carried_type u_type first_drop_type beta_first_type) as source_cancel.
  pose proof (chi_comma_target_loop_typed Sigma Gamma W E second_carried new_target y second_drop beta_second
    W_type E_type second_carried_type new_target_type y_type second_drop_type beta_second_type) as target_cancel.
  pose proof (sphere_post_equation_typed Sigma Gamma W V E t_carried u beta_first a registry
    W_type V_type E_type t_carried_type u_type beta_first_type a_type) as posted_beta.
  pose proof (thenm_typed Sigma Gamma W V E t_carried a W_type V_type E_type t_carried_type a_type) as source_flat_type.
  pose proof (reverse_map_equality_typed Sigma Gamma W E (thenm W V E t_carried a) old_source _
    W_type E_type source_flat_type old_source_type posted_beta) as reversed_beta.
  pose proof (assoc3_typed Sigma Gamma W U V E k t a W_type U_type V_type E_type k_type t_type a_type) as associated.
  pose proof (cylinder_endpoint_chain_typed Sigma Gamma W E old_source (thenm W V E t_carried a) new_source _ _
    W_type E_type old_source_type source_flat_type new_source_type reversed_beta associated) as start_type.
  pose proof (reverse_map_equality_typed Sigma Gamma W E new_target y beta_second W_type E_type new_target_type y_type
    beta_second_type) as finish_type.
  pose proof (pre_lift_cell_typed Sigma Gamma variance side W U E k source_of_generator z w registry
    W_type U_type E_type k_type generator_source_type z_type w_type) as restriction_type.
  pose proof (reverse_transport_readout_typed variance side W E old_source y new_source new_target
    start_forward finish_forward start finish restricted_arrow g directed _ _ Sigma Gamma registry
    W_type E_type old_source_type y_type new_source_type new_target_type source_forward_type target_forward_type
    start_type finish_type restriction_type directed_checked source_cancel target_cancel) as directed_readout.
  change (derivable Sigma (j_tm Gamma directed_from_move
    (eqT (arrv variance side W E new_source new_target)
      (PullbackLiftTotalArrow.move_lift_leg variance side W E old_source y new_source new_target start_forward finish_forward g)
      restricted_arrow))) in directed_readout.
  rewrite <- moved_shape in directed_readout.
  pose proof (lax_comma_natural_arrow_typed Sigma Gamma variance side V E a W u y g U t z k first second
    registry V_type E_type a_type W_type u_type y_type g_type U_type t_type z_type k_type first_type second_type) as natural.
  destruct (LaxCommaProjectionTransport.directed_equality_endpoints Sigma Gamma variance side W E new_source new_target
    _ _ _ registry natural) as (carried_type & moved_type).
  pose proof (directed_arrow_equality_chain_typed Sigma Gamma variance side W E new_source new_target
    carried_arrow moved restricted_arrow _ _ registry W_type E_type new_source_type new_target_type
    carried_type moved_type restriction_type natural directed_readout) as entry.
  rewrite <- entry_shape in entry.
  exact (conj first_type (conj second_type entry)).
Qed.
Theorem chi_comma_cone_to_map_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma V star) -> derivable Sigma (j_tm Gamma E star) ->
  derivable Sigma (j_tm Gamma a (mapT V E)) -> derivable Sigma (j_tm Gamma W star) ->
  derivable Sigma (j_tm Gamma u (mapT W V)) -> derivable Sigma (j_tm Gamma y (mapT W E)) ->
  derivable Sigma (j_tm Gamma g (arrv variance side W E old_source y)) ->
  derivable Sigma (j_tm Gamma k (mapT W U)) ->
  derivable Sigma (j_tm Gamma beta_first (eqm W V t_carried u)) ->
  derivable Sigma (j_tm Gamma beta_second (eqm W E new_target y)) ->
  derivable Sigma (j_tm Gamma directed directed_cone_type) ->
  derivable Sigma (j_tm Gamma chi_comma_cone_to_map (eqm W U (lft J args 0) k)).
Proof.
  intros registry V_type E_type a_type W_type u_type y_type g_type k_type first_beta second_beta arrow.
  destruct (chi_comma_fields_typed Sigma Gamma registry V_type E_type a_type W_type u_type y_type g_type k_type
    first_beta second_beta arrow) as (first_type & second_type & entry_type).
  pose proof (chi_comma_morphism_arguments_typed variance side V E a W u y g Sigma Gamma k first second morphism_entry
    registry V_type E_type a_type k_type first_type second_type entry_type) as fields.
  exact (chi_comma_cone_comparison_typed variance side V E a W u y g Sigma Gamma
    [morphism_entry; second; first; k] registry V_type E_type a_type W_type u_type y_type g_type fields).
Qed.
End Return.

Section Endomorphism.
Context (variance : sign) (side : side) (V E a k beta_first beta_second directed : tm).
Local Definition J0 := comma_sg variance side V E a.
Local Definition U0 := gen J0 0.
Local Abbreviation t0 := (gen J0 1).
Local Abbreviation z0 := (gen J0 2).
Local Abbreviation w0 := (gen J0 3).
Local Abbreviation h0 := (first variance side V E a U0 t0 z0 w0 k beta_first).
Local Abbreviation j0 := (second variance side V E a U0 t0 z0 w0 k beta_first beta_second).
Local Abbreviation m0 := (morphism_entry variance side V E a U0 t0 z0 w0 k beta_first beta_second directed).
Local Definition directed_type := directed_cone_type variance side V E a U0 t0 z0 w0 k beta_first beta_second.
Definition chi_comma_return := chi_comma_endomorphism_return variance side V E a [m0; j0; h0; k].

Theorem chi_comma_return_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma V star) -> derivable Sigma (j_tm Gamma E star) ->
  derivable Sigma (j_tm Gamma a (mapT V E)) -> derivable Sigma (j_tm Gamma k (mapT U0 U0)) ->
  derivable Sigma (j_tm Gamma beta_first (eqm U0 V (thenm U0 U0 V k t0) t0)) ->
  derivable Sigma (j_tm Gamma beta_second (eqm U0 E (thenm U0 U0 E k z0) z0)) ->
  derivable Sigma (j_tm Gamma directed directed_type) ->
  derivable Sigma (j_tm Gamma chi_comma_return (eqm U0 U0 k (id_ob U0))).
Proof.
  intros registry V_type E_type a_type k_type first_beta second_beta arrow.
  destruct (lax_comma_generators_typed Sigma Gamma variance side V E a registry V_type E_type a_type)
    as (U_type & t_type & z_type & w_type).
  destruct (chi_comma_fields_typed variance side V E a U0 t0 z0 w0 k beta_first beta_second directed
    Sigma Gamma registry V_type E_type a_type U_type t_type z_type w_type k_type first_beta second_beta arrow)
    as (first_type & second_type & entry_type).
  exact (chi_comma_endomorphism_from_components_typed variance side V E a Sigma Gamma k h0 j0 m0
    registry V_type E_type a_type k_type first_type second_type entry_type).
Qed.
End Endomorphism.
