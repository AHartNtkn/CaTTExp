(* Read the directed entry of a left-cone lift using its canonical coordinate paths. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ConeProjectionFormation ContractionReflexivityTyping DirectedArrowEquality DirectedEndpointTransportLaws
  FibrationCommaFormation FibrationUnaryWhiskering JudgmentPresentations LaxCommaCellComponent
  LaxCommaProjectionTransport LaxCommaTransport LiftArrowTransformEquations LiftCarrierFormation PullbackSquarePastingLaws Presupposition ProductProjectionTyping ResultTypeFormation
  PullbackCommaArrowPaths PullbackLiftTotalArrow SphereBridgeTyping TermFormation UnaryMapEquations.
From CaTTExp.Derived Require Import ChiForwardNaturality FibrationCommaTyping.
Import ListNotations.

Section ArrowReadout.
Context (variance : sign) (side : side) (E T u W t z m : tm).
Local Abbreviation L := (Lsg variance side T E u).
Local Abbreviation args := [m; z; t; W].
Local Abbreviation U := (gen L 0).
Local Abbreviation f := (gen L 1).
Local Abbreviation g := (gen L 2).
Local Abbreviation k := (lft L args 0).
Local Definition old_start := thenm W T E t u.
Local Definition new_start := thenm W U E k (thenm U T E f u).
Local Definition new_finish := thenm W U E k g.
Local Definition flat_start := thenm W T E (thenm W U T k f) u.

Definition left_lift_arrow_source_path :=
  let beta := cone_beta L args 1 in
  let posted := term (postc (sphere_map_equation W T (thenm W U T k f) t beta) E u) in
  glue (mH W E) [new_start; flat_start; old_start]
    [(1, 0, assoc3 W U T E k f u); (1, 2, posted)] 0 2.

Definition left_lift_arrow_moved :=
  PullbackLiftTotalArrow.move_lift_leg variance side W E old_start z new_start new_finish
    left_lift_arrow_source_path (cone_beta L args 2) m.

Definition left_lift_arrow_readout_type :=
  eqT (arrv variance side W E new_start new_finish)
    (pre_lift_cell variance side W U E k (thenm U T E f u) g (gen L 3)) left_lift_arrow_moved.

Local Definition h1 := lft L args 1.
Local Definition first := part_at L args 1.
Local Definition first_data := [k; U].
Local Definition second := part_at L args 2.
Local Definition second_data := [h1; k; f; U].
Local Definition carried := carried_ first first_data.
Local Definition drop := drop_ first first_data.
Local Definition natural_source := Lc W U T E k f u carried t h1 drop.
Local Definition source_comparison := pasted_pullback_leg_comparison W U T E k f u carried t h1 drop.
Local Definition natural_arrow := PullbackLiftTotalArrow.move_lift_leg variance side W E old_start z new_start new_finish
  natural_source (cone_beta L args 2) m.
Local Definition readout := lax_comma_projection_transport variance side T E u W t z m.

Definition left_lift_arrow_readout :=
  directed_arrow_equality_chain variance side W E new_start new_finish
    (pre_lift_cell variance side W U E k (thenm U T E f u) g (gen L 3)) natural_arrow
    left_lift_arrow_moved readout
    (directed_endpoint_transport_congruence variance side W E old_start z new_start new_finish
      natural_source (cone_beta L args 2) left_lift_arrow_source_path (cone_beta L args 2) m m
      source_comparison (reflT (eqm W E new_finish z) (cone_beta L args 2))
      (reflT (arrv variance side W E old_start z) m)).

Local Lemma source_comparison_shape :
  pasted_pullback_leg_comparison_type W U T E k f u carried t h1 drop =
  eqq W E new_start old_start natural_source left_lift_arrow_source_path.
Proof.
  unfold pasted_pullback_leg_comparison_type, pasted_pullback_leg, left_lift_arrow_source_path.
  assert (beta_shape : cone_beta L args 1 = span (mH W T) carried (thenm W U T k f) t h1 drop).
  { exact (PullbackCommaArrowPaths.lax_comma_first_beta_span variance side T E u W t z m). }
  rewrite beta_shape.
  reflexivity.
Qed.

Local Lemma readout_shape :
  lax_comma_projection_transport_type variance side T E u W t z m =
  eqT (arrv variance side W E new_start new_finish)
    (pre_lift_cell variance side W U E k (thenm U T E f u) g (gen L 3)) natural_arrow.
Proof.
  unfold natural_arrow.
  assert (beta_shape : cone_beta L args 2 = span (mH W E) (carried_ second second_data)
    new_finish z (lft L args 2) (drop_ second second_data)).
  { exact (PullbackCommaArrowPaths.lax_comma_second_beta_span variance side T E u W t z m). }
  rewrite beta_shape.
  cbv [lax_comma_projection_transport_type LaxCommaProjectionTransport.restricted lax_comma_restricted_arrow
    LaxCommaCellComponent.Q LaxCommaCellComponent.args LaxCommaCellComponent.T LaxCommaCellComponent.a
    LaxCommaCellComponent.b LaxCommaCellComponent.k
    LaxCommaProjectionTransport.A LaxCommaProjectionTransport.B LaxCommaProjectionTransport.moved
    LaxCommaProjectionTransport.T LaxCommaProjectionTransport.a LaxCommaProjectionTransport.b
    LaxCommaProjectionTransport.k LaxCommaProjectionTransport.i LaxCommaProjectionTransport.j
    LaxCommaProjectionTransport.args LaxCommaProjectionTransport.Q lax_comma_moved_arrow LaxCommaTransport.part
    pre_lift_cell first first_data second second_data carried drop h1 natural_source new_start new_finish old_start
    PullbackLiftTotalArrow.move_lift_leg LaxCommaTransport.move_lax].
  destruct variance; reflexivity.
Qed.

Local Opaque thenm.

Local Lemma source_comparison_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma T star) -> derivable Sigma (j_tm Gamma E star) ->
  derivable Sigma (j_tm Gamma u (mapT T E)) ->
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma t (mapT W T)) ->
  derivable Sigma (j_tm Gamma U star) -> derivable Sigma (j_tm Gamma f (mapT U T)) ->
  derivable Sigma (j_tm Gamma k (mapT W U)) ->
  derivable Sigma (j_tm Gamma source_comparison (eqq W E new_start old_start natural_source left_lift_arrow_source_path)).
Proof.
  intros registry T_type E_type u_type W_type t_type U_type f_type k_type.
  destruct (lax_comma_map_components_typed variance side T E u W t z m Sigma Gamma k_type) as (h1_type & _).
  destruct (pull_first_part_drop_typed Sigma Gamma T E u W t z m U k
    registry T_type W_type t_type U_type k_type) as (carried_type & drop_type).
  pose proof (pasted_pullback_leg_comparison_typed Sigma Gamma W U T E k f u carried t h1 drop
    W_type U_type T_type E_type k_type f_type u_type carried_type t_type h1_type drop_type) as source_comparison_typed.
  now rewrite source_comparison_shape in source_comparison_typed.
Qed.

Theorem left_lift_arrow_paths_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma T star) -> derivable Sigma (j_tm Gamma E star) ->
  derivable Sigma (j_tm Gamma u (mapT T E)) ->
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma t (mapT W T)) ->
  derivable Sigma (j_tm Gamma z (mapT W E)) ->
  derivable Sigma (j_tm Gamma m (arrv variance side W E old_start z)) ->
  derivable Sigma (j_tm Gamma left_lift_arrow_source_path (eqm W E new_start old_start)) /\
  derivable Sigma (j_tm Gamma (cone_beta L args 2) (eqm W E new_finish z)).
Proof.
  intros registry T_type E_type u_type W_type t_type z_type m_type.
  destruct (lax_comma_generators_typed Sigma Gamma variance side T E u registry T_type E_type u_type)
    as (U_type & f_type & _).
  destruct (fibration_comma_lift_typed Sigma Gamma variance side T E u W t z m registry
    T_type E_type u_type W_type t_type z_type m_type) as (k_type & _ & finish).
  pose proof (source_comparison_typed Sigma Gamma registry T_type E_type u_type W_type t_type U_type f_type k_type)
    as comparison.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry comparison)) as formed.
  change (derivable Sigma (j_ty Gamma (cell Eq 1 (eqm W E new_start old_start)
    natural_source left_lift_arrow_source_path))) in formed.
  destruct (reflexivity_cell_premises _ _ _ _ _ _ _ formed) as (_ & _ & start & _).
  exact (conj start finish).
Qed.

Theorem left_lift_arrow_readout_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma T star) ->
  derivable Sigma (j_tm Gamma E star) ->
  derivable Sigma (j_tm Gamma u (mapT T E)) ->
  derivable Sigma (j_tm Gamma W star) ->
  derivable Sigma (j_tm Gamma t (mapT W T)) ->
  derivable Sigma (j_tm Gamma z (mapT W E)) ->
  derivable Sigma (j_tm Gamma m (arrv variance side W E old_start z)) ->
  derivable Sigma (j_tm Gamma left_lift_arrow_readout left_lift_arrow_readout_type).
Proof.
  intros registry T_type E_type u_type W_type t_type z_type m_type.
  destruct (lax_comma_generators_typed Sigma Gamma variance side T E u registry T_type E_type u_type)
    as (U_type & f_type & g_type & _).
  destruct (fibration_comma_lift_typed Sigma Gamma variance side T E u W t z m registry
    T_type E_type u_type W_type t_type z_type m_type) as (k_type & _ & finish).
  pose proof (source_comparison_typed Sigma Gamma registry T_type E_type u_type W_type t_type U_type f_type k_type)
    as source_comparison_typed.
  pose proof (lax_comma_projection_transport_typed variance side T E u W t z m Sigma Gamma
    registry T_type E_type u_type W_type t_type z_type m_type) as raw.
  rewrite readout_shape in raw.
  pose proof (thenm_typed Sigma Gamma W T E t u W_type T_type E_type t_type u_type) as old_start_type.
  pose proof (thenm_typed Sigma Gamma U T E f u U_type T_type E_type f_type u_type) as f_u_type.
  pose proof (thenm_typed Sigma Gamma W U E k (thenm U T E f u) W_type U_type E_type k_type f_u_type)
    as new_start_type.
  pose proof (thenm_typed Sigma Gamma W U E k g W_type U_type E_type k_type g_type) as new_finish_type.
  pose proof (LiftArrowTransformEquations.map_path_refl_typed Sigma Gamma W E new_finish z _
    registry finish) as finish_refl.
  pose proof (directed_arrow_refl_typed Sigma Gamma variance side W E old_start z m registry m_type) as arrow_refl.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry source_comparison_typed)) as source_formed.
  change (derivable Sigma (j_ty Gamma (cell Eq 1 (eqm W E new_start old_start)
    natural_source left_lift_arrow_source_path))) in source_formed.
  destruct (reflexivity_cell_premises _ _ _ _ _ _ _ source_formed)
    as (_ & natural_source_typed & normalized_source_typed & _).
  pose proof (directed_endpoint_transport_congruence_typed Sigma Gamma variance side W E old_start z new_start new_finish
    natural_source (cone_beta L args 2) left_lift_arrow_source_path (cone_beta L args 2) m m
    source_comparison (reflT (eqm W E new_finish z) (cone_beta L args 2))
    (reflT (arrv variance side W E old_start z) m)
    W_type E_type old_start_type z_type new_start_type new_finish_type
    natural_source_typed finish normalized_source_typed finish m_type m_type
    source_comparison_typed finish_refl arrow_refl) as transport.
  destruct (LaxCommaProjectionTransport.directed_equality_endpoints Sigma Gamma variance side W E new_start new_finish
    _ _ _ registry raw) as [pre_type moved_type].
  destruct (LaxCommaProjectionTransport.directed_equality_endpoints Sigma Gamma variance side W E new_start new_finish
    _ _ _ registry transport) as [_ final_type].
  exact (directed_arrow_equality_chain_typed Sigma Gamma variance side W E new_start new_finish
    _ _ _ readout _ registry W_type E_type new_start_type new_finish_type pre_type moved_type final_type raw transport).
Qed.
Theorem left_lift_arrow_readout_from_map_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma T star) ->
  derivable Sigma (j_tm Gamma E star) ->
  derivable Sigma (j_tm Gamma u (mapT T E)) ->
  derivable Sigma (j_tm Gamma k (mapT W U)) ->
  derivable Sigma (j_tm Gamma left_lift_arrow_readout left_lift_arrow_readout_type).
Proof.
  intros registry T_type E_type u_type lift.
  apply term_derivation_iff in lift as (ps & row & premises).
  destruct (lift_rule_inputs _ _ _ _ _ _ _ row premises) as (_ & _ & _ & fields).
  destruct (read_left_cone Sigma Gamma variance side E T u W t z m fields)
    as (W_type & t_type & z_type & m_type).
  exact (left_lift_arrow_readout_typed Sigma Gamma registry T_type E_type u_type W_type t_type z_type m_type).
Qed.
End ArrowReadout.
