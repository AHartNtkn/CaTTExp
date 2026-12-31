(* The directed entry of the first composite, read through the reverse cone. *)
From Stdlib Require Import Lia.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import FamilyPullbackCommaTyping FamilyPullbackLifts FibrationCommaFormation FibrationPremiseTyping
  DirectedArrowEquality DirectedEndpointTransportLaws FibrationUnaryWhiskering JudgmentPresentations LiftArrowTransformEquations LiftCarrierFormation LaxCommaProjectionTransport
  ProductProjectionTyping PullbackLiftTotalArrow SelfPullCellCoherences ResidualFormation ResultTypeFormation SelfPullSupportingCoherences TermFormation
  UnaryArrowTransport ContractionReflexivityTyping.
From CaTTExp.Derived Require Import ChiForwardNaturality ChiLeftArrowReadout ChiTriangleArrowPasting FamilyChiRestrictionCone
  FamilyChiRestrictionReverse FamilyChiTriangleCoordinates FibrationCommaTyping MovedArrowPrecomposition.
Import ListNotations.

Section FirstTriangle.
Context (variance : sign) (side : side) (S X t : tm) (G : list tm).
Local Abbreviation E := (part_of G 0).
Local Abbreviation p := (part_of G 1).
Local Abbreviation a := (part_of G 2).
Local Abbreviation T := (FamilyChiTriangleCoordinates.T variance side X G).
Local Abbreviation V := (FamilyChiTriangleCoordinates.V variance side S X t G).
Local Abbreviation h := (FamilyChiTriangleCoordinates.h variance side S X t G).
Local Abbreviation J := (FamilyChiTriangleCoordinates.J variance side S X t G).
Local Abbreviation W := (gen J 0).
Local Abbreviation A := (FamilyChiTriangleCoordinates.A variance side S X t G).
Local Abbreviation forward := (family_chi_restriction_cone variance side S X t G).
Local Abbreviation backward := (family_chi_restriction_reverse variance side S X t G).
Local Abbreviation endpoint := (FamilyChiTriangleCoordinates.endpoint variance side S X t G).
Local Abbreviation c := (FamilyChiTriangleCoordinates.first_end variance side S X t G).
Local Abbreviation z := (gen J 2).
Local Abbreviation w := (gen J 3).
Local Abbreviation t_A := (FamilyChiTriangleCoordinates.reverse_t variance side S X t G).
Local Abbreviation z_A := (FamilyChiTriangleCoordinates.reverse_z variance side S X t G).
Local Abbreviation w_A := (FamilyChiTriangleCoordinates.reverse_w variance side S X t G).
Local Definition reverse_arrow := left_lift_arrow_moved variance side E V endpoint A t_A z_A w_A.
Local Definition old_source := thenm A V E t_A endpoint.
Local Definition carried q := thenm A W E backward q.
Local Definition nested q := thenm W A E forward q.
Local Definition roundtrip := thenm W A W forward backward.
Local Definition flat q := thenm W W E roundtrip q.
Local Definition reassociate q := assoc3 W A W E forward backward q.
Local Definition source_path := left_lift_arrow_source_path variance side E V endpoint A t_A z_A w_A.
Local Definition target_path := cone_beta J [w_A; z_A; t_A; A] 2.
Local Definition whiskered_source := wh W A E forward (carried c) old_source source_path.
Local Definition whiskered_target := wh W A E forward (carried z) z_A target_path.
Local Definition forward_arrow := pre_lift_cell variance side W A E forward old_source z_A w_A.
Local Definition nested_arrow :=
  pre_lift_cell variance side W A E forward (carried c) (carried z) reverse_arrow.
Local Definition whiskered_arrow :=
  PullbackLiftTotalArrow.move_lift_leg variance side W E (nested old_source) (nested z_A)
    (nested (carried c)) (nested (carried z)) whiskered_source whiskered_target forward_arrow.
Local Definition whiskering_comparison :=
  moved_arrow_precomposition variance side W A E forward old_source z_A (carried c) (carried z)
    source_path target_path w_A.

Definition family_chi_first_triangle_reassociated_arrow :=
  chi_triangle_reassociated_arrow variance side W A W E forward backward c z reverse_arrow.

Definition family_chi_first_triangle_arrow_pasting_type :=
  chi_triangle_arrow_pasting_type variance side W A W E forward backward c z w reverse_arrow.

Definition family_chi_first_triangle_arrow_pasting :=
  chi_triangle_arrow_pasting variance side W A W E forward backward c z w reverse_arrow
    (family_chi_reverse_arrow_readout variance side S X t G).

Definition family_chi_first_triangle_whiskered_arrow :=
  PullbackLiftTotalArrow.move_lift_leg variance side W E (nested (carried c)) (nested (carried z)) (flat c) (flat z)
    (reassociate c) (reassociate z) whiskered_arrow.

Definition family_chi_first_triangle_whiskering :=
  lift_transport_arrow_equation variance side W E (nested (carried c)) (nested (carried z)) (flat c) (flat z)
    (reassociate c) (reassociate z) nested_arrow whiskered_arrow whiskering_comparison.

Local Opaque thenm.

Local Lemma triangle_inputs_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma S star) ->
  derivable Sigma (j_tm Gamma t (mapT S X)) ->
  Forall (derivable Sigma) (families_ok Gamma [Fibration X variance side G]) ->
  derivable Sigma (j_tm Gamma E star) /\
  derivable Sigma (j_tm Gamma V star) /\
  derivable Sigma (j_tm Gamma W star) /\
  derivable Sigma (j_tm Gamma A star) /\
  derivable Sigma (j_tm Gamma endpoint (mapT V E)) /\
  derivable Sigma (j_tm Gamma c (mapT W E)) /\
  derivable Sigma (j_tm Gamma z (mapT W E)) /\
  derivable Sigma (j_tm Gamma w (arrv variance side W E c z)) /\
  derivable Sigma (j_tm Gamma forward (mapT W A)) /\
  derivable Sigma (j_tm Gamma backward (mapT A W)).
Proof.
  intros registry X_type S_type t_type family.
  pose proof (fun i => fibration_part_typed Sigma Gamma X variance side G i family) as parts.
  pose proof (parts 0 ltac:(cbv; lia)) as E_type.
  pose proof (parts 1 ltac:(cbv; lia)) as p_type.
  pose proof (parts 2 ltac:(cbv; lia)) as a_type.
  destruct (fibration_comma_typed Sigma Gamma variance side E X p registry E_type X_type p_type) as (T_type & _).
  destruct (family_pullback_comma_typed Sigma Gamma variance side E S X p t registry
    E_type S_type X_type p_type t_type) as (V_type & _ & _ & _ & h_type & _).
  pose proof (thenm_typed Sigma Gamma V T E h a V_type T_type E_type h_type a_type) as endpoint_type.
  destruct (lax_comma_generators_typed Sigma Gamma variance side V E endpoint registry V_type E_type endpoint_type)
    as (W_type & t_J_type & z_type & w_type).
  pose proof (thenm_typed Sigma Gamma W V E (gen J 1) endpoint W_type V_type E_type t_J_type endpoint_type) as c_type.
  destruct (family_chi_restriction_cone_typed variance side S X t G Sigma Gamma registry X_type S_type t_type family)
    as (forward_type & _).
  destruct (family_chi_restriction_reverse_typed variance side S X t G Sigma Gamma registry X_type S_type t_type family)
    as (_ & backward_type).
  destruct (Logic.proj1 (maps_formation_iff Sigma Gamma [A] W)
    (Logic.proj2 (term_presupposition _ _ _ _ registry backward_type))) as (_ & _ & A_source).
  pose proof (Forall_inv A_source) as A_type.
  repeat split; assumption.
Qed.

Theorem family_chi_first_triangle_arrow_pasting_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma S star) ->
  derivable Sigma (j_tm Gamma t (mapT S X)) ->
  Forall (derivable Sigma) (families_ok Gamma [Fibration X variance side G]) ->
  derivable Sigma (j_tm Gamma family_chi_first_triangle_arrow_pasting family_chi_first_triangle_arrow_pasting_type).
Proof.
  intros registry X_type S_type t_type family.
  destruct (triangle_inputs_typed Sigma Gamma registry X_type S_type t_type family)
    as (E_type & _ & W_type & A_type & _ & c_type & z_type & w_type & forward_type & backward_type).
  destruct (family_chi_first_triangle_coordinates_typed variance side S X t G Sigma Gamma registry X_type S_type t_type family)
    as (_ & _ & _ & reverse_readout & _).
  exact (chi_triangle_arrow_pasting_typed variance side W A W E forward backward c z w reverse_arrow
    (family_chi_reverse_arrow_readout variance side S X t G) Sigma Gamma registry W_type A_type W_type E_type
    forward_type backward_type c_type z_type w_type reverse_readout).
Qed.
Local Lemma first_triangle_whiskering_checks Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma S star) ->
  derivable Sigma (j_tm Gamma t (mapT S X)) ->
  Forall (derivable Sigma) (families_ok Gamma [Fibration X variance side G]) ->
  derivable Sigma (j_tm Gamma family_chi_first_triangle_whiskering (eqT (arrv variance side W E (flat c) (flat z))
    family_chi_first_triangle_reassociated_arrow family_chi_first_triangle_whiskered_arrow)) /\
  derivable Sigma (j_tm Gamma whiskered_source (eqm W E (nested (carried c)) (nested old_source))) /\
  derivable Sigma (j_tm Gamma whiskered_target (eqm W E (nested (carried z)) (nested z_A))).
Proof.
  intros registry X_type S_type t_type family.
  destruct (triangle_inputs_typed Sigma Gamma registry X_type S_type t_type family)
    as (E_type & V_type & W_type & A_type & endpoint_type & c_type & z_type & _ & forward_type & backward_type).
  pose proof backward_type as lift.
  change (derivable Sigma (j_tm Gamma (lft J [w_A; z_A; t_A; A] 0) (mapT A W))) in lift.
  apply term_derivation_iff in lift as (ps & row & premises).
  destruct (lift_rule_inputs _ _ _ _ _ _ _ row premises) as (_ & _ & _ & fields).
  destruct (read_left_cone Sigma Gamma variance side E V endpoint A t_A z_A w_A fields)
    as (_ & t_A_type & z_A_type & w_A_type).
  destruct (left_lift_arrow_paths_typed variance side E V endpoint A t_A z_A w_A
    Sigma Gamma registry V_type E_type endpoint_type A_type t_A_type z_A_type w_A_type) as (source_type & target_type).
  pose proof (thenm_typed Sigma Gamma A V E t_A endpoint A_type V_type E_type t_A_type endpoint_type) as old_type.
  pose proof (thenm_typed Sigma Gamma A W E backward c A_type W_type E_type backward_type c_type) as car_c.
  pose proof (thenm_typed Sigma Gamma A W E backward z A_type W_type E_type backward_type z_type) as car_z.
  pose proof (moved_arrow_precomposition_typed Sigma Gamma variance side W A E forward old_source z_A (carried c)
    (carried z) source_path target_path w_A W_type A_type E_type forward_type old_type z_A_type car_c car_z
    source_type target_type w_A_type) as whisker_typed.
  pose proof (thenm_typed Sigma Gamma W A E forward (carried c) W_type A_type E_type forward_type car_c) as nested_c.
  pose proof (thenm_typed Sigma Gamma W A E forward (carried z) W_type A_type E_type forward_type car_z) as nested_z.
  pose proof (thenm_typed Sigma Gamma W A W forward backward W_type A_type W_type forward_type backward_type) as roundtrip_type.
  pose proof (thenm_typed Sigma Gamma W W E roundtrip c W_type W_type E_type roundtrip_type c_type) as flat_c.
  pose proof (thenm_typed Sigma Gamma W W E roundtrip z W_type W_type E_type roundtrip_type z_type) as flat_z.
  pose proof (assoc3_typed Sigma Gamma W A W E forward backward c W_type A_type W_type E_type
    forward_type backward_type c_type) as re_c.
  pose proof (assoc3_typed Sigma Gamma W A W E forward backward z W_type A_type W_type E_type
    forward_type backward_type z_type) as re_z.
  split.
  - exact (lift_transport_arrow_equation_typed Sigma Gamma variance side W E (nested (carried c)) (nested (carried z))
      (flat c) (flat z) (reassociate c) (reassociate z) nested_arrow whiskered_arrow whiskering_comparison
      registry W_type E_type nested_c nested_z flat_c flat_z re_c re_z whisker_typed).
  - split.
    + exact (wh_typed Sigma Gamma W A E forward (carried c) old_source source_path
        registry W_type A_type E_type forward_type car_c old_type source_type).
    + exact (wh_typed Sigma Gamma W A E forward (carried z) z_A target_path
        registry W_type A_type E_type forward_type car_z z_A_type target_type).
Qed.

Theorem family_chi_first_triangle_whiskering_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma S star) ->
  derivable Sigma (j_tm Gamma t (mapT S X)) ->
  Forall (derivable Sigma) (families_ok Gamma [Fibration X variance side G]) ->
  derivable Sigma (j_tm Gamma family_chi_first_triangle_whiskering (eqT (arrv variance side W E (flat c) (flat z))
    family_chi_first_triangle_reassociated_arrow family_chi_first_triangle_whiskered_arrow)).
Proof.
  intros registry X_type S_type t_type family.
  exact (Logic.proj1 (first_triangle_whiskering_checks Sigma Gamma registry X_type S_type t_type family)).
Qed.

Local Definition carried_arrow := pre_lift_cell variance side W W E roundtrip c z w.

Definition family_chi_first_triangle_whiskered_readout :=
  directed_arrow_equality_chain variance side W E (flat c) (flat z) carried_arrow
    family_chi_first_triangle_reassociated_arrow family_chi_first_triangle_whiskered_arrow
    family_chi_first_triangle_arrow_pasting family_chi_first_triangle_whiskering.

Theorem family_chi_first_triangle_whiskered_readout_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma S star) ->
  derivable Sigma (j_tm Gamma t (mapT S X)) ->
  Forall (derivable Sigma) (families_ok Gamma [Fibration X variance side G]) ->
  derivable Sigma (j_tm Gamma family_chi_first_triangle_whiskered_readout
    (eqT (arrv variance side W E (flat c) (flat z)) carried_arrow family_chi_first_triangle_whiskered_arrow)).
Proof.
  intros registry X_type S_type t_type family.
  destruct (triangle_inputs_typed Sigma Gamma registry X_type S_type t_type family)
    as (E_type & _ & W_type & A_type & _ & c_type & z_type & _ & forward_type & backward_type).
  pose proof (thenm_typed Sigma Gamma W A W forward backward W_type A_type W_type forward_type backward_type) as roundtrip_type.
  pose proof (thenm_typed Sigma Gamma W W E roundtrip c W_type W_type E_type roundtrip_type c_type) as flat_c.
  pose proof (thenm_typed Sigma Gamma W W E roundtrip z W_type W_type E_type roundtrip_type z_type) as flat_z.
  pose proof (family_chi_first_triangle_arrow_pasting_typed Sigma Gamma registry X_type S_type t_type family) as first.
  pose proof (family_chi_first_triangle_whiskering_typed Sigma Gamma registry X_type S_type t_type family) as second.
  destruct (LaxCommaProjectionTransport.directed_equality_endpoints Sigma Gamma variance side W E (flat c) (flat z)
    carried_arrow family_chi_first_triangle_reassociated_arrow family_chi_first_triangle_arrow_pasting registry first)
    as (left_type & middle_type).
  destruct (LaxCommaProjectionTransport.directed_equality_endpoints Sigma Gamma variance side W E (flat c) (flat z)
    family_chi_first_triangle_reassociated_arrow family_chi_first_triangle_whiskered_arrow
    family_chi_first_triangle_whiskering registry second) as (_ & right_type).
  exact (directed_arrow_equality_chain_typed Sigma Gamma variance side W E (flat c) (flat z) carried_arrow
    family_chi_first_triangle_reassociated_arrow family_chi_first_triangle_whiskered_arrow
    family_chi_first_triangle_arrow_pasting family_chi_first_triangle_whiskering registry W_type E_type
    flat_c flat_z left_type middle_type right_type first second).
Qed.
Local Abbreviation canonical_source := (FamilyChiTriangleCoordinates.start_path variance side S X t G).
Local Abbreviation canonical_target := (FamilyChiTriangleCoordinates.finish_path variance side S X t G).
Local Abbreviation normalized_source := (family_chi_first_triangle_normalized_source_path variance side S X t G).

Definition family_chi_first_triangle_normalized_arrow :=
  PullbackLiftTotalArrow.move_lift_leg variance side W E (flat c) (flat z) c z
    normalized_source canonical_target family_chi_first_triangle_whiskered_arrow.

Definition family_chi_first_triangle_arrow_normalization :=
  directed_endpoint_transport_congruence variance side W E (flat c) (flat z) c z
    canonical_source canonical_target normalized_source canonical_target carried_arrow
    family_chi_first_triangle_whiskered_arrow
    (family_chi_first_triangle_source_posting variance side S X t G)
    (reflT (eqm W E z (flat z)) canonical_target) family_chi_first_triangle_whiskered_readout.

Theorem family_chi_first_triangle_arrow_normalization_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma S star) ->
  derivable Sigma (j_tm Gamma t (mapT S X)) ->
  Forall (derivable Sigma) (families_ok Gamma [Fibration X variance side G]) ->
  derivable Sigma (j_tm Gamma family_chi_first_triangle_arrow_normalization
    (eqT (arrv variance side W E c z) (family_chi_first_triangle_transported_arrow variance side S X t G)
      family_chi_first_triangle_normalized_arrow)).
Proof.
  intros registry X_type S_type t_type family.
  destruct (triangle_inputs_typed Sigma Gamma registry X_type S_type t_type family)
    as (E_type & _ & W_type & A_type & _ & c_type & z_type & _ & forward_type & backward_type).
  pose proof (thenm_typed Sigma Gamma W A W forward backward W_type A_type W_type forward_type backward_type) as roundtrip_type.
  pose proof (thenm_typed Sigma Gamma W W E roundtrip c W_type W_type E_type roundtrip_type c_type) as flat_c.
  pose proof (thenm_typed Sigma Gamma W W E roundtrip z W_type W_type E_type roundtrip_type z_type) as flat_z.
  pose proof (family_chi_first_triangle_whiskered_readout_typed Sigma Gamma registry X_type S_type t_type family) as whiskered.
  destruct (LaxCommaProjectionTransport.directed_equality_endpoints Sigma Gamma variance side W E (flat c) (flat z)
    carried_arrow family_chi_first_triangle_whiskered_arrow family_chi_first_triangle_whiskered_readout registry whiskered)
    as (carried_type & whiskered_type).
  pose proof (family_chi_first_triangle_source_posting_typed variance side S X t G Sigma Gamma
    registry X_type S_type t_type family) as posting.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry posting)) as source_formed.
  destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ source_formed) as (_ & source_type & normalized_type & _).
  destruct (family_chi_first_triangle_coordinates_typed variance side S X t G Sigma Gamma
    registry X_type S_type t_type family) as (_ & total & _).
  pose proof (reverse_map_equality_typed Sigma Gamma W E (flat z) z _ W_type E_type flat_z z_type total) as target_type.
  pose proof (LiftArrowTransformEquations.map_path_refl_typed Sigma Gamma W E z (flat z) canonical_target registry target_type) as target_refl.
  exact (directed_endpoint_transport_congruence_typed Sigma Gamma variance side W E (flat c) (flat z) c z
    canonical_source canonical_target normalized_source canonical_target carried_arrow
    family_chi_first_triangle_whiskered_arrow _ _ _ W_type E_type flat_c flat_z c_type z_type
    source_type target_type normalized_type target_type carried_type whiskered_type posting target_refl whiskered).
Qed.
End FirstTriangle.
