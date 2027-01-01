(* The first composite agrees with the two generated left-cone maps. *)
From Stdlib Require Import Lia.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ContractionReflexivityTyping CylinderEvaluationPostcomposition PullbackEndpointProjectionPasting PullbackConeComparison LiftArrowTransformEquations FamilyPullbackCommaTyping FamilyPullbackLifts FibrationCommaFormation
  FibrationPremiseTyping FibrationUnaryWhiskering ProductProjectionTyping PullbackFormation PullbackLiftTotalArrow ResidualFormation ResultTypeFormation
  SelfPullCellCoherences SelfPullSupportingCoherences SphereBridgeTyping UnaryArrowTransport.
From CaTTExp.Derived Require Import ChiConeAction ChiConeStructures ChiForwardCoordinateReturn ChiLeftInverse ChiLeftArrowReadout ChiLeftCoordinates ChiLeftRestriction ChiPullbackSection ChiRestrictionCoordinates ChiRestrictionEquation ChiRightCoordinate ChiRightKNormalization ChiTriangleCoordinatePasting ChiPostMapPasting FamilyChiLeftRestriction FamilyChiRestrictionSquareProjection FibrationCommaTyping.
From CaTTExp.Derived Require Import ChiTriangleUpperCoordinates ChiTriangleSourceCoordinates FamilyChiRestrictionCones.
Import ChiTriangleCommaReturn ChiTriangleSourcePosting ChiTriangleSourceReturn ChiTriangleUpperSource FamilyChiRestriction FamilyChiRestrictionCone FamilyChiRestrictionReverse.
Import ListNotations.
Local Abbreviation v := var.

Section Triangle.
Context (variance : sign) (side : side) (S X t : tm) (G : list tm).
Local Definition E := part_of G 0.
Local Definition p := part_of G 1.
Local Definition a := part_of G 2.
Local Definition ell := part_of G 4.
Local Definition P := pull_sg E S X p t.
Local Definition T := comma variance side E X p 0.
Local Definition u := comma variance side E X p 1.
Local Definition V := comma variance side (gen P 0) S (gen P 2) 0.
Local Definition h := pullback_comma_map variance side E S X p t.
Local Definition L := Lsg variance side T E a.
Local Definition J := Lsg variance side V E (thenm V T E h a).
Local Definition H := restricted_chi_right variance side E X p T u a ell V h.
Local Definition Q := family_chi_restriction_pullback variance side S X t G.
Local Definition W := gen J 0.
Local Definition A := gen Q 0.
Local Definition forward := family_chi_restriction_cone variance side S X t G.
Local Definition backward := family_chi_restriction_reverse variance side S X t G.
Local Definition restricted_chi := family_restricted_chi variance side S X t G.
Local Definition restrict_left := family_chi_left_restriction variance side S X t G.
Local Definition old_chi := chosen_chi_forward variance side X G.
Local Definition restrict_right := family_chi_right_restriction variance side S X t G.
Definition family_chi_reverse_through_left := thenm A W (gen L 0) backward restrict_left.
Local Definition roundtrip := thenm W A W forward backward.
Local Definition reverse_t := FamilyChiRestrictionReverse.t_V variance side S X t G.
Local Definition reverse_z := FamilyChiRestrictionReverse.z variance side S X t G.
Local Definition reverse_w := FamilyChiRestrictionReverse.restricted_arrow variance side S X t G.
Local Definition left_t := FamilyChiLeftRestriction.f_old variance side S X t G.
Local Definition left_w := FamilyChiLeftRestriction.w_old variance side S X t G.
Local Definition reverse_beta first := left_coordinate_beta variance side E V (thenm V T E h a)
  first A reverse_t reverse_z reverse_w.
Local Definition chi_beta := chi_first_coordinate variance side E X p V (thenm V T E h u) (thenm V T E h a)
  (pre_lift_cell variance side V T E h u a ell).
Local Definition left_beta first := left_coordinate_beta variance side E T a first W left_t (gen J 2) left_w.

Definition family_chi_first_triangle_comma_coordinate :=
  chi_triangle_coordinate_pasting W A (gen H 0) V forward backward (gen Q 1) restricted_chi (gen H 1) (gen J 1)
    (family_chi_restriction_projection variance side S X t G) (reverse_beta true) chi_beta.
Local Definition old_coordinate := thenm A (gen L 0) T (gen Q 2) (gen L 1).
Local Definition through_left q := thenm A (gen L 0) q.
Local Definition restricted_first := thenm A W T backward left_t.
Local Definition left_first_coordinate := thenm W (gen L 0) T restrict_left (gen L 1).
Local Definition left_total_coordinate := thenm W (gen L 0) E restrict_left (gen L 2).

Definition family_chi_reverse_left_comma_path :=
  chain_three_maps A T
    (through_left T family_chi_reverse_through_left (gen L 1)) (thenm A W T backward left_first_coordinate)
    restricted_first old_coordinate
    (assoc3 A W (gen L 0) T backward restrict_left (gen L 1))
    (wh A W T backward left_first_coordinate left_t (left_beta true))
    (chi_left_forward_coordinate_return A W V T backward (gen J 1) h old_coordinate reverse_t
      (reverse_beta true) (family_chi_coordinate_comparison variance side S X t G)).
Definition family_chi_reverse_left_total_path :=
  chain_three_maps A E
    (through_left E family_chi_reverse_through_left (gen L 2)) (thenm A W E backward left_total_coordinate)
    (thenm A W E backward (gen J 2)) reverse_z
    (assoc3 A W (gen L 0) E backward restrict_left (gen L 2))
    (wh A W E backward left_total_coordinate (gen J 2) (left_beta false))
    (reverse_beta false).
Local Definition reverse_left_comma_type :=
  eqm A T (through_left T family_chi_reverse_through_left (gen L 1)) old_coordinate.
Local Definition reverse_left_total_type :=
  eqm A E (through_left E family_chi_reverse_through_left (gen L 2)) reverse_z.

Local Definition comma_post_start := thenm W V T (thenm W W V roundtrip (gen J 1)) h.
Local Definition comma_post_end := thenm W V T (gen J 1) h.
Local Definition comma_post_corner := FamilyChiRestrictionSquareProjection.over_right variance side S X t G.
Local Definition comma_post_left := FamilyChiRestrictionSquareProjection.over_left variance side S X t G.
Local Definition right_return := FamilyChiRestrictionSquareProjection.return_right variance side S X t G.
Local Definition left_return := family_chi_left_forward_coordinate_return variance side S X t G.
Local Definition pulled_middle := FamilyChiRestrictionSquareProjection.projected_middle variance side S X t G.
Local Definition comma_post_prefix :=
  chi_triangle_comma_posted_prefix W A (gen H 0) V T forward backward (gen Q 1) (gen H 1) (gen J 1) h (reverse_beta true).
Local Definition posted_comma_coordinate :=
  PullbackEndpointProjectionPasting.post_path W V T h (thenm W W V roundtrip (gen J 1)) (gen J 1)
    family_chi_first_triangle_comma_coordinate.
Local Definition comma_via_right :=
  cylinder_endpoint_chain W T comma_post_start comma_post_corner comma_post_end comma_post_prefix right_return.
Definition family_chi_first_triangle_posted_comma_return :=
  cylinder_endpoint_chain W T comma_post_start comma_post_corner comma_post_end comma_post_prefix
    (cylinder_endpoint_chain W T comma_post_corner comma_post_left comma_post_end pulled_middle left_return).
Local Definition comma_posted_comparison :=
  chi_triangle_comma_posted_return_comparison W A (gen H 0) V T forward backward (gen Q 1) restricted_chi (gen H 1)
    (gen J 1) h (family_chi_restriction_projection variance side S X t G) (reverse_beta true) chi_beta.
Local Definition append_prefix :=
  chi_map_paste_congruence W T comma_post_start comma_post_corner comma_post_end comma_post_prefix comma_post_prefix
    right_return (cylinder_endpoint_chain W T comma_post_corner comma_post_left comma_post_end pulled_middle left_return)
    (reflT (eqm W T comma_post_start comma_post_corner) comma_post_prefix)
    (family_chi_first_coordinate_return variance side S X t G).
Definition family_chi_first_triangle_posted_comma_comparison :=
  PullbackConeComparison.square_chain W T comma_post_start comma_post_end posted_comma_coordinate comma_via_right
    family_chi_first_triangle_posted_comma_return comma_posted_comparison append_prefix.
Definition family_chi_first_triangle_posted_comma_comparison_type :=
  eqq W T comma_post_start comma_post_end posted_comma_coordinate family_chi_first_triangle_posted_comma_return.

Definition family_chi_first_triangle_total_coordinate :=
  chi_triangle_coordinate_pasting W A (gen L 0) E forward backward (gen Q 2) restrict_left (gen L 2) (gen J 2)
    (family_chi_restriction_second_projection variance side S X t G) (reverse_beta false) (left_beta false).

Definition family_chi_first_triangle_total_return_paste :=
  chi_triangle_coordinate_return_paste W A (gen L 0) E forward backward (gen Q 2) restrict_left (gen L 2) (gen J 2)
    (family_chi_restriction_second_projection variance side S X t G) (reverse_beta false) (left_beta false).

Definition family_chi_first_triangle_total_return :=
  chi_triangle_coordinate_return W A (gen L 0) E forward backward (gen Q 2) restrict_left (gen L 2) (gen J 2)
    (family_chi_restriction_second_projection variance side S X t G) (reverse_beta false) (left_beta false).

Definition family_chi_first_triangle_total_regrouped_return :=
  chi_triangle_coordinate_regrouped_return W A (gen L 0) E forward backward (gen Q 2) restrict_left (gen L 2) (gen J 2)
    (family_chi_restriction_second_projection variance side S X t G) (reverse_beta false) (left_beta false).

Local Definition total_return_type :=
  eqq W E (gen J 2) (gen J 2) family_chi_first_triangle_total_return_paste (reflT (mapT W E) (gen J 2)).

Local Lemma backward_shape : backward = lft J [reverse_w; reverse_z; reverse_t; A] 0.
Proof. unfold backward, family_chi_restriction_reverse, FamilyChiRestrictionReverse.restricted_L, J. reflexivity. Qed.

Local Lemma left_restriction_shape : restrict_left = lft L [left_w; gen J 2; left_t; W] 0.
Proof.
  unfold restrict_left, family_chi_left_restriction, chi_left_restriction, chi_left_restriction_arguments,
    left_t, left_w, FamilyChiLeftRestriction.f_old, FamilyChiLeftRestriction.w_old,
    FamilyChiLeftRestriction.L, FamilyChiLeftRestriction.W, FamilyChiLeftRestriction.f, FamilyChiLeftRestriction.z,
    FamilyChiLeftRestriction.w, J, W, restricted_chi_left. reflexivity.
Qed.

Local Definition endpoint := thenm V T E h a.
Local Definition first_end := thenm W V E (gen J 1) endpoint.
Local Definition carried_start := thenm W W E roundtrip first_end.
Local Definition carried_finish := thenm W W E roundtrip (gen J 2).
Local Definition flat_start := thenm W V E (thenm W W V roundtrip (gen J 1)) endpoint.
Local Definition posted_path := term (postc (sphere_map_equation W V (thenm W W V roundtrip (gen J 1)) (gen J 1)
  family_chi_first_triangle_comma_coordinate) E endpoint).
Local Definition start_path := ChiRightKNormalization.pair_map_comparison W E first_end flat_start carried_start
  (reverse_map_equality W E flat_start first_end posted_path) (assoc3 W W V E roundtrip (gen J 1) endpoint).
Local Definition finish_path := reverse_map_equality W E carried_finish (gen J 2) family_chi_first_triangle_total_coordinate.
Definition family_chi_first_triangle_total_regrouped_paste :=
  chi_triangle_coordinate_regrouped_paste W A (gen L 0) E forward backward (gen Q 2) restrict_left (gen L 2) (gen J 2)
    (family_chi_restriction_second_projection variance side S X t G) (reverse_beta false) (left_beta false).

Local Definition total_regrouped_return_type :=
  eqq W E (gen J 2) (gen J 2) family_chi_first_triangle_total_regrouped_paste (reflT (mapT W E) (gen J 2)).

Definition family_chi_first_triangle_total_operational_paste :=
  chi_triangle_coordinate_operational_paste W A (gen L 0) E forward backward (gen Q 2) restrict_left (gen L 2) (gen J 2)
    (family_chi_restriction_second_projection variance side S X t G) (reverse_beta false) (left_beta false).

Definition family_chi_first_triangle_total_operational_return :=
  chi_triangle_coordinate_operational_return W A (gen L 0) E forward backward (gen Q 2) restrict_left (gen L 2) (gen J 2)
    (family_chi_restriction_second_projection variance side S X t G) (reverse_beta false) (left_beta false).

Local Definition total_operational_return_type :=
  eqq W E (gen J 2) (gen J 2) family_chi_first_triangle_total_operational_paste (reflT (mapT W E) (gen J 2)).

Definition family_chi_first_triangle_normalized_source_path :=
  chi_triangle_normalized_source_path W V T E roundtrip (gen J 1) h a family_chi_first_triangle_posted_comma_return.

Definition family_chi_first_triangle_source_posting :=
  chi_triangle_source_posting W V T E roundtrip (gen J 1) h a family_chi_first_triangle_comma_coordinate
    family_chi_first_triangle_posted_comma_return family_chi_first_triangle_posted_comma_comparison.

Local Definition source_posting_type :=
  eqq W E first_end carried_start start_path family_chi_first_triangle_normalized_source_path.

Local Definition lower_source_last := assoc3 W V T E (gen J 1) h a.
Definition family_chi_first_triangle_lower_source :=
  chi_triangle_lower_source W A (gen L 0) T E forward (gen Q 2) (gen L 1) left_t restrict_left a first_end
    (family_chi_restriction_second_projection variance side S X t G) (left_beta true) lower_source_last.
Local Definition lower_source_type :=
  chi_triangle_lower_source_type W A (gen L 0) T E forward (gen Q 2) (gen L 1) left_t restrict_left a first_end
    (family_chi_restriction_second_projection variance side S X t G) (left_beta true) lower_source_last.

Definition family_chi_first_triangle_upper_source :=
  chi_triangle_upper_source W A W V T E (gen L 0) forward backward (gen J 1) reverse_t h a (gen Q 2) (gen L 1)
    (gen J 1) (reverse_beta true) (family_chi_coordinate_comparison variance side S X t G) left_return.
Local Definition upper_source_type :=
  chi_triangle_upper_source_type W A W V T E (gen L 0) forward backward (gen J 1) reverse_t h a (gen Q 2) (gen L 1)
    (gen J 1) (reverse_beta true) (family_chi_coordinate_comparison variance side S X t G) left_return.

Local Definition upper_loop_piece :=
  ChiTriangleUpperSource.actual W A W V T E (gen L 0) forward backward (gen J 1) reverse_t h a (gen Q 2) (gen L 1)
    (gen J 1) (reverse_beta true) (family_chi_coordinate_comparison variance side S X t G) left_return.
Local Definition lower_loop_piece :=
  chi_triangle_lower_source_path W A (gen L 0) T E forward (gen Q 2) (gen L 1) left_t restrict_left a first_end
    (family_chi_restriction_second_projection variance side S X t G) (left_beta true) lower_source_last.
Local Definition old_flat := thenm A T E old_coordinate a.
Local Definition old_nested := thenm A (gen L 0) E (gen Q 2) (thenm (gen L 0) T E (gen L 1) a).
Local Definition old_input := thenm W A E forward old_nested.
Local Definition posted_left_return := PullbackEndpointProjectionPasting.post_path W T E a comma_post_left comma_post_end left_return.
Local Definition old_associate := assoc3 W A T E forward old_coordinate a.
Local Definition old_whisker := wh W A E forward old_flat old_nested (assoc3 A (gen L 0) T E (gen Q 2) (gen L 1) a).

Definition family_chi_first_triangle_source_loop :=
  chi_triangle_source_loop W E first_end old_input upper_loop_piece lower_loop_piece.
Definition family_chi_first_triangle_source_return :=
  chi_triangle_source_return W E first_end (thenm W T E left_t a) (thenm W T E comma_post_left a)
    (thenm W A E forward old_flat) old_input lower_source_last posted_left_return old_associate old_whisker
    upper_loop_piece lower_loop_piece family_chi_first_triangle_upper_source family_chi_first_triangle_lower_source.
Local Definition source_return_type :=
  eqq W E first_end first_end family_chi_first_triangle_source_loop (reflT (mapT W E) first_end).

Definition family_chi_first_triangle_transported_arrow :=
  PullbackLiftTotalArrow.move_lift_leg variance side W E carried_start carried_finish first_end (gen J 2)
    start_path finish_path
    (pre_lift_cell variance side W W E roundtrip first_end (gen J 2) (gen J 3)).

Definition family_chi_reverse_arrow_readout :=
  left_lift_arrow_readout variance side E V endpoint A reverse_t reverse_z reverse_w.

Definition family_chi_left_restriction_arrow_readout :=
  left_lift_arrow_readout variance side E T a W left_t (gen J 2) left_w.

Local Lemma transported_arrow_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma A star) ->
  derivable Sigma (j_tm Gamma V star) -> derivable Sigma (j_tm Gamma E star) ->
  derivable Sigma (j_tm Gamma forward (mapT W A)) ->
  derivable Sigma (j_tm Gamma backward (mapT A W)) ->
  derivable Sigma (j_tm Gamma (gen J 1) (mapT W V)) ->
  derivable Sigma (j_tm Gamma (gen J 2) (mapT W E)) ->
  derivable Sigma (j_tm Gamma endpoint (mapT V E)) ->
  derivable Sigma (j_tm Gamma (gen J 3) (arrv variance side W E first_end (gen J 2))) ->
  derivable Sigma (j_tm Gamma family_chi_first_triangle_comma_coordinate
    (eqm W V (thenm W W V roundtrip (gen J 1)) (gen J 1))) ->
  derivable Sigma (j_tm Gamma family_chi_first_triangle_total_coordinate
    (eqm W E (thenm W W E roundtrip (gen J 2)) (gen J 2))) ->
  derivable Sigma (j_tm Gamma family_chi_first_triangle_transported_arrow (arrv variance side W E first_end (gen J 2))).
Proof.
  intros registry W_type A_type V_type E_type forward_type backward_type t_J_type z_J_type restricted_a arrow_type
    comma_path total_path.
  pose proof (thenm_typed Sigma Gamma W A W forward backward W_type A_type W_type forward_type backward_type) as roundtrip_type.
  pose proof (thenm_typed Sigma Gamma W W V roundtrip (gen J 1) W_type W_type V_type roundtrip_type t_J_type)
    as coordinate_type.
  pose proof (thenm_typed Sigma Gamma W W E roundtrip (gen J 2) W_type W_type E_type roundtrip_type z_J_type)
    as finish_type.
  pose proof (thenm_typed Sigma Gamma W V E (gen J 1) endpoint W_type V_type E_type t_J_type restricted_a)
    as first_end_type.
  pose proof (thenm_typed Sigma Gamma W W E roundtrip first_end W_type W_type E_type roundtrip_type first_end_type)
    as start_type.
  pose proof (thenm_typed Sigma Gamma W V E (thenm W W V roundtrip (gen J 1)) endpoint W_type V_type E_type
    coordinate_type restricted_a) as flat_type.
  pose proof (sphere_post_equation_typed Sigma Gamma W V E (thenm W W V roundtrip (gen J 1)) (gen J 1)
    family_chi_first_triangle_comma_coordinate endpoint registry W_type V_type E_type coordinate_type t_J_type
    comma_path restricted_a) as posted.
  pose proof (reverse_map_equality_typed Sigma Gamma W E flat_start first_end posted_path
    W_type E_type flat_type first_end_type posted) as reversed_start.
  pose proof (assoc3_typed Sigma Gamma W W V E roundtrip (gen J 1) endpoint W_type W_type V_type E_type
    roundtrip_type t_J_type restricted_a) as reassociate.
  pose proof (ChiRightKNormalization.pair_map_comparison_typed Sigma Gamma W E first_end flat_start carried_start
    _ _ W_type E_type first_end_type flat_type start_type reversed_start reassociate) as source_type.
  pose proof (reverse_map_equality_typed Sigma Gamma W E carried_finish (gen J 2) family_chi_first_triangle_total_coordinate
    W_type E_type finish_type z_J_type total_path) as target_path.
  pose proof (pre_lift_cell_typed Sigma Gamma variance side W W E roundtrip first_end (gen J 2) (gen J 3)
    registry W_type W_type E_type roundtrip_type first_end_type z_J_type arrow_type) as carried.
  exact (PullbackLiftTotalArrow.move_lift_leg_typed Sigma Gamma variance side W E carried_start carried_finish
    first_end (gen J 2) _ _ _ W_type E_type start_type finish_type first_end_type z_J_type source_type target_path carried).
Qed.

Local Opaque thenm.

Local Lemma posted_comma_return_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma T star) ->
  derivable Sigma (j_tm Gamma comma_posted_comparison
    (eqq W T comma_post_start comma_post_end posted_comma_coordinate comma_via_right)) ->
  derivable Sigma (j_tm Gamma (family_chi_first_coordinate_return variance side S X t G)
    (eqq W T comma_post_corner comma_post_end right_return
      (cylinder_endpoint_chain W T comma_post_corner comma_post_left comma_post_end pulled_middle left_return))) ->
  derivable Sigma (j_tm Gamma family_chi_first_triangle_posted_comma_comparison family_chi_first_triangle_posted_comma_comparison_type).
Proof.
  intros registry W_type T_type posted returned.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry posted)) as formed.
  destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ formed) as (path & source & via_right & _).
  destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ path) as (_ & start_type & finish_type & _).
  destruct (FamilyChiRestrictionSquareProjection.pair_inputs variance side S X t G Sigma Gamma T
    comma_post_start comma_post_corner comma_post_end comma_post_prefix right_return via_right)
    as (_ & corner_type & _ & prefix_type & right_type).
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry returned)) as returned_formed.
  destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ returned_formed) as (_ & _ & return_type & _).
  pose proof (chi_map_paste_congruence_typed Sigma Gamma W T comma_post_start comma_post_corner comma_post_end
    comma_post_prefix comma_post_prefix right_return _ _ _ W_type T_type start_type corner_type finish_type
    prefix_type prefix_type right_type return_type
    (LiftArrowTransformEquations.map_path_refl_typed Sigma Gamma W T comma_post_start comma_post_corner comma_post_prefix
      registry prefix_type) returned) as with_prefix.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry with_prefix)) as prefix_formed.
  destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ prefix_formed) as (_ & _ & actual_return & _).
  exact (PullbackConeComparison.square_chain_typed Sigma Gamma W T comma_post_start comma_post_end posted_comma_coordinate
    comma_via_right family_chi_first_triangle_posted_comma_return comma_posted_comparison append_prefix
    W_type T_type start_type finish_type source via_right actual_return posted with_prefix).
Qed.

Local Lemma reverse_left_projection_paths_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma A star) -> derivable Sigma (j_tm Gamma W star) ->
  derivable Sigma (j_tm Gamma (gen L 0) star) -> derivable Sigma (j_tm Gamma V star) ->
  derivable Sigma (j_tm Gamma T star) -> derivable Sigma (j_tm Gamma E star) ->
  derivable Sigma (j_tm Gamma backward (mapT A W)) ->
  derivable Sigma (j_tm Gamma restrict_left (mapT W (gen L 0))) ->
  derivable Sigma (j_tm Gamma (gen Q 2) (mapT A (gen L 0))) ->
  derivable Sigma (j_tm Gamma (gen L 1) (mapT (gen L 0) T)) ->
  derivable Sigma (j_tm Gamma (gen L 2) (mapT (gen L 0) E)) ->
  derivable Sigma (j_tm Gamma h (mapT V T)) ->
  derivable Sigma (j_tm Gamma (gen J 1) (mapT W V)) ->
  derivable Sigma (j_tm Gamma (gen J 2) (mapT W E)) ->
  derivable Sigma (j_tm Gamma reverse_t (mapT A V)) ->
  derivable Sigma (j_tm Gamma (reverse_beta true) (eqm A V (thenm A W V backward (gen J 1)) reverse_t)) ->
  derivable Sigma (j_tm Gamma (reverse_beta false) (eqm A E (thenm A W E backward (gen J 2)) reverse_z)) ->
  derivable Sigma (j_tm Gamma (left_beta true) (eqm W T left_first_coordinate left_t)) ->
  derivable Sigma (j_tm Gamma (left_beta false) (eqm W E left_total_coordinate (gen J 2))) ->
  derivable Sigma (j_tm Gamma (family_chi_coordinate_comparison variance side S X t G)
    (eqm A T (thenm A V T reverse_t h) old_coordinate)) ->
  derivable Sigma (j_tm Gamma family_chi_reverse_left_comma_path reverse_left_comma_type) /\
  derivable Sigma (j_tm Gamma family_chi_reverse_left_total_path reverse_left_total_type).
Proof.
  intros registry A_type W_type L_type V_type T_type E_type backward_type left_type projection_type t_L_type z_L_type
    h_type t_J_type z_J_type reverse_t_type reverse_first reverse_second left_first left_second coordinate_path.
  pose proof (thenm_typed Sigma Gamma A W (gen L 0) backward restrict_left A_type W_type L_type backward_type left_type)
    as composite_type.
  pose proof (fun X X_type q q_type => thenm_typed Sigma Gamma W (gen L 0) X restrict_left q
    W_type L_type X_type left_type q_type) as on_left.
  pose proof (fun X X_type q q_type => thenm_typed Sigma Gamma A W X backward q A_type W_type X_type backward_type q_type) as on_reverse.
  pose proof (fun X X_type q q_type => thenm_typed Sigma Gamma A (gen L 0) X family_chi_reverse_through_left q
    A_type L_type X_type composite_type q_type) as on_composite.
  pose proof (thenm_typed Sigma Gamma A (gen L 0) T (gen Q 2) (gen L 1) A_type L_type T_type projection_type t_L_type)
    as old_coordinate_type.
  pose proof (thenm_typed Sigma Gamma A (gen L 0) E (gen Q 2) (gen L 2) A_type L_type E_type projection_type z_L_type)
    as old_total_type.
  pose proof (thenm_typed Sigma Gamma W V T (gen J 1) h W_type V_type T_type t_J_type h_type) as left_t_type.
  pose proof (thenm_typed Sigma Gamma A V T (thenm A W V backward (gen J 1)) h A_type V_type T_type
    (on_reverse V V_type _ t_J_type) h_type) as through_comma_type.
  pose proof (thenm_typed Sigma Gamma A V T reverse_t h A_type V_type T_type reverse_t_type h_type) as reverse_comma_type.
  pose proof (assoc3_typed Sigma Gamma A W V T backward (gen J 1) h A_type W_type V_type T_type
    backward_type t_J_type h_type) as outgoing_assoc.
  pose proof (reverse_map_equality_typed Sigma Gamma A T (thenm A V T (thenm A W V backward (gen J 1)) h) restricted_first
    _ A_type T_type through_comma_type (on_reverse T T_type _ left_t_type) outgoing_assoc) as backward_assoc.
  pose proof (sphere_post_equation_typed Sigma Gamma A V T (thenm A W V backward (gen J 1)) reverse_t
    (reverse_beta true) h registry A_type V_type T_type (on_reverse V V_type _ t_J_type) reverse_t_type reverse_first h_type)
    as posted_reverse.
  pose proof (chain_three_maps_typed Sigma Gamma A T restricted_first (thenm A V T (thenm A W V backward (gen J 1)) h)
    (thenm A V T reverse_t h) old_coordinate _ _ _ A_type T_type (on_reverse T T_type _ left_t_type)
    through_comma_type reverse_comma_type old_coordinate_type backward_assoc posted_reverse coordinate_path) as last.
  split.
  - exact (chain_three_maps_typed Sigma Gamma A T (through_left T family_chi_reverse_through_left (gen L 1))
      (thenm A W T backward left_first_coordinate) restricted_first old_coordinate _ _ _ A_type T_type
      (on_composite T T_type _ t_L_type) (on_reverse T T_type _ (on_left T T_type _ t_L_type))
      (on_reverse T T_type _ left_t_type) old_coordinate_type
      (assoc3_typed Sigma Gamma A W (gen L 0) T backward restrict_left (gen L 1) A_type W_type L_type T_type
        backward_type left_type t_L_type)
      (wh_typed Sigma Gamma A W T backward left_first_coordinate left_t (left_beta true)
        registry A_type W_type T_type backward_type (on_left T T_type _ t_L_type) left_t_type left_first) last).
  - exact (chain_three_maps_typed Sigma Gamma A E (through_left E family_chi_reverse_through_left (gen L 2))
      (thenm A W E backward left_total_coordinate) (thenm A W E backward (gen J 2)) reverse_z _ _ _ A_type E_type
      (on_composite E E_type _ z_L_type) (on_reverse E E_type _ (on_left E E_type _ z_L_type))
      (on_reverse E E_type _ z_J_type) old_total_type
      (assoc3_typed Sigma Gamma A W (gen L 0) E backward restrict_left (gen L 2) A_type W_type L_type E_type
        backward_type left_type z_L_type)
      (wh_typed Sigma Gamma A W E backward left_total_coordinate (gen J 2) (left_beta false)
        registry A_type W_type E_type backward_type (on_left E E_type _ z_L_type) z_J_type left_second) reverse_second).
Qed.

Record first_triangle_checks (Sigma : list opaque) (Gamma : list ty) : Prop := {
  total_return_checked : derivable Sigma (j_tm Gamma family_chi_first_triangle_total_return total_return_type);
  comma_coordinate_checked : derivable Sigma (j_tm Gamma family_chi_first_triangle_comma_coordinate
    (eqm W V (thenm W W V roundtrip (gen J 1)) (gen J 1)));
  total_coordinate_checked : derivable Sigma (j_tm Gamma family_chi_first_triangle_total_coordinate
    (eqm W E (thenm W W E roundtrip (gen J 2)) (gen J 2)));
  transported_arrow_checked : derivable Sigma (j_tm Gamma family_chi_first_triangle_transported_arrow (arrv variance side W E first_end (gen J 2)));
  reverse_arrow_readout_checked : derivable Sigma (j_tm Gamma family_chi_reverse_arrow_readout
    (left_lift_arrow_readout_type variance side E V endpoint A reverse_t reverse_z reverse_w));
  left_arrow_readout_checked : derivable Sigma (j_tm Gamma family_chi_left_restriction_arrow_readout
    (left_lift_arrow_readout_type variance side E T a W left_t (gen J 2) left_w));
  posted_comma_checked : derivable Sigma (j_tm Gamma family_chi_first_triangle_posted_comma_comparison family_chi_first_triangle_posted_comma_comparison_type);
  source_posting_checked : derivable Sigma (j_tm Gamma family_chi_first_triangle_source_posting source_posting_type);
  total_regrouped_return_checked : derivable Sigma (j_tm Gamma family_chi_first_triangle_total_regrouped_return total_regrouped_return_type);
  total_operational_return_checked : derivable Sigma (j_tm Gamma family_chi_first_triangle_total_operational_return total_operational_return_type);
  lower_source_checked : derivable Sigma (j_tm Gamma family_chi_first_triangle_lower_source lower_source_type);
  upper_source_checked : derivable Sigma (j_tm Gamma family_chi_first_triangle_upper_source upper_source_type);
  source_return_checked : derivable Sigma (j_tm Gamma family_chi_first_triangle_source_return source_return_type);
  reverse_left_paths_checked : derivable Sigma (j_tm Gamma family_chi_reverse_left_comma_path reverse_left_comma_type) /\
    derivable Sigma (j_tm Gamma family_chi_reverse_left_total_path reverse_left_total_type)
}.

Local Lemma first_triangle_coordinates_and_return_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma S star) ->
  derivable Sigma (j_tm Gamma t (mapT S X)) ->
  Forall (derivable Sigma) (families_ok Gamma [Fibration X variance side G]) ->
  first_triangle_checks Sigma Gamma.
Proof.
  intros registry X_type S_type t_type family.
  pose proof (fun i => fibration_part_typed Sigma Gamma X variance side G i family) as part_type.
  pose proof (part_type 0 ltac:(cbv; lia)) as E_type.
  pose proof (part_type 1 ltac:(cbv; lia)) as p_type.
  pose proof (part_type 2 ltac:(cbv; lia)) as a_type.
  pose proof (part_type 4 ltac:(cbv; lia)) as ell_type.
  destruct (fibration_comma_typed Sigma Gamma variance side E X p registry E_type X_type p_type)
    as (T_type & u_type & _ & _).
  destruct (family_pullback_comma_typed Sigma Gamma variance side E S X p t registry
    E_type S_type X_type p_type t_type) as (V_type & _ & _ & _ & h_type & _).
  pose proof (thenm_typed Sigma Gamma V T E h u V_type T_type E_type h_type u_type) as restricted_u.
  pose proof (thenm_typed Sigma Gamma V T E h a V_type T_type E_type h_type a_type) as restricted_a.
  pose proof (pre_lift_cell_typed Sigma Gamma variance side V T E h u a ell
    registry V_type T_type E_type h_type u_type a_type ell_type) as restricted_ell.
  destruct (lax_comma_generators_typed Sigma Gamma variance side V E (thenm V T E h a) registry V_type E_type restricted_a)
    as (W_type & t_J_type & z_J_type & arrow_type).
  destruct (lax_comma_generators_typed Sigma Gamma variance side T E a registry T_type E_type a_type)
    as (_ & t_L_type & z_L_type & _).
  destruct (chosen_chi_inverse_data_typed variance side X G Sigma Gamma registry X_type family)
    as (L_type & R_type & old_chi_type & _).
  destruct (family_chi_left_restriction_typed variance side S X t G Sigma Gamma registry X_type S_type t_type family)
    as (restrict_left_type & _ & _ & _ & _ & _ & restricted_chi_type & _).
  destruct (family_chi_restriction_pullback_typed variance side S X t G Sigma Gamma registry X_type S_type t_type family)
    as (restrict_right_type & _).
  destruct (chi_right_structure Sigma Gamma variance side E X p V (thenm V T E h u) (thenm V T E h a)
    (pre_lift_cell variance side V T E h u a ell) registry E_type X_type p_type V_type restricted_u restricted_a restricted_ell)
    as (H_signed & H_args).
  pose proof (right_coordinate_typed variance side E X p V _ _ _ Sigma Gamma H_signed) as t_H_type.
  destruct (Logic.proj1 (maps_formation_iff Sigma Gamma [gen H 0] (chosen_chi_right variance side X G))
    (Logic.proj2 (term_presupposition _ _ _ _ registry restrict_right_type))) as (_ & _ & H_source).
  pose proof (Forall_inv H_source) as H_type.
  pose proof (pull_typed Sigma Gamma (gen H 0) (gen L 0) (chosen_chi_right variance side X G) restrict_right old_chi
    registry H_type L_type R_type restrict_right_type old_chi_type) as A_type.
  pose proof (pull_first_projection_typed Sigma Gamma (gen H 0) (gen L 0) (chosen_chi_right variance side X G)
    restrict_right old_chi registry H_type L_type R_type restrict_right_type old_chi_type) as e_type.
  destruct (pull_second_projection_and_cell_typed Sigma Gamma (gen H 0) (gen L 0) (chosen_chi_right variance side X G)
    restrict_right old_chi registry H_type L_type R_type restrict_right_type old_chi_type) as (d_type & _).
  destruct (family_chi_restriction_cone_typed variance side S X t G Sigma Gamma registry X_type S_type t_type family)
    as (forward_type & forward_first & forward_second).
  destruct (family_chi_restriction_reverse_typed variance side S X t G Sigma Gamma registry X_type S_type t_type family)
    as (pullback_coordinate & backward_type).
  destruct (left_lift_coordinate_pair_typed variance side E V (thenm V T E h a) Sigma Gamma A reverse_t reverse_z reverse_w
    registry V_type E_type restricted_a backward_type) as (backward_first & backward_second).
  fold J in backward_first, backward_second.
  rewrite <- backward_shape in backward_first, backward_second.
  pose proof restrict_left_type as left_lift_type. fold restrict_left in left_lift_type. rewrite left_restriction_shape in left_lift_type.
  destruct (left_lift_coordinate_pair_typed variance side E T a Sigma Gamma W left_t (gen J 2) left_w
    registry T_type E_type a_type left_lift_type) as (left_first & left_second).
  fold L in left_first, left_second. rewrite <- left_restriction_shape in left_first, left_second.
  pose proof (chi_first_coordinate_typed variance side E X p V (thenm V T E h u) (thenm V T E h a)
    (pre_lift_cell variance side V T E h u a ell) Sigma Gamma V_type registry H_signed H_args) as chi_first.
  change (derivable Sigma (j_tm Gamma chi_beta
    (eqm W V (thenm W (gen H 0) V restricted_chi (gen H 1)) (gen J 1)))) in chi_first.
  change (derivable Sigma (j_tm Gamma forward (mapT W A))) in forward_type.
  change (derivable Sigma (j_tm Gamma backward (mapT A W))) in backward_type.
  change (derivable Sigma (j_tm Gamma (gen Q 1) (mapT A (gen H 0)))) in e_type.
  change (derivable Sigma (j_tm Gamma restricted_chi (mapT W (gen H 0)))) in restricted_chi_type.
  change (derivable Sigma (j_tm Gamma (gen H 1) (mapT (gen H 0) V))) in t_H_type.
  change (derivable Sigma (j_tm Gamma (gen J 1) (mapT W V))) in t_J_type.
  change (derivable Sigma (j_tm Gamma (family_chi_restriction_projection variance side S X t G)
    (eqm W (gen H 0) (thenm W A (gen H 0) forward (gen Q 1)) restricted_chi))) in forward_first.
  change (derivable Sigma (j_tm Gamma (reverse_beta true) (eqm A V
    (thenm A W V backward (gen J 1)) (thenm A (gen H 0) V (gen Q 1) (gen H 1))))) in backward_first.
  pose proof (chi_triangle_coordinate_pasting_typed Sigma Gamma W A (gen H 0) V forward backward (gen Q 1)
    restricted_chi (gen H 1) (gen J 1) (family_chi_restriction_projection variance side S X t G)
    (reverse_beta true) chi_beta registry W_type A_type H_type V_type forward_type backward_type e_type
    restricted_chi_type t_H_type t_J_type forward_first backward_first chi_first) as comma_path.
  change (derivable Sigma (j_tm Gamma (gen Q 2) (mapT A (gen L 0)))) in d_type.
  change (derivable Sigma (j_tm Gamma restrict_left (mapT W (gen L 0)))) in restrict_left_type.
  change (derivable Sigma (j_tm Gamma (gen L 2) (mapT (gen L 0) E))) in z_L_type.
  change (derivable Sigma (j_tm Gamma (gen J 2) (mapT W E))) in z_J_type.
  change (derivable Sigma (j_tm Gamma (family_chi_restriction_second_projection variance side S X t G)
    (eqm W (gen L 0) (thenm W A (gen L 0) forward (gen Q 2)) restrict_left))) in forward_second.
  change (derivable Sigma (j_tm Gamma (reverse_beta false) (eqm A E
    (thenm A W E backward (gen J 2)) (thenm A (gen L 0) E (gen Q 2) (gen L 2))))) in backward_second.
  change (derivable Sigma (j_tm Gamma (left_beta false)
    (eqm W E (thenm W (gen L 0) E restrict_left (gen L 2)) (gen J 2)))) in left_second.
  pose proof (chi_triangle_coordinate_pasting_typed Sigma Gamma W A (gen L 0) E forward backward (gen Q 2)
    restrict_left (gen L 2) (gen J 2) (family_chi_restriction_second_projection variance side S X t G)
    (reverse_beta false) (left_beta false) registry W_type A_type L_type E_type forward_type backward_type d_type
    restrict_left_type z_L_type z_J_type forward_second backward_second left_second) as total_path.
  destruct (chi_triangle_coordinate_returns_typed Sigma Gamma W A (gen L 0) E forward backward (gen Q 2)
    restrict_left (gen L 2) (gen J 2) (family_chi_restriction_second_projection variance side S X t G)
    (reverse_beta false) (left_beta false) registry W_type A_type L_type E_type forward_type backward_type d_type
    restrict_left_type z_L_type z_J_type forward_second backward_second left_second) as (cancelled & regrouped & operational).
  pose proof (chi_triangle_comma_posted_return_comparison_typed Sigma Gamma W A (gen H 0) V T
    forward backward (gen Q 1) restricted_chi (gen H 1) (gen J 1) h
    (family_chi_restriction_projection variance side S X t G) (reverse_beta true) chi_beta
    registry W_type A_type H_type V_type T_type forward_type backward_type e_type restricted_chi_type
    t_H_type t_J_type h_type forward_first backward_first chi_first) as posted.
  pose proof (family_chi_first_coordinate_return_typed variance side S X t G Sigma Gamma registry
    X_type S_type t_type family) as returned.
  pose proof (posted_comma_return_typed Sigma Gamma registry W_type T_type posted returned) as normalized.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry normalized)) as formed.
  destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ formed) as (_ & _ & normalized_path & _).
  pose proof (thenm_typed Sigma Gamma W A W forward backward W_type A_type W_type forward_type backward_type)
    as roundtrip_type.
  pose proof (thenm_typed Sigma Gamma W V T (gen J 1) h W_type V_type T_type t_J_type h_type) as left_t_type.
  pose proof (thenm_typed Sigma Gamma W V E (gen J 1) endpoint W_type V_type E_type t_J_type restricted_a) as first_end_type.
  pose proof (assoc3_typed Sigma Gamma W V T E (gen J 1) h a W_type V_type T_type E_type t_J_type h_type a_type)
    as last_path.
  change (derivable Sigma (j_tm Gamma (left_beta true) (eqm W T (thenm W (gen L 0) T restrict_left (gen L 1)) left_t)))
    in left_first.
  pose proof (chi_triangle_lower_source_typed Sigma Gamma W A (gen L 0) T E forward (gen Q 2) (gen L 1) left_t restrict_left a
    first_end (family_chi_restriction_second_projection variance side S X t G) (left_beta true) lower_source_last
    registry W_type A_type L_type T_type E_type forward_type d_type t_L_type left_t_type restrict_left_type a_type
    first_end_type forward_second left_first last_path) as lower_source.
  destruct (FamilyChiRestrictionSquareProjection.pair_inputs variance side S X t G Sigma Gamma T
    comma_post_start comma_post_corner comma_post_end comma_post_prefix _
    normalized_path) as (_ & _ & _ & _ & tail_typed).
  destruct (FamilyChiRestrictionSquareProjection.pair_inputs variance side S X t G Sigma Gamma T
    comma_post_corner comma_post_left comma_post_end pulled_middle left_return tail_typed)
    as (_ & _ & _ & _ & left_return_typed).
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry backward_first)) as backward_formed.
  destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ backward_formed) as (_ & _ & reverse_t_type & _).
  pose proof (chi_triangle_upper_source_typed Sigma Gamma W A W V T E (gen L 0) forward backward (gen J 1)
    reverse_t h a (gen Q 2) (gen L 1) (gen J 1) (reverse_beta true)
    (family_chi_coordinate_comparison variance side S X t G) left_return registry
    W_type A_type W_type V_type T_type E_type L_type forward_type backward_type t_J_type reverse_t_type h_type a_type
    d_type t_L_type t_J_type backward_first pullback_coordinate left_return_typed) as upper_source.
  pose proof (thenm_typed Sigma Gamma A (gen L 0) T (gen Q 2) (gen L 1) A_type L_type T_type d_type t_L_type)
    as old_coordinate_type.
  pose proof (thenm_typed Sigma Gamma A T E old_coordinate a A_type T_type E_type old_coordinate_type a_type) as old_flat_type.
  pose proof (thenm_typed Sigma Gamma (gen L 0) T E (gen L 1) a L_type T_type E_type t_L_type a_type) as old_L_type.
  pose proof (thenm_typed Sigma Gamma A (gen L 0) E (gen Q 2) (thenm (gen L 0) T E (gen L 1) a)
    A_type L_type E_type d_type old_L_type) as old_nested_type.
  pose proof (thenm_typed Sigma Gamma W A E forward old_nested W_type A_type E_type forward_type old_nested_type) as old_input_type.
  pose proof (thenm_typed Sigma Gamma W A E forward old_flat W_type A_type E_type forward_type old_flat_type) as old_whiskered_type.
  pose proof (assoc3_typed Sigma Gamma A (gen L 0) T E (gen Q 2) (gen L 1) a A_type L_type T_type E_type d_type t_L_type a_type)
    as old_reverse_assoc.
  pose proof (wh_typed Sigma Gamma W A E forward old_flat old_nested _
    registry W_type A_type E_type forward_type old_flat_type old_nested_type old_reverse_assoc) as old_whisker_type.
  pose proof (assoc3_typed Sigma Gamma W A T E forward old_coordinate a W_type A_type T_type E_type forward_type
    old_coordinate_type a_type) as old_associate_type.
  pose proof (thenm_typed Sigma Gamma W A T forward old_coordinate W_type A_type T_type forward_type old_coordinate_type)
    as over_left_type.
  pose proof (thenm_typed Sigma Gamma W T E comma_post_left a W_type T_type E_type over_left_type a_type)
    as posted_old_type.
  pose proof (thenm_typed Sigma Gamma W T E left_t a W_type T_type E_type left_t_type a_type) as posted_left_type.
  pose proof (sphere_post_equation_typed Sigma Gamma W T E comma_post_left comma_post_end left_return a
    registry W_type T_type E_type over_left_type left_t_type left_return_typed a_type) as posted_return_type.
  pose proof (chi_triangle_source_return_typed Sigma Gamma W E first_end (thenm W T E left_t a)
    (thenm W T E comma_post_left a) (thenm W A E forward old_flat) old_input lower_source_last posted_left_return
    old_associate old_whisker upper_loop_piece lower_loop_piece family_chi_first_triangle_upper_source
    family_chi_first_triangle_lower_source registry W_type E_type first_end_type posted_left_type posted_old_type
    old_whiskered_type old_input_type last_path posted_return_type old_associate_type old_whisker_type upper_source lower_source)
    as source_return.
  constructor.
  - exact cancelled.
  - exact comma_path.
  - exact total_path.
  - exact (transported_arrow_typed Sigma Gamma registry W_type A_type V_type E_type forward_type backward_type
      t_J_type z_J_type restricted_a arrow_type comma_path total_path).
  - exact (left_lift_arrow_readout_from_map_typed variance side E V endpoint A reverse_t reverse_z reverse_w
      Sigma Gamma registry V_type E_type restricted_a backward_type).
  - exact (left_lift_arrow_readout_from_map_typed variance side E T a W left_t (gen J 2) left_w
      Sigma Gamma registry T_type E_type a_type left_lift_type).
  - exact normalized.
  - exact (chi_triangle_source_posting_typed Sigma Gamma W V T E roundtrip (gen J 1) h a
      family_chi_first_triangle_comma_coordinate family_chi_first_triangle_posted_comma_return
      family_chi_first_triangle_posted_comma_comparison registry W_type V_type T_type E_type roundtrip_type
      t_J_type h_type a_type comma_path normalized_path normalized).
  - exact regrouped.
  - exact operational.
  - exact lower_source.
  - exact upper_source.
  - exact source_return.
  - exact (reverse_left_projection_paths_typed Sigma Gamma registry A_type W_type L_type V_type T_type E_type
      backward_type restrict_left_type d_type t_L_type z_L_type h_type t_J_type z_J_type reverse_t_type
      backward_first backward_second left_first left_second pullback_coordinate).
Qed.

Theorem family_chi_first_triangle_coordinates_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma S star) ->
  derivable Sigma (j_tm Gamma t (mapT S X)) ->
  Forall (derivable Sigma) (families_ok Gamma [Fibration X variance side G]) ->
  derivable Sigma (j_tm Gamma family_chi_first_triangle_comma_coordinate
    (eqm W V (thenm W W V roundtrip (gen J 1)) (gen J 1))) /\
  derivable Sigma (j_tm Gamma family_chi_first_triangle_total_coordinate
    (eqm W E (thenm W W E roundtrip (gen J 2)) (gen J 2))) /\
  derivable Sigma (j_tm Gamma family_chi_first_triangle_transported_arrow (arrv variance side W E first_end (gen J 2))) /\
  derivable Sigma (j_tm Gamma family_chi_reverse_arrow_readout
    (left_lift_arrow_readout_type variance side E V endpoint A reverse_t reverse_z reverse_w)) /\
  derivable Sigma (j_tm Gamma family_chi_left_restriction_arrow_readout
    (left_lift_arrow_readout_type variance side E T a W left_t (gen J 2) left_w)).
Proof.
  intros registry X_type S_type t_type family.
  pose proof (first_triangle_coordinates_and_return_typed Sigma Gamma registry X_type S_type t_type family) as checks.
  exact (conj (comma_coordinate_checked _ _ checks) (conj (total_coordinate_checked _ _ checks)
    (conj (transported_arrow_checked _ _ checks) (conj (reverse_arrow_readout_checked _ _ checks)
      (left_arrow_readout_checked _ _ checks))))).
Qed.

Theorem family_chi_first_triangle_total_return_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma S star) ->
  derivable Sigma (j_tm Gamma t (mapT S X)) ->
  Forall (derivable Sigma) (families_ok Gamma [Fibration X variance side G]) ->
  derivable Sigma (j_tm Gamma family_chi_first_triangle_total_return total_return_type).
Proof.
  intros registry X_type S_type t_type family.
  exact (total_return_checked _ _ (first_triangle_coordinates_and_return_typed Sigma Gamma registry X_type S_type t_type family)).
Qed.

Theorem family_chi_first_triangle_posted_comma_comparison_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma S star) ->
  derivable Sigma (j_tm Gamma t (mapT S X)) ->
  Forall (derivable Sigma) (families_ok Gamma [Fibration X variance side G]) ->
  derivable Sigma (j_tm Gamma family_chi_first_triangle_posted_comma_comparison family_chi_first_triangle_posted_comma_comparison_type).
Proof.
  intros registry X_type S_type t_type family.
  exact (posted_comma_checked _ _ (first_triangle_coordinates_and_return_typed Sigma Gamma registry X_type S_type t_type family)).
Qed.

Theorem family_chi_first_triangle_source_posting_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma S star) ->
  derivable Sigma (j_tm Gamma t (mapT S X)) ->
  Forall (derivable Sigma) (families_ok Gamma [Fibration X variance side G]) ->
  derivable Sigma (j_tm Gamma family_chi_first_triangle_source_posting source_posting_type).
Proof.
  intros registry X_type S_type t_type family.
  exact (source_posting_checked _ _ (first_triangle_coordinates_and_return_typed Sigma Gamma registry X_type S_type t_type family)).
Qed.

Theorem family_chi_first_triangle_total_regrouped_return_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma S star) ->
  derivable Sigma (j_tm Gamma t (mapT S X)) ->
  Forall (derivable Sigma) (families_ok Gamma [Fibration X variance side G]) ->
  derivable Sigma (j_tm Gamma family_chi_first_triangle_total_regrouped_return total_regrouped_return_type).
Proof.
  intros registry X_type S_type t_type family.
  exact (total_regrouped_return_checked _ _ (first_triangle_coordinates_and_return_typed Sigma Gamma registry X_type S_type t_type family)).
Qed.
Theorem family_chi_first_triangle_total_operational_return_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma S star) ->
  derivable Sigma (j_tm Gamma t (mapT S X)) ->
  Forall (derivable Sigma) (families_ok Gamma [Fibration X variance side G]) ->
  derivable Sigma (j_tm Gamma family_chi_first_triangle_total_operational_return total_operational_return_type).
Proof.
  intros registry X_type S_type t_type family.
  exact (total_operational_return_checked _ _ (first_triangle_coordinates_and_return_typed Sigma Gamma registry X_type S_type t_type family)).
Qed.
Theorem family_chi_first_triangle_lower_source_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma S star) ->
  derivable Sigma (j_tm Gamma t (mapT S X)) ->
  Forall (derivable Sigma) (families_ok Gamma [Fibration X variance side G]) ->
  derivable Sigma (j_tm Gamma family_chi_first_triangle_lower_source lower_source_type).
Proof.
  intros registry X_type S_type t_type family.
  exact (lower_source_checked _ _ (first_triangle_coordinates_and_return_typed Sigma Gamma registry X_type S_type t_type family)).
Qed.
Theorem family_chi_first_triangle_upper_source_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma S star) ->
  derivable Sigma (j_tm Gamma t (mapT S X)) ->
  Forall (derivable Sigma) (families_ok Gamma [Fibration X variance side G]) ->
  derivable Sigma (j_tm Gamma family_chi_first_triangle_upper_source upper_source_type).
Proof.
  intros registry X_type S_type t_type family.
  exact (upper_source_checked _ _ (first_triangle_coordinates_and_return_typed Sigma Gamma registry X_type S_type t_type family)).
Qed.
Theorem family_chi_first_triangle_source_return_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma S star) ->
  derivable Sigma (j_tm Gamma t (mapT S X)) ->
  Forall (derivable Sigma) (families_ok Gamma [Fibration X variance side G]) ->
  derivable Sigma (j_tm Gamma family_chi_first_triangle_source_return source_return_type).
Proof.
  intros registry X_type S_type t_type family.
  exact (source_return_checked _ _ (first_triangle_coordinates_and_return_typed Sigma Gamma registry X_type S_type t_type family)).
Qed.
Theorem family_chi_reverse_left_paths_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma S star) ->
  derivable Sigma (j_tm Gamma t (mapT S X)) ->
  Forall (derivable Sigma) (families_ok Gamma [Fibration X variance side G]) ->
  derivable Sigma (j_tm Gamma family_chi_reverse_left_comma_path reverse_left_comma_type) /\
  derivable Sigma (j_tm Gamma family_chi_reverse_left_total_path reverse_left_total_type).
Proof.
  intros registry X_type S_type t_type family.
  exact (reverse_left_paths_checked _ _ (first_triangle_coordinates_and_return_typed Sigma Gamma registry X_type S_type t_type family)).
Qed.
End Triangle.
