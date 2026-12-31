(* Project the complete carrier path for changing a right cone. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Derived Require Import ChiConeStructures ChiForwardNaturality ChiRightConeCarrierComparison
  ChiRightConeLiftEquality ChiRightConeTopChange ChiRightCoordinate ChiRightFrameSupport
  ChiRightRebaseCoordinateProjection ChiRightTopCoordinateProjection RelativeMapPathEquations RelativeMapPathPasting.
Import ListNotations.

Section Compare.
Context (variance : sign) (side : side) (E X p T u u' a W t z m k r m' k' r' mp kp rp : tm).
Local Abbreviation R := (Rsg variance side E X p T u u' a).
Local Abbreviation C := (right_cone_comparison_type variance side E X p T u u' a W t z m' k').
Local Definition r_rebased := right_cone_rebase variance side E X p T u u' a W t z m m' k k' r mp kp.
Local Definition lift0 := lft R [r; k; m; z; t; W] 0.
Local Definition lift1 := lft R [r_rebased; k'; m'; z; t; W] 0.
Local Definition lift2 := lft R [r'; k'; m'; z; t; W] 0.
Local Definition change_arrows := right_cone_rebase_lift variance side E X p T u u' a W t z m k r m' k' mp kp.
Local Definition change_last := LastLiftTopChange.last_lift_top_change true (gap_at side) R W C
  [k'; m'; z; t; W] r_rebased r' rp.
Local Definition coordinate m k r := right_coordinate_beta variance side E X p T u u' a W t z m k r.
Local Definition rebase_projection := right_cone_rebase_projection variance side E X p T u u' a W t z m k r m' k' mp kp.
Local Definition last_projection := chi_right_top_coordinate_projection variance side E X p T u u' a W t z m' k' r_rebased r' rp.
Definition right_cone_carrier_coordinate_projection :=
  map_path_projection_paste W (gen R 0) T (gen R 1) lift0 lift1 lift2 t change_arrows change_last
    (coordinate m k r) (coordinate m' k' r_rebased) (coordinate m' k' r') rebase_projection last_projection.
Definition right_cone_carrier_coordinate_projection_type :=
  map_path_projection_type W (gen R 0) T (gen R 1) lift0 lift2 t
    (coordinate m k r) (coordinate m' k' r')
    (right_cone_carrier_comparison variance side E X p T u u' a W t z m k r m' k' r' mp kp rp).

Theorem right_cone_carrier_coordinate_projection_typed Sigma Gamma :
  let M := arrv variance side W E (thenm W T E t u) z in
  let K := right_cone_base_type variance side E X p T u' W t z in
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma E star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma p (mapT E X)) -> derivable Sigma (j_tm Gamma T star) ->
  derivable Sigma (j_tm Gamma u (mapT T E)) -> derivable Sigma (j_tm Gamma u' (mapT T E)) ->
  derivable Sigma (j_tm Gamma a (arrv variance side T E u u')) ->
  derivable Sigma (j_args Gamma [m; z; t; W] (sg_ctx (entries (Lsg variance side T E u)))) ->
  derivable Sigma (j_tm Gamma k K) ->
  derivable Sigma (j_tm Gamma r (right_cone_comparison_type variance side E X p T u u' a W t z m k)) ->
  derivable Sigma (j_args Gamma [m'; z; t; W] (sg_ctx (entries (Lsg variance side T E u)))) ->
  derivable Sigma (j_tm Gamma k' K) ->
  derivable Sigma (j_tm Gamma mp (eqT M m m')) -> derivable Sigma (j_tm Gamma kp (eqT K k k')) ->
  derivable Sigma (j_tm Gamma rp (eqT C r_rebased r')) ->
  derivable Sigma (j_tm Gamma right_cone_carrier_coordinate_projection right_cone_carrier_coordinate_projection_type).
Proof.
  intros M K registry E_type X_type p_type T_type u_type u'_type a_type source k_type r_type
    target k'_type mp_type kp_type rp_type.
  destruct (right_cone_carrier_parts_typed variance side E X p T u u' a W t z m k r m' k' r' mp kp rp Sigma Gamma
    registry E_type X_type p_type T_type u_type u'_type a_type source k_type r_type
    target k'_type mp_type kp_type rp_type)
    as (W_type & t_type & R_type & signed & tail & C_type & rebased_type & r'_type & input
      & lift0_type & lift1_type & lift2_type & arrows & last).
  pose proof (right_cone_rebase_projection_typed Sigma Gamma variance side E X p T u u' a W t z m k r m' k' mp kp
    registry input) as first_projection.
  pose proof (chi_right_top_coordinate_projection_typed variance side E X p T u u' a W t z m' k'
    Sigma Gamma r_rebased r' rp registry signed T_type tail C_type rebased_type r'_type rp_type) as second_projection.
  pose proof (right_coordinate_typed variance side E X p T u u' a Sigma Gamma signed) as projection_type.
  pose proof (right_coordinate_beta_from_lift_typed Sigma Gamma variance side E X p T u u' a W t z m k r
    registry T_type lift0_type) as coordinate0.
  pose proof (right_coordinate_beta_from_lift_typed Sigma Gamma variance side E X p T u u' a W t z m' k' r_rebased
    registry T_type lift1_type) as coordinate1.
  pose proof (right_coordinate_beta_from_lift_typed Sigma Gamma variance side E X p T u u' a W t z m' k' r'
    registry T_type lift2_type) as coordinate2.
  exact (map_path_projection_paste_typed Sigma Gamma W (gen R 0) T (gen R 1) lift0 lift1 lift2 t
    change_arrows change_last (coordinate m k r) (coordinate m' k' r_rebased) (coordinate m' k' r') rebase_projection last_projection
    W_type R_type T_type projection_type lift0_type lift1_type lift2_type t_type arrows last
    coordinate0 coordinate1 coordinate2 first_projection second_projection).
Qed.
End Compare.
