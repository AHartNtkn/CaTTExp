(* χ and right restriction preserve the first map of their right cones. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import FibrationUnaryWhiskering ProductProjectionTyping TermFormation.
From CaTTExp.Derived Require Import ChiConeAction ChiConeStructures ChiRestrictionEquation ChiRightCoordinate
  ChiRightRestriction ChiRightRestrictionNaturality ChiRightRestrictionPoint.
Import ListNotations.
Local Abbreviation v := var.

Section CoordinateMaps.
Context (variance : sign) (side : side) (E X p T u u' a V h : tm).
Local Abbreviation L := (Lsg variance side T E u').
Local Abbreviation R := (Rsg variance side E X p T u u' a).
Local Abbreviation Q := (restricted_chi_right variance side E X p T u u' a V h).
Local Definition image := chi_arguments variance side E X p T u u' a.
Local Definition old := chi variance side E X p T u u' a.
Local Definition restrict := chi_right_restriction variance side E X p T u u' a V h.
Local Definition m := restrict_m variance side E T u V h (gen Q 0) (gen Q 1) (gen Q 2) (gen Q 3).
Local Definition k := restrict_k variance side E X p T u' V h (gen Q 0) (gen Q 1) (gen Q 2) (gen Q 4).
Local Definition r := cone_comparison variance side E X p T u u' a V h (gen Q 0) (gen Q 1) (gen Q 2)
  (gen Q 3) (gen Q 4) (gen Q 5).

Definition chi_first_coordinate := right_coordinate_beta variance side E X p T u u' a (gen L 0) (gen L 1) (gen L 2)
  (nth 2 image (v 0)) (nth 1 image (v 0)) (nth 0 image (v 0)).
Definition chi_restriction_first_coordinate := right_coordinate_beta variance side E X p T u u' a (gen Q 0)
  (thenm (gen Q 0) V T (gen Q 1) h) (gen Q 2) m k r.

Theorem chi_first_coordinate_typed Sigma Gamma :
  derivable Sigma (j_tm Gamma T star) -> definitions_ok Sigma ->
  signature_over Sigma Gamma Last (entries R) ->
  derivable Sigma (j_args Gamma image (sg_ctx (entries R))) ->
  derivable Sigma (j_tm Gamma chi_first_coordinate
    (eqm (gen L 0) T (thenm (gen L 0) (gen R 0) T old (gen R 1)) (gen L 1))).
Proof.
  intros T_type registry signed fields.
  unfold old. rewrite chi_is_lift.
  exact (right_coordinate_beta_typed variance side E X p T u u' a Sigma Gamma (gen L 0) (gen L 1) (gen L 2)
    (nth 2 image (v 0)) (nth 1 image (v 0)) (nth 0 image (v 0)) registry T_type signed fields).
Qed.

Theorem chi_restriction_coordinates_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma E star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma p (mapT E X)) -> derivable Sigma (j_tm Gamma T star) ->
  derivable Sigma (j_tm Gamma u (mapT T E)) -> derivable Sigma (j_tm Gamma u' (mapT T E)) ->
  derivable Sigma (j_tm Gamma a (arrv variance side T E u u')) ->
  derivable Sigma (j_tm Gamma V star) -> derivable Sigma (j_tm Gamma h (mapT V T)) ->
  derivable Sigma (j_tm Gamma (gen Q 1) (mapT (gen Q 0) V)) /\
  derivable Sigma (j_tm Gamma (gen R 1) (mapT (gen R 0) T)) /\
  derivable Sigma (j_tm Gamma chi_first_coordinate
    (eqm (gen L 0) T (thenm (gen L 0) (gen R 0) T old (gen R 1)) (gen L 1))) /\
  derivable Sigma (j_tm Gamma chi_restriction_first_coordinate
    (eqm (gen Q 0) T (thenm (gen Q 0) (gen R 0) T restrict (gen R 1))
      (thenm (gen Q 0) V T (gen Q 1) h))).
Proof.
  intros registry E_type X_type p_type T_type u_type u'_type a_type V_type h_type.
  pose proof (thenm_typed Sigma Gamma V T E h u V_type T_type E_type h_type u_type) as U_type.
  pose proof (thenm_typed Sigma Gamma V T E h u' V_type T_type E_type h_type u'_type) as U'_type.
  pose proof (pre_lift_cell_typed Sigma Gamma variance side V T E h u u' a
    registry V_type T_type E_type h_type u_type u'_type a_type) as A_type.
  destruct (chi_right_structure Sigma Gamma variance side E X p T u u' a registry
    E_type X_type p_type T_type u_type u'_type a_type) as (R_signed & image_args).
  destruct (chi_right_structure Sigma Gamma variance side E X p V (thenm V T E h u) (thenm V T E h u')
    (pre_lift_cell variance side V T E h u u' a) registry E_type X_type p_type V_type U_type U'_type A_type) as (Q_signed & _).
  split; [exact (right_coordinate_typed variance side E X p V _ _ _ Sigma Gamma Q_signed)|].
  split; [exact (right_coordinate_typed variance side E X p T u u' a Sigma Gamma R_signed)|].
  split.
  - exact (chi_first_coordinate_typed Sigma Gamma T_type registry R_signed image_args).
  - pose proof (generated_structure_typed Sigma Gamma Last _ Q_signed) as fields.
    change (derivable Sigma (j_args Gamma (gens Q) (sg_ctx (entries Q)))) in fields.
    assert (generators : gens Q = [gen Q 5; gen Q 4; gen Q 3; gen Q 2; gen Q 1; gen Q 0]).
    { unfold gens, Q, restricted_chi_right. rewrite (Logic.proj1 (ChiRightRestrictionNaturality.right_cone_widths _ _ _ _ _ _ _ _ _)).
      reflexivity. }
    rewrite generators in fields.
    pose proof (chi_right_restriction_point_typed Sigma Gamma variance side E X p T u u' a V h
      (gen Q 0) (gen Q 1) (gen Q 2) (gen Q 3) (gen Q 4) (gen Q 5)
      registry E_type X_type p_type T_type u_type u'_type a_type V_type h_type fields) as reindexed.
    unfold restrict. rewrite right_restriction_at_generators.
    exact (right_coordinate_beta_typed variance side E X p T u u' a Sigma Gamma (gen Q 0)
      (thenm (gen Q 0) V T (gen Q 1) h) (gen Q 2) m k r registry T_type R_signed reindexed).
Qed.
End CoordinateMaps.
