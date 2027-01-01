From CaTTExp.Derived Require Import ChiRightEquationTransport.
(* The cone fields of the identity-precomposed right restriction. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CoherenceSound ContractionReflexivityTyping FibrationUnaryWhiskering LiftArrowTransformEquations LaxCommaProjectionTransport ProductProjectionTyping
  SelfPullSupportingCoherences SphereBridgeTyping UnaryMapEquations PullbackConeCenterComputation CylinderEvaluationPostcomposition
  JudgmentPresentations Presupposition ResidualFormation ResultTypeFormation TermFormation LiftCarrierFormation CanonicalCylinderPostcomposition
  PullbackEndpointProjectionPasting PullbackLiftTotalArrow RunSound UnaryArrowTransport.
From CaTTExp.Derived Require Import ChiConeStructures ChiForwardNaturality LastMapNaturality ChiRestrictionEquation
  ChiRightConePrecomposition ChiRightRestrictionPoint ChiRightEquationTransport
  ChiRightUnrestriction ChiRightConeLiftEquality ChiRightIdentityGeometry ChiRightIdentityJoin ChiRightIdentityOutgoing
  ChiRightTotalEquationExplicit ChiRightTotalRebaseUnit.
Import ListNotations.
Local Abbreviation v := var.
Local Abbreviation post := PullbackEndpointProjectionPasting.post_path.
Local Abbreviation inv := reverse_map_equality.

Section Center.
Context (variance : sign) (side : side) (E X p T u u' ell V h W t z m k r : tm).
Local Abbreviation H := (restricted_chi_right variance side E X p T u u' ell V h).
Local Abbreviation eA := (thenm V T E h u).
Local Abbreviation eB := (thenm V T E h u').
Local Abbreviation eL := (pre_lift_cell variance side V T E h u u' ell).
Local Abbreviation s := (thenm W V T t h).
Local Abbreviation s0 := (thenm W W T (id_ob W) s).
Local Abbreviation z0 := (thenm W W E (id_ob W) z).
Local Abbreviation qp := (unit_l W T s).
Local Abbreviation beta := (unit_l W E z).
Local Abbreviation outer := (inv W T s0 s qp).
Local Abbreviation fixed := (reflT (mapT W T) s).
Local Abbreviation m_pre := (precomposed_right_first variance side W W E T (id_ob W) u s z m).
Local Abbreviation k_pre := (precomposed_right_second variance side W W E X T (id_ob W) p u' s z k).
Local Abbreviation r_pre := (precomposed_right_equation variance side W W E X T (id_ob W) p u u' ell s z m k r).
Local Definition explicit_precomposed_return :=
  right_unrestriction_at_cone variance side W E X p T u u' ell V h t s0 outer z0 m_pre k_pre r_pre.
Local Definition pointwise_return :=
  right_unrestriction_at_cone variance side W E X p T u u' ell V h t s fixed z m k r.
Local Definition actual_fields := match explicit_precomposed_return with lft _ fields _ => fields | _ => [] end.
Local Definition returned_fields := match pointwise_return with lft _ fields _ => fields | _ => [] end.
Local Abbreviation m0 := (nth 2 actual_fields (v 0)).
Local Abbreviation k0 := (nth 1 actual_fields (v 0)).
Local Abbreviation r0 := (nth 0 actual_fields (v 0)).
Local Abbreviation m1 := (nth 2 returned_fields (v 0)).
Local Abbreviation k1 := (nth 1 returned_fields (v 0)).
Local Abbreviation r1 := (nth 0 returned_fields (v 0)).
Local Definition a c := thenm W T E s c.
Local Definition d c := thenm W T E s0 c.
Local Definition f c := thenm W V E t (thenm V T E h c).
Local Definition source c := inv W E (a c) (f c) (assoc3 W V T E t h c).
Local Definition back c := post W T E c s s0 outer.
Local Definition unit c := post W T E c s s fixed.
Local Definition first_comparison :=
  incoming_identity_field variance side W E (a u) z (a u) (d u) (f u)
    (ChiRightIdentityJoin.alpha W T E s u) (back u) (source u) (unit u) (identity_join W T E s u) m.
Local Definition second_comparison :=
  identity_outgoing_comparison variance side W E X (a u') z (a u') (d u') (f u') p
    (ChiRightIdentityJoin.alpha W T E s u') (back u') (source u') (unit u') (identity_join W T E s u') k.
Local Abbreviation m2 := (right_total_first_moved variance side W E (f u) z0 z beta m0).
Local Abbreviation k2 := (right_total_second_moved variance side W E X p (f u') z0 z beta k0).
Local Abbreviation right_prefix := (pre_lift_cell variance side W V E t eA eB eL).
Local Abbreviation r2 := (right_total_equation_explicit variance side W E X p (f u) (f u') z0 z beta right_prefix m0 k0 r0).

Definition identity_precomposition_top :=
  right_cone_rebase variance side E X p V eA eB eL W t z m2 m1 k2 k1 r2 first_comparison second_comparison.
Definition identity_precomposition_top_type :=
  eqT (right_cone_comparison_type variance side E X p V eA eB eL W t z m1 k1) identity_precomposition_top r1.
Definition pointwise_top_type :=
  (right_cone_comparison_type variance side E X p V eA eB eL W t z m1 k1).
Theorem identity_precomposition_actual_data_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma E star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma p (mapT E X)) -> derivable Sigma (j_tm Gamma T star) ->
  derivable Sigma (j_tm Gamma u (mapT T E)) -> derivable Sigma (j_tm Gamma u' (mapT T E)) ->
  derivable Sigma (j_tm Gamma ell (arrv variance side T E u u')) ->
  derivable Sigma (j_tm Gamma V star) -> derivable Sigma (j_tm Gamma h (mapT V T)) ->
  derivable Sigma (j_tm Gamma t (mapT W V)) ->
  derivable Sigma (j_args Gamma [r;k;m;z;s;W] (sg_ctx (entries (Rsg variance side E X p T u u' ell)))) ->
  derivable Sigma (j_tm Gamma explicit_precomposed_return (mapT W (gen H 0))) /\
  signature_over Sigma Gamma Last (entries H) /\
  derivable Sigma (j_args Gamma [r0;k0;m0;z0;t;W] (sg_ctx (entries H))).
Proof.
  intros registry E_type X_type p_type T_type u_type u'_type ell_type V_type h_type t_type fields.
  destruct (read_right_cone Sigma Gamma variance side E X p T u u' ell W s z m k r fields) as (left & _).
  destruct (read_left_cone Sigma Gamma variance side E T u W s z m left) as (W_type & s_type & z_type & _).
  pose proof (object_identity_typed Sigma Gamma W W_type) as Id_type.
  pose proof (thenm_typed Sigma Gamma W W T (id_ob W) s W_type W_type T_type Id_type s_type) as s0_type.
  pose proof (thenm_typed Sigma Gamma W W E (id_ob W) z W_type W_type E_type Id_type z_type) as z0_type.
  pose proof (left_unit_typed Sigma Gamma W T s W_type T_type s_type) as qp_type.
  pose proof (reverse_map_equality_typed Sigma Gamma W T s0 s qp W_type T_type s0_type s_type qp_type) as outer_type.
  pose proof (precomposed_right_fields_typed variance side W W E X T (id_ob W) p u u' ell s z m k r Sigma Gamma
    registry W_type W_type E_type X_type T_type Id_type p_type u_type u'_type ell_type fields) as precomposed.
  pose proof (right_unrestriction_at_cone_typed variance side W E X p T u u' ell V h t s0 outer z0 m_pre k_pre r_pre
    Sigma Gamma registry E_type X_type p_type T_type u_type u'_type ell_type V_type h_type t_type outer_type precomposed)
    as actual_type.
  fold explicit_precomposed_return in actual_type.
  pose proof actual_type as actual_rule.
  unfold explicit_precomposed_return, right_unrestriction_at_cone, right_unrestriction_at_prefix in actual_rule.
  apply term_derivation_iff in actual_rule as (ps & row & typed).
  destruct (lift_rule_inputs _ _ _ _ _ _ _ row typed) as (_ & _ & signed & args).
  exact (conj actual_type (conj signed args)).
Qed.

End Center.
