From CaTTExp.Derived Require Import ChiRightEquationTransport.
(* Identity precomposition in the ordinary-morphism proof of right unrestriction. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CoherenceSound ContractionReflexivityTyping FibrationUnaryWhiskering LiftArrowTransformEquations LaxCommaProjectionTransport ProductProjectionTyping
  SelfPullSupportingCoherences SphereBridgeTyping UnaryMapEquations PullbackConeCenterComputation CylinderEvaluationPostcomposition
  JudgmentPresentations Presupposition ResidualFormation ResultTypeFormation TermFormation LiftCarrierFormation CanonicalCylinderPostcomposition
  PullbackEndpointProjectionPasting PullbackLiftTotalArrow RunSound UnaryArrowTransport.
From CaTTExp.Derived Require Import ChiConeStructures ChiForwardNaturality LastMapNaturality ChiRightRestrictionPoint ChiRestrictionEquation ChiRightConeLiftEquality ChiRightConeRebase
  ChiRightConePrecomposition ChiRightEquationTransport ChiRightIdentityGeometry ChiRightIdentityJoin ChiRightIdentityOutgoing
 ChiRightTotalEquationExplicit
  ChiRightTotalRebaseUnit ChiRightTotalRebase ChiRightTotalEquationBridge ChiRightConeTyping ChiRightConeTopChange ChiRightUnrestriction LastLiftTopChange.
Import ListNotations.
Local Abbreviation v := var.
Local Abbreviation post := PullbackEndpointProjectionPasting.post_path.
Local Abbreviation chain := cylinder_endpoint_chain.
Local Abbreviation move := PullbackLiftTotalArrow.move_lift_leg.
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
Theorem identity_precomposition_lower_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma E star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma p (mapT E X)) -> derivable Sigma (j_tm Gamma T star) ->
  derivable Sigma (j_tm Gamma u (mapT T E)) -> derivable Sigma (j_tm Gamma u' (mapT T E)) ->
  derivable Sigma (j_tm Gamma ell (arrv variance side T E u u')) ->
  derivable Sigma (j_tm Gamma V star) -> derivable Sigma (j_tm Gamma h (mapT V T)) ->
  derivable Sigma (j_tm Gamma t (mapT W V)) ->
  derivable Sigma (j_args Gamma [r;k;m;z;s;W] (sg_ctx (entries (Rsg variance side E X p T u u' ell)))) ->
  derivable Sigma (j_tm Gamma k0 (right_cone_base_type variance side E X p V eB W t z0)) ->
  derivable Sigma (j_tm Gamma first_comparison (eqT (arrv variance side W E (f u) z) m2 m1)) /\
  derivable Sigma (j_tm Gamma second_comparison (eqT (right_cone_base_type variance side E X p V eB W t z) k2 k1)).
Proof.
  intros registry E_type X_type p_type T_type u_type u'_type ell_type V_type h_type t_type fields incoming_type.
  destruct (read_right_cone Sigma Gamma variance side E X p T u u' ell W s z m k r fields) as (left & k_type & _).
  destruct (read_left_cone Sigma Gamma variance side E T u W s z m left) as (W_type & s_type & z_type & m_type).
  pose proof (object_identity_typed Sigma Gamma W W_type) as identity_type.
  pose proof (thenm_typed Sigma Gamma W W T (id_ob W) s W_type W_type T_type identity_type s_type) as s0_type.
  pose proof (thenm_typed Sigma Gamma W W E (id_ob W) z W_type W_type E_type identity_type z_type) as z0_type.
  pose proof (left_unit_typed Sigma Gamma W T s W_type T_type s_type) as qp_type.
  pose proof (unary_map_refl_typed Sigma Gamma W T s W_type T_type s_type) as fixed_type.
  pose proof (reverse_map_equality_typed Sigma Gamma W T s0 s qp W_type T_type s0_type s_type qp_type) as inv_type.
  pose proof (fun c typed => thenm_typed Sigma Gamma W T E s c W_type T_type E_type s_type typed) as a_type.
  pose proof (fun c typed => thenm_typed Sigma Gamma W T E s0 c W_type T_type E_type s0_type typed) as d_type.
  pose proof (fun c typed => thenm_typed Sigma Gamma W V E t (thenm V T E h c) W_type V_type E_type t_type
    (thenm_typed Sigma Gamma V T E h c V_type T_type E_type h_type typed)) as f_type.
  pose proof (fun c typed => reverse_map_equality_typed Sigma Gamma W E (a c) (f c) (assoc3 W V T E t h c)
    W_type E_type (a_type c typed) (f_type c typed)
    (assoc3_typed Sigma Gamma W V T E t h c W_type V_type T_type E_type t_type h_type typed)) as source_type.
  pose proof (fun c typed => sphere_post_equation_typed Sigma Gamma W T E s s0 outer c registry
    W_type T_type E_type s_type s0_type inv_type typed) as back_type.
  pose proof (fun c typed => sphere_post_equation_typed Sigma Gamma W T E s s fixed c registry
    W_type T_type E_type s_type s_type fixed_type typed) as unit_type.
  pose proof (assoc3_typed Sigma Gamma W W T E (id_ob W) s u W_type W_type T_type E_type
    identity_type s_type u_type) as alpha_type.
  pose proof (identity_join_typed Sigma Gamma W T E s u W_type T_type E_type s_type u_type) as joined.
  pose proof (back_type u u_type) as back_first.
  pose proof (unit_type u u_type) as unit_first.
  pose proof (source_type u u_type) as source_first.
  assert (first : derivable Sigma (j_tm Gamma first_comparison
    (incoming_identity_field_type W E (a u) z (a u) (d u) (f u) (ChiRightIdentityJoin.alpha W T E s u)
      (back u) (source u) (unit u) variance side m))).
  {
    unfold first_comparison.
    apply incoming_identity_field_typed.
    - exact W_type.
    - exact E_type.
    - exact (a_type u u_type).
    - exact z_type.
    - exact (a_type u u_type).
    - exact (d_type u u_type).
    - exact (f_type u u_type).
    - lazymatch goal with |- ?goal => exact (alpha_type <: goal) end.
    - lazymatch goal with |- ?goal => exact (back_first <: goal) end.
    - lazymatch goal with |- ?goal => exact (source_first <: goal) end.
    - lazymatch goal with |- ?goal => exact (unit_first <: goal) end.
    - lazymatch goal with |- ?goal => exact (joined <: goal) end.
    - lazymatch goal with |- ?goal => exact (m_type <: goal) end.
  }
  pose proof (assoc3_typed Sigma Gamma W W T E (id_ob W) s u' W_type W_type T_type E_type
    identity_type s_type u'_type) as alpha_second.
  pose proof (identity_join_typed Sigma Gamma W T E s u' W_type T_type E_type s_type u'_type) as joined_second.
  assert (second : derivable Sigma (j_tm Gamma second_comparison
    (identity_outgoing_comparison_type variance side W E X (a u') z (a u') (d u') (f u') p
      (ChiRightIdentityJoin.alpha W T E s u') (back u') (source u') (unit u') k))).
  {
    unfold second_comparison.
    apply identity_outgoing_comparison_typed.
    - exact registry.
    - exact W_type.
    - exact E_type.
    - exact X_type.
    - exact (a_type u' u'_type).
    - exact z_type.
    - exact (a_type u' u'_type).
    - exact (d_type u' u'_type).
    - exact (f_type u' u'_type).
    - exact p_type.
    - exact alpha_second.
    - exact (back_type u' u'_type).
    - exact (source_type u' u'_type).
    - exact (unit_type u' u'_type).
    - lazymatch goal with |- ?goal => exact (joined_second <: goal) end.
    - lazymatch goal with |- ?goal => exact (k_type <: goal) end.
    - lazymatch goal with |- ?goal => exact (incoming_type <: goal) end.
  }
  split.
  - unfold first_comparison, actual_fields, returned_fields, explicit_precomposed_return, pointwise_return,
      right_unrestriction_at_cone, right_unrestriction_at_prefix.
    cbn [nth]. unfold incoming_identity_field_type, ChiRightIdentityGeometry.m2, ChiRightIdentityGeometry.m1,
      ChiRightIdentityGeometry.m0, ChiRightIdentityGeometry.result in first.
    lazymatch goal with |- ?goal => exact (first <: goal) end.
  - assert (incoming_shape :
      incoming_outgoing variance side W E X (a u') z (a u') (d u') (f u') p
        (ChiRightIdentityJoin.alpha W T E s u') (back u') (source u') k = k0).
    { unfold actual_fields, explicit_precomposed_return, right_unrestriction_at_cone, right_unrestriction_at_prefix.
      cbn [nth]. lazymatch goal with |- ?lhs = ?rhs => exact (eq_refl lhs <: lhs = rhs) end. }
    assert (returned_shape :
      ChiRightIdentityOutgoing.desired variance side W E X (a u') z (a u') (f u') p (source u') (unit u') k = k1).
    { unfold returned_fields, pointwise_return, right_unrestriction_at_cone, right_unrestriction_at_prefix.
      cbn [nth]. lazymatch goal with |- ?lhs = ?rhs => exact (eq_refl lhs <: lhs = rhs) end. }
    unfold identity_outgoing_comparison_type, ChiRightIdentityOutgoing.chosen in second.
    rewrite incoming_shape, returned_shape in second.
    unfold right_cone_base_type.
    exact second.
Qed.
Definition identity_precomposition_moved :=
  lft H [ChiRightTotalRebase.right_total_rebased_equation variance side E X p V eA eB eL W t z0 m0 k0 r0 z beta;
    k2;m2;z;t;W] 0.
Definition identity_precomposition_moved_explicit := lft H [r2;k2;m2;z;t;W] 0.
Definition identity_precomposition_common := lft H [identity_precomposition_top;k1;m1;z;t;W] 0.

Definition identity_precomposition_return top :=
  let base := right_total_rebase_lift variance side E X p V eA eB eL W t z0 m0 k0 r0 z beta in
  let explicit := last_lift_top_change true (gap_at side) H W
    (right_cone_comparison_type variance side E X p V eA eB eL W t z m2 k2) [k2;m2;z;t;W]
    (ChiRightTotalRebase.right_total_rebased_equation variance side E X p V eA eB eL W t z0 m0 k0 r0 z beta) r2
    (right_total_equation_explicit_readout variance side E X p V eA eB eL W t z0 m0 k0 r0 z beta) in
  let lower := right_cone_rebase_lift variance side E X p V eA eB eL W t z m2 k2 r2 m1 k1 first_comparison second_comparison in
  let upper := last_lift_top_change true (gap_at side) H W
    (right_cone_comparison_type variance side E X p V eA eB eL W t z m1 k1) [k1;m1;z;t;W]
    identity_precomposition_top r1 top in
  chain W (gen H 0) explicit_precomposed_return identity_precomposition_moved pointwise_return base
    (chain W (gen H 0) identity_precomposition_moved identity_precomposition_moved_explicit pointwise_return explicit
      (chain W (gen H 0) identity_precomposition_moved_explicit identity_precomposition_common pointwise_return lower upper)).

Local Abbreviation pointwise_top_type :=
  (right_cone_comparison_type variance side E X p V eA eB eL W t z m1 k1).
Theorem identity_precomposition_return_data_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma E star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma p (mapT E X)) -> derivable Sigma (j_tm Gamma T star) ->
  derivable Sigma (j_tm Gamma u (mapT T E)) -> derivable Sigma (j_tm Gamma u' (mapT T E)) ->
  derivable Sigma (j_tm Gamma ell (arrv variance side T E u u')) ->
  derivable Sigma (j_tm Gamma V star) -> derivable Sigma (j_tm Gamma h (mapT V T)) ->
  derivable Sigma (j_tm Gamma t (mapT W V)) ->
  derivable Sigma (j_args Gamma [r;k;m;z;s;W] (sg_ctx (entries (Rsg variance side E X p T u u' ell)))) ->
  (derivable Sigma (j_tm Gamma identity_precomposition_top pointwise_top_type) /\
   derivable Sigma (j_tm Gamma r1 pointwise_top_type)) /\
  forall top, derivable Sigma (j_tm Gamma top identity_precomposition_top_type) ->
  derivable Sigma (j_tm Gamma (identity_precomposition_return top)
    (eqm W (gen H 0) explicit_precomposed_return pointwise_return)).
Proof.
  intros registry E_type X_type p_type T_type u_type u'_type ell_type V_type h_type t_type fields.
  destruct (read_right_cone Sigma Gamma variance side E X p T u u' ell W s z m k r fields) as (left & _).
  destruct (read_left_cone Sigma Gamma variance side E T u W s z m left) as (W_type & s_type & z_type & _).
  pose proof (object_identity_typed Sigma Gamma W W_type) as Id_type.
  pose proof (thenm_typed Sigma Gamma W W T (id_ob W) s W_type W_type T_type Id_type s_type) as s0_type.
  pose proof (thenm_typed Sigma Gamma W W E (id_ob W) z W_type W_type E_type Id_type z_type) as z0_type.
  pose proof (left_unit_typed Sigma Gamma W T s W_type T_type s_type) as qp_type.
  pose proof (left_unit_typed Sigma Gamma W E z W_type E_type z_type) as beta_type.
  pose proof (reverse_map_equality_typed Sigma Gamma W T s0 s qp W_type T_type s0_type s_type qp_type) as outer_type.
  pose proof (unary_map_refl_typed Sigma Gamma W T s W_type T_type s_type) as fixed_type.
  pose proof (thenm_typed Sigma Gamma V T E h u V_type T_type E_type h_type u_type) as A_type.
  pose proof (thenm_typed Sigma Gamma V T E h u' V_type T_type E_type h_type u'_type) as B_type.
  pose proof (pre_lift_cell_typed Sigma Gamma variance side V T E h u u' ell registry V_type T_type E_type h_type
    u_type u'_type ell_type) as arrow_type.
  pose proof (precomposed_right_fields_typed variance side W W E X T (id_ob W) p u u' ell s z m k r Sigma Gamma
    registry W_type W_type E_type X_type T_type Id_type p_type u_type u'_type ell_type fields) as precomposed.
  pose proof (right_unrestriction_at_cone_typed variance side W E X p T u u' ell V h t s0 outer z0 m_pre k_pre r_pre
    Sigma Gamma registry E_type X_type p_type T_type u_type u'_type ell_type V_type h_type t_type outer_type precomposed)
    as actual_type.
  pose proof (right_unrestriction_at_cone_typed variance side W E X p T u u' ell V h t s fixed z m k r
    Sigma Gamma registry E_type X_type p_type T_type u_type u'_type ell_type V_type h_type t_type fixed_type fields)
    as return_type.
  fold explicit_precomposed_return in actual_type. fold pointwise_return in return_type.
  assert (actual_shape : explicit_precomposed_return = lft H [r0;k0;m0;z0;t;W] 0).
  { unfold actual_fields, explicit_precomposed_return, right_unrestriction_at_cone, right_unrestriction_at_prefix.
    cbn [nth]. reflexivity. }
  assert (return_shape : pointwise_return = lft H [r1;k1;m1;z;t;W] 0).
  { unfold returned_fields, pointwise_return, right_unrestriction_at_cone, right_unrestriction_at_prefix.
    cbn [nth]. reflexivity. }
  pose proof actual_type as actual_rule. rewrite actual_shape in actual_rule.
  pose proof return_type as return_rule. rewrite return_shape in return_rule.
  apply term_derivation_iff in actual_rule as (ps0 & row0 & typed0).
  apply term_derivation_iff in return_rule as (ps1 & row1 & typed1).
  destruct (lift_rule_inputs _ _ _ _ _ _ _ row0 typed0) as (_ & _ & signature & fields0).
  destruct (lift_rule_inputs _ _ _ _ _ _ _ row1 typed1) as (_ & _ & _ & fields1).
  destruct (read_right_cone Sigma Gamma variance side E X p V eA eB eL W t z0 m0 k0 r0 fields0)
    as (left0 & k0_type & r0_type).
  destruct (read_right_cone Sigma Gamma variance side E X p V eA eB eL W t z m1 k1 r1 fields1)
    as (left1 & k1_type & r1_type).
  destruct (read_left_cone Sigma Gamma variance side E V eA W t z0 m0 left0) as (_ & _ & _ & m0_type).
  destruct (read_left_cone Sigma Gamma variance side E V eA W t z m1 left1) as (_ & _ & _ & m1_type).
  pose proof (identity_precomposition_lower_typed Sigma Gamma registry E_type X_type p_type T_type u_type u'_type
    ell_type V_type h_type t_type fields k0_type) as (first & second).
  destruct (LaxCommaProjectionTransport.directed_equality_endpoints Sigma Gamma variance side W E (f u) z
    _ _ _ registry first) as (m2_type & _).
  assert (k2_type : derivable Sigma (j_tm Gamma k2 (right_cone_base_type variance side E X p V eB W t z))).
  { unfold right_cone_base_type in second |- *.
    exact (Logic.proj1 (LaxCommaProjectionTransport.directed_equality_endpoints Sigma Gamma variance side W X
      _ _ _ _ _ registry second)). }
  pose proof (right_total_rebase_lift_typed Sigma Gamma variance side E X p V eA eB eL W t z0 m0 k0 r0
    registry E_type X_type p_type V_type A_type B_type arrow_type W_type t_type z0_type m0_type k0_type r0_type
    z beta z_type beta_type) as base.
  pose proof (right_total_equation_explicit_readout_typed variance side E X p V eA eB eL W t z0 m0 k0 r0 Sigma Gamma
    z beta registry E_type X_type p_type V_type A_type B_type arrow_type W_type t_type z0_type m0_type k0_type r0_type
    z_type beta_type) as readout.
  set (r_con := right_total_rebased_equation variance side E X p V eA eB eL W t z0 m0 k0 r0 z beta).
  set (top_rebased := right_cone_comparison_type variance side E X p V eA eB eL W t z m2 k2).
  assert (readout_aligned : derivable Sigma (j_tm Gamma
    (right_total_equation_explicit_readout variance side E X p V eA eB eL W t z0 m0 k0 r0 z beta)
    (eqT top_rebased r_con r2))).
  { unfold top_rebased, r_con, right_total_equation_explicit_readout_type, ChiRightTotalRebase.top in *.
    exact readout. }
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry readout_aligned)) as readout_formed.
  assert (ends : derivable Sigma (j_tm Gamma r_con top_rebased) /\
    derivable Sigma (j_tm Gamma r2 top_rebased)).
  { unfold top_rebased in *; rewrite ChiRightEquationTransport.right_comparison_shape in *.
    destruct variance, side; exact (typed_cell_endpoints _ _ _ _ _ _ _ readout_formed). }
  destruct ends as (r_con_type & r2_type).
  pose proof (right_cone_tail_args Sigma Gamma variance side E X p V eA eB eL W t z m1 k1 left1 k1_type) as tail1.
  assert (tail2 : derivable Sigma (j_args Gamma [k2;m2;z;t;W] (skipn 1 (sg_ctx (entries H))))).
  {
    lazymatch type of base with derivable _ (j_tm _ ?term _) =>
    change (derivable Sigma (j_tm Gamma term (eqm W (gen H 0) explicit_precomposed_return identity_precomposition_moved))) in base end.
    pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry base)) as base_formed.
    destruct (typed_cell_endpoints _ _ _ _ _ _ _ base_formed) as (_ & moved_type).
    unfold identity_precomposition_moved in moved_type.
    apply term_derivation_iff in moved_type as (ps2 & row2 & typed2).
    destruct (lift_rule_inputs _ _ _ _ _ _ _ row2 typed2) as (_ & _ & _ & fields2).
    destruct (read_right_cone Sigma Gamma variance side E X p V eA eB eL W t z m2 k2 r_con fields2) as (left2 & _).
    exact (right_cone_tail_args Sigma Gamma variance side E X p V eA eB eL W t z m2 k2 left2 k2_type).
  }
  pose proof (right_cone_top_change_typed Sigma Gamma variance side E X p V eA eB eL W t z m2 k2 r_con r2 _
    registry signature tail2 (Logic.proj2 (term_presupposition _ _ _ _ registry r2_type))
    r_con_type r2_type readout_aligned) as explicit.
  pose proof (right_cone_rebase_lift_typed Sigma Gamma variance side E X p V eA eB eL W t z m2 k2 r2 m1 k1
    first_comparison second_comparison registry E_type X_type p_type V_type A_type B_type arrow_type W_type t_type
    z_type m2_type k2_type r2_type m1_type k1_type first second) as lower.
  lazymatch type of lower with derivable _ (j_tm _ ?term _) =>
    change (derivable Sigma (j_tm Gamma term (eqm W (gen H 0) identity_precomposition_moved_explicit identity_precomposition_common))) in lower end.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry lower)) as lower_formed.
  destruct (typed_cell_endpoints _ _ _ _ _ _ _ lower_formed) as (explicit_type & common_type).
  pose proof common_type as common_rule. unfold identity_precomposition_common in common_rule.
  apply term_derivation_iff in common_rule as (ps3 & row3 & typed3).
  destruct (lift_rule_inputs _ _ _ _ _ _ _ row3 typed3) as (_ & _ & _ & fields3).
  destruct (read_right_cone Sigma Gamma variance side E X p V eA eB eL W t z m1 k1 identity_precomposition_top fields3)
    as (_ & _ & common_top_type).
  split; [split; [exact common_top_type|exact r1_type]|].
  intros top top_type.
  pose proof (right_cone_top_change_typed Sigma Gamma variance side E X p V eA eB eL W t z m1 k1 identity_precomposition_top r1 top
    registry signature tail1 (Logic.proj2 (term_presupposition _ _ _ _ registry r1_type))
    common_top_type r1_type top_type) as upper.
  lazymatch type of upper with derivable _ (j_tm _ ?term _) =>
    change (derivable Sigma (j_tm Gamma term (eqm W (gen H 0) identity_precomposition_common pointwise_return))) in upper end.
  lazymatch type of explicit with derivable _ (j_tm _ ?term _) =>
    change (derivable Sigma (j_tm Gamma term (eqm W (gen H 0) identity_precomposition_moved identity_precomposition_moved_explicit))) in explicit end.
  lazymatch type of base with derivable _ (j_tm _ ?term _) =>
    change (derivable Sigma (j_tm Gamma term (eqm W (gen H 0) explicit_precomposed_return identity_precomposition_moved))) in base end.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry base)) as base_formed.
  destruct (typed_cell_endpoints _ _ _ _ _ _ _ base_formed) as (_ & moved_type).
  destruct (Logic.proj1 (maps_formation_iff Sigma Gamma [W] (gen H 0))
    (Logic.proj2 (term_presupposition _ _ _ _ registry return_type))) as (_ & H_type & _).
  unfold identity_precomposition_return.
  exact (cylinder_endpoint_chain_typed Sigma Gamma W (gen H 0)
    explicit_precomposed_return identity_precomposition_moved pointwise_return _ _ W_type H_type
    actual_type moved_type return_type base
    (cylinder_endpoint_chain_typed Sigma Gamma W (gen H 0)
      identity_precomposition_moved identity_precomposition_moved_explicit pointwise_return _ _
      W_type H_type moved_type explicit_type return_type explicit
      (cylinder_endpoint_chain_typed Sigma Gamma W (gen H 0)
        identity_precomposition_moved_explicit identity_precomposition_common pointwise_return _ _
        W_type H_type explicit_type common_type return_type lower upper))).
Qed.
Theorem identity_precomposition_return_typed Sigma Gamma top :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma E star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma p (mapT E X)) -> derivable Sigma (j_tm Gamma T star) ->
  derivable Sigma (j_tm Gamma u (mapT T E)) -> derivable Sigma (j_tm Gamma u' (mapT T E)) ->
  derivable Sigma (j_tm Gamma ell (arrv variance side T E u u')) ->
  derivable Sigma (j_tm Gamma V star) -> derivable Sigma (j_tm Gamma h (mapT V T)) ->
  derivable Sigma (j_tm Gamma t (mapT W V)) ->
  derivable Sigma (j_args Gamma [r;k;m;z;s;W] (sg_ctx (entries (Rsg variance side E X p T u u' ell)))) ->
  derivable Sigma (j_tm Gamma top identity_precomposition_top_type) ->
  derivable Sigma (j_tm Gamma (identity_precomposition_return top)
    (eqm W (gen H 0) explicit_precomposed_return pointwise_return)).
Proof.
  intros registry E_type X_type p_type T_type u_type u'_type ell_type V_type h_type t_type fields top_type.
  exact (Logic.proj2 (identity_precomposition_return_data_typed Sigma Gamma registry E_type X_type p_type T_type
    u_type u'_type ell_type V_type h_type t_type fields) top top_type).
Qed.
End Center.
