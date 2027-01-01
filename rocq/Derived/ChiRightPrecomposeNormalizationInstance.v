From CaTTExp.Facts Require Import DirectedArrowPrecomposition.
(* Instantiate the normalized boundary of the first precomposition step. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ContractionReflexivityTyping FibrationUnaryWhiskering PullbackLiftTotalArrow UnaryMapEquations LaxCommaProjectionTransport LiftArrowTransformEquations
  ProductProjectionTyping SelfPullSupportingCoherences UnaryWhiskeringEquations.
From CaTTExp.Derived Require Import ChiConeStructures ChiRightConePrecomposition ChiRightConeRebase ChiRightPrecomposeNormalization ChiRightConeNormalizationStep ChiRightPrefixTransportTyping.
Import ListNotations.
(* Prefer unfolding the local comparison over a shared map or pasting operation. *)
Local Strategy 1000 [thenm postc glue].

Module P := ChiRightConePrecomposition.
Module Q := ChiRestrictionEquation.
Module S := ChiRightEquationNormalizationStep.
Module C := ChiRightConeRebase.

Section Instance.
Context (variance : sign) (side : side) (W U E X T j p u u' ell s z m k r : tm).
Local Abbreviation a := (P.a U E T u s).
Local Abbreviation b := (P.b U E T u' s).
Local Abbreviation on := (P.base U E X p).
Local Abbreviation before := (P.pulled_base W U E X j p).
Local Abbreviation after := (P.flat_base W U E X j p).
Local Abbreviation boundary := (P.boundary W U E X j p).
Local Abbreviation prefix := (P.prefix variance side U E T u u' ell s).
Local Abbreviation image_m := (P.post_m variance side U E X T p u s z m).
Local Abbreviation image_pref := (P.post_prefix variance side U E X T p u u' ell s).
Local Abbreviation pair := (P.composed variance side U E X T p u u' ell s z k).
Local Abbreviation m_pre := (P.lifted_m variance side W U E X T j p u s z m).
Local Abbreviation p_pre := (P.lifted_prefix variance side W U E X T j p u u' ell s).
Local Abbreviation k_pre := (P.nested_k variance side W U E X T j p u' s z k).
Local Abbreviation pair_pre := (P.lifted_composed variance side W U E X T j p u u' ell s z k).
Local Abbreviation m_flat := (P.post_pulled_m variance side W U E X T j p u s z m).
Local Abbreviation p_flat := (P.post_pulled_prefix variance side W U E X T j p u u' ell s).
Local Definition e := pre_lift_arrow_equation variance side W U X j (on a) (on z) image_m pair r.
Local Definition at_pair := precompose_directed_pair variance side W U X j (on a) (on b) (on z) image_pref k.
Local Definition inter_m := lift_arrow_whiskering_interchange variance side W U E X j a z m p.
Local Definition inter_prefix := lift_arrow_whiskering_interchange variance side W U E X j a b prefix p.
Definition precompose_boundary_normalization_type :=
  precompose_normalized_type variance side W X (before a) (before b) (before z) (after a) (after b) (after z)
    (boundary a) (boundary b) (boundary z) m_pre pair_pre p_pre k_pre m_flat p_flat e at_pair inter_m inter_prefix.
Definition precompose_boundary_normalization :=
  precompose_normalized variance side W X (before a) (before b) (before z) (after a) (after b) (after z)
    (boundary a) (boundary b) (boundary z) m_pre pair_pre p_pre k_pre m_flat p_flat e at_pair inter_m inter_prefix.

Theorem precompose_boundary_normalization_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma U star) ->
  derivable Sigma (j_tm Gamma E star) -> derivable Sigma (j_tm Gamma X star) -> derivable Sigma (j_tm Gamma T star) ->
  derivable Sigma (j_tm Gamma j (mapT W U)) -> derivable Sigma (j_tm Gamma p (mapT E X)) ->
  derivable Sigma (j_tm Gamma u (mapT T E)) -> derivable Sigma (j_tm Gamma u' (mapT T E)) ->
  derivable Sigma (j_tm Gamma ell (arrv variance side T E u u')) -> derivable Sigma (j_tm Gamma s (mapT U T)) ->
  derivable Sigma (j_tm Gamma z (mapT U E)) ->
  derivable Sigma (j_tm Gamma m (arrv variance side U E a z)) ->
  derivable Sigma (j_tm Gamma k (arrv variance side U X (on b) (on z))) ->
  derivable Sigma (j_tm Gamma r (right_cone_equation variance side U E X p a b z image_pref m k)) ->
  derivable Sigma (j_tm Gamma precompose_boundary_normalization precompose_boundary_normalization_type).
Proof.
  intros registry W_type U_type E_type X_type T_type j_type p_type u_type u'_type ell_type s_type z_type m_type k_type r_type.
  pose proof (thenm_typed Sigma Gamma U T E s u U_type T_type E_type s_type u_type) as a_type.
  pose proof (thenm_typed Sigma Gamma U T E s u' U_type T_type E_type s_type u'_type) as b_type.
  pose proof (fun x H => thenm_typed Sigma Gamma U E X x p U_type E_type X_type H p_type) as on_type.
  pose proof (fun x H => thenm_typed Sigma Gamma W U X j (on x)
    W_type U_type X_type j_type (on_type x H)) as before_type.
  pose proof (fun x H => thenm_typed Sigma Gamma W E X (P.pulled W U E j x) p W_type E_type X_type
    (thenm_typed Sigma Gamma W U E j x W_type U_type E_type j_type H) p_type) as after_type.
  pose proof (fun x H => assoc3_typed Sigma Gamma W U E X j x p W_type U_type E_type X_type j_type H p_type) as boundary_type.
  pose proof (pre_lift_cell_typed Sigma Gamma variance side U T E s u u' ell registry U_type T_type E_type
    s_type u_type u'_type ell_type) as pref_type.
  pose proof (post_lift_cell_typed Sigma Gamma variance side U E X a b prefix p registry
    U_type E_type X_type a_type b_type pref_type p_type) as image_pref_type.
  destruct (LaxCommaProjectionTransport.directed_equality_endpoints Sigma Gamma variance side U X (on a) (on z)
    image_m pair r registry r_type) as (image_m_type & orig_pair_type).
  pose proof (pre_lift_arrow_equation_typed Sigma Gamma variance side W U X j (on a) (on z) image_m pair r
    W_type U_type X_type j_type (on_type a a_type) (on_type z z_type) image_m_type orig_pair_type r_type) as e_type.
  pose proof (precompose_directed_pair_typed Sigma Gamma variance side W U X j (on a) (on b) (on z)
    image_pref k W_type U_type X_type j_type (on_type a a_type) (on_type b b_type) (on_type z z_type)
    image_pref_type k_type) as pair_type.
  pose proof (lift_arrow_whiskering_interchange_typed Sigma Gamma variance side W U E X j a z m p
    W_type U_type E_type X_type j_type a_type z_type m_type p_type) as inter_m_type.
  pose proof (lift_arrow_whiskering_interchange_typed Sigma Gamma variance side W U E X j a b prefix p
    W_type U_type E_type X_type j_type a_type b_type pref_type p_type) as inter_pref_type.
  assert (inter_m_aligned : derivable Sigma (j_tm Gamma inter_m (eqT (arrv variance side W X (after a) (after z)) m_flat
    (PullbackLiftTotalArrow.move_lift_leg variance side W X (before a) (before z) (after a) (after z)
      (boundary a) (boundary z) m_pre)))).
  { rewrite lift_arrow_whiskering_interchange_shape in inter_m_type.
    exact inter_m_type. }
  assert (inter_pref_aligned : derivable Sigma (j_tm Gamma inter_prefix (eqT (arrv variance side W X (after a) (after b)) p_flat
    (PullbackLiftTotalArrow.move_lift_leg variance side W X (before a) (before b) (after a) (after b)
      (boundary a) (boundary b) p_pre)))).
  { rewrite lift_arrow_whiskering_interchange_shape in inter_pref_type.
    exact inter_pref_type. }
  destruct (LaxCommaProjectionTransport.directed_equality_endpoints Sigma Gamma variance side W X (before a) (before z)
    m_pre pair_pre e registry e_type) as (m_pre_type & pair_pre_type).
  destruct (LaxCommaProjectionTransport.directed_equality_endpoints Sigma Gamma variance side W X (after a) (after z)
    m_flat _ inter_m registry inter_m_aligned) as (m_flat_type & _).
  destruct (LaxCommaProjectionTransport.directed_equality_endpoints Sigma Gamma variance side W X (after a) (after b)
    p_flat _ inter_prefix registry inter_pref_aligned) as (p_flat_type & _).
  pose proof (pre_lift_cell_typed Sigma Gamma variance side W U X j (on b) (on z) k
    registry W_type U_type X_type j_type (on_type b b_type) (on_type z z_type) k_type) as k_pre_type.
  pose proof (pre_lift_cell_typed Sigma Gamma variance side W U X j (on a) (on b) image_pref
    registry W_type U_type X_type j_type (on_type a a_type) (on_type b b_type) image_pref_type) as p_pre_type.
  exact (precompose_normalized_typed Sigma Gamma variance side W X (before a) (before b) (before z) (after a) (after b) (after z)
    _ _ _ _ _ _ _ _ _ _ _ _ _ W_type X_type
    (before_type a a_type) (before_type b b_type) (before_type z z_type)
    (after_type a a_type) (after_type b b_type) (after_type z z_type)
    (boundary_type a a_type) (boundary_type b b_type) (boundary_type z z_type)
    m_pre_type pair_pre_type p_pre_type k_pre_type m_flat_type p_flat_type e_type pair_type inter_m_aligned inter_pref_aligned).
Qed.

Local Abbreviation over := (P.pulled W U E j).
Local Abbreviation a0 := (over a).
Local Abbreviation b0 := (over b).
Local Abbreviation z0 := (over z).
Local Abbreviation s1 := (thenm W U T j s).
Local Abbreviation a1 := (thenm W T E s1 u).
Local Abbreviation b1 := (thenm W T E s1 u').
Local Abbreviation prefix0 := (P.pulled_prefix variance side W U E T j u u' ell s).
Local Abbreviation prefix1 := (pre_lift_cell variance side W T E s1 u u' ell).
Local Abbreviation first0 := (P.pulled_m variance side W U E T j u s z m).
Local Abbreviation outgoing0 := (P.pulled_k variance side W U E X T j p u' s z k).
Local Abbreviation equation0 := (P.pulled_equation variance side W U E X T j p u u' ell s z m k r).
Local Definition alpha c := assoc3 W U T E j s c.
Local Definition fixed := reflT (mapT W E) z0.
Local Definition align := Q.chi_precompose_comparison variance side W U T E j s u u' ell.
Local Definition on_move := PullbackLiftTotalArrow.move_lift_leg variance side W X (before a) (before z)
  (after a) (after z) (boundary a) (boundary z).
Local Definition normalized_x0 := on_move m_pre.
Local Definition normalized_y0 := on_move pair_pre.
Local Definition normalized_e0 :=
  lift_transport_arrow_equation variance side W X (before a) (before z) (after a) (after z)
    (boundary a) (boundary z) m_pre pair_pre e.
Local Definition right0 := precompose_normalized_right variance side W X
  (before a) (before b) (before z) (after a) (after b) (after z) (boundary a) (boundary b) (boundary z)
  pair_pre p_pre k_pre p_flat at_pair inter_prefix.
Definition precompose_cone_normalization_data :=
  normalized_cone_step_data variance side W E X p a0 b0 z0 a1 b1 z0 (alpha u) (alpha u') fixed
    prefix0 prefix1 align first0 outgoing0 equation0 normalized_x0 normalized_y0 normalized_e0 inter_m right0.

Definition precompose_cone_normalization :=
  normalized_cone_step variance side W E X p a0 b0 z0 a1 b1 z0 (alpha u) (alpha u') fixed
    prefix0 prefix1 align first0 outgoing0 equation0 normalized_x0 normalized_y0 normalized_e0 inter_m right0
    precompose_boundary_normalization.

Local Definition precompose_normalization_changed_equation :=
  normalization_move_equation variance side W E X p a0 b0 z0 a1 b1 z0 (alpha u) (alpha u') fixed
    prefix0 prefix1 align first0 outgoing0 equation0.

Definition precompose_cone_normalization_type :=
  cone_normalization_type variance side W X (thenm W E X a1 p) (thenm W E X z0 p)
    (post_lift_cell variance side W E X a1 z0 (cone_first precompose_cone_normalization_data) p)
    (C.prefix_compose variance side W X (thenm W E X a1 p) (thenm W E X b1 p) (thenm W E X z0 p)
      (post_lift_cell variance side W E X a1 b1 prefix1 p) (cone_second precompose_cone_normalization_data))
    (cone_top precompose_cone_normalization_data) precompose_cone_normalization_data.

Theorem precompose_cone_normalization_data_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma U star) ->
  derivable Sigma (j_tm Gamma E star) -> derivable Sigma (j_tm Gamma X star) -> derivable Sigma (j_tm Gamma T star) ->
  derivable Sigma (j_tm Gamma j (mapT W U)) -> derivable Sigma (j_tm Gamma p (mapT E X)) ->
  derivable Sigma (j_tm Gamma u (mapT T E)) -> derivable Sigma (j_tm Gamma u' (mapT T E)) ->
  derivable Sigma (j_tm Gamma ell (arrv variance side T E u u')) -> derivable Sigma (j_tm Gamma s (mapT U T)) ->
  derivable Sigma (j_tm Gamma z (mapT U E)) ->
  derivable Sigma (j_tm Gamma m (arrv variance side U E a z)) ->
  derivable Sigma (j_tm Gamma k (arrv variance side U X (on b) (on z))) ->
  derivable Sigma (j_tm Gamma r (right_cone_equation variance side U E X p a b z image_pref m k)) ->
  derivable Sigma (j_tm Gamma precompose_cone_normalization precompose_cone_normalization_type).
Proof.
  intros registry W_type U_type E_type X_type T_type j_type p_type u_type u'_type ell_type s_type z_type m_type k_type r_type.
  pose proof (thenm_typed Sigma Gamma U T E s u U_type T_type E_type s_type u_type) as a_type.
  pose proof (thenm_typed Sigma Gamma U T E s u' U_type T_type E_type s_type u'_type) as b_type.
  pose proof (fun x H => thenm_typed Sigma Gamma W U E j x W_type U_type E_type j_type H) as over_type.
  pose proof (thenm_typed Sigma Gamma W U T j s W_type U_type T_type j_type s_type) as s1_type.
  pose proof (fun x H => thenm_typed Sigma Gamma W T E s1 x W_type T_type E_type s1_type H) as flat_type.
  pose proof (fun x H => assoc3_typed Sigma Gamma W U T E j s x W_type U_type T_type E_type j_type s_type H) as alpha_type.
  pose proof (pre_lift_cell_typed Sigma Gamma variance side U T E s u u' ell registry
    U_type T_type E_type s_type u_type u'_type ell_type) as prefix_type.
  pose proof (pre_lift_cell_typed Sigma Gamma variance side W U E j a b prefix registry
    W_type U_type E_type j_type a_type b_type prefix_type) as prefix0_type.
  pose proof (pre_lift_cell_typed Sigma Gamma variance side W T E s1 u u' ell registry
    W_type T_type E_type s1_type u_type u'_type ell_type) as prefix1_type.
  pose proof (right_precompose_prefix_typed Sigma Gamma variance side W U T E j s u u' ell W_type U_type T_type E_type
    j_type s_type u_type u'_type ell_type) as align_type.
  destruct (P.nested_right_cone_typed variance side W U E X T j p u u' ell s z m k r Sigma Gamma
    registry W_type U_type E_type X_type j_type p_type a_type b_type z_type prefix_type m_type k_type r_type)
    as (first_type & outgoing_type & _).
  pose proof (precompose_boundary_normalization_typed Sigma Gamma registry W_type U_type E_type X_type T_type
    j_type p_type u_type u'_type ell_type s_type z_type m_type k_type r_type) as checked.
  assert (align_checked : derivable Sigma (j_tm Gamma align (Q.moved_prefix_equality variance side W E
    a0 b0 a1 b1 (alpha u) (alpha u') prefix0 prefix1))).
  { assert (shape : Q.precompose_type variance side W U T E j s u u' ell =
      Q.moved_prefix_equality variance side W E a0 b0 a1 b1 (alpha u) (alpha u') prefix0 prefix1).
    { unfold Q.precompose_type, Q.pre_cell, alpha, P.pulled_prefix, P.pulled, P.prefix, P.a, P.b.
      reflexivity. }
    now rewrite shape in align_type. }
  pose proof (normalized_cone_step_data_typed variance side W E X p a0 b0 z0 a1 b1 z0 (alpha u) (alpha u') fixed
    prefix0 prefix1 align first0 outgoing0 equation0 normalized_x0 normalized_y0 normalized_e0 inter_m right0
    precompose_boundary_normalization Sigma Gamma registry W_type E_type X_type p_type
    (over_type a a_type) (over_type b b_type) (over_type z z_type) (flat_type u u_type) (flat_type u' u'_type)
    (over_type z z_type) (alpha_type u u_type) (alpha_type u' u'_type)
    (unary_map_refl_typed Sigma Gamma W E z0 W_type E_type (over_type z z_type))
    prefix0_type prefix1_type align_checked first_type outgoing_type) as finish.
  unfold precompose_cone_normalization_type, precompose_cone_normalization_data, precompose_cone_normalization, precompose_normalization_changed_equation.
  apply finish.
  unfold precompose_boundary_normalization_type, precompose_normalized_type,
    ChiRightPrecomposeNormalization.actual, S.previous_type, S.previous in *.
  unfold P.pulled_equation, P.pulled_comparison.
  unfold ChiRightConeNormalizationStep.old_m, ChiRightConeNormalizationStep.old_pair,
    ChiRightConeNormalizationStep.old_prefix.
  exact checked.
Qed.
End Instance.
