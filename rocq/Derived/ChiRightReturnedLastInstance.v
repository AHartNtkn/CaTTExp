(* Instantiate the right-return equation calculation at any restricted cone. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import FibrationUnaryWhiskering LiftCarrierFormation ProductProjectionTyping
  SelfPullSupportingCoherences SphereBridgeTyping TermFormation UnaryMapEquations UnaryWhiskeringEquations.
From CaTTExp.Derived Require Import ChiForwardNaturality ChiOutgoingTransportReturn ChiRestrictionEquation
  ChiRightReturnedComposition ChiRightReturnedEquationCore ChiRightReturnedLast ChiRightReturnedPost ChiRightPrefixReturn
  ChiRightRestrictionPoint ChiRightReturnFields ChiRightUnrestriction ChiRightUnrestrictionCongruence
  ChiTriangleTransportCancellation.
Import ListNotations.
Module Last := ChiRightReturnedLast.

Section Instance.
Context (variance : sign) (side : side) (W E X p T u u' ell V h t z m k r : tm).
Local Abbreviation H := (restricted_chi_right variance side E X p T u u' ell V h).
Local Abbreviation s := (Last.s W T V h t).
Local Abbreviation flat := (Last.flat W E T V h t).
Local Abbreviation nested := (Last.nested W E T V h t).
Local Abbreviation on := (Last.on W E X p).
Local Abbreviation associate := (Last.assoc_path W E T V h t).
Local Abbreviation reverse := (Last.reverse_path W E T V h t).
Local Abbreviation m' := (Last.m' variance side W E T u V h t z m).
Local Abbreviation k' := (Last.k' variance side W E X p T u' V h t z k).
Local Abbreviation m'' := (Last.m'' variance side W E T u V h t z m).
Local Abbreviation k'' := (Last.k'' variance side W E X p T u' V h t z k).
Local Abbreviation r' := (Last.r' variance side W E X p T u u' ell V h t z m k r).
Local Abbreviation r'' := (Last.r'' variance side W E X p T u u' ell V h t z m k r).
Local Abbreviation prefix := (Last.backward variance side W E T u u' ell V h t).
Local Abbreviation a := (on (nested u)).
Local Abbreviation A := (on (flat u)).
Local Abbreviation c := (on z).
Local Abbreviation x0 := (Last.x0 variance side W E X p T u V h t z m).
Local Abbreviation x := (Last.x variance side W E X p T u V h t z m).
Local Abbreviation y := (Last.y variance side W E X p T u u' ell V h t z k).
Local Abbreviation y4 := (Last.y4 variance side W E X p T u u' ell V h t z k).
Local Abbreviation f0 := (Last.f0 variance side W E X p T u V h t z m).
Local Abbreviation f4 := (Last.f4 variance side W E X p T u u' ell V h t z k).
Local Abbreviation F := (arrv variance side W X A c).
Local Abbreviation R := (arrv variance side W X a c).

Local Opaque pre_lift_cell post_lift_cell thenm assoc3 postc PullbackLiftTotalArrow.move_lift_leg
  ChiRestrictionEquation.seq_ ChiRestrictionEquation.prefix_comparison reverse_transport_readout.

Theorem right_returned_last_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma E star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma p (mapT E X)) -> derivable Sigma (j_tm Gamma T star) ->
  derivable Sigma (j_tm Gamma u (mapT T E)) -> derivable Sigma (j_tm Gamma u' (mapT T E)) ->
  derivable Sigma (j_tm Gamma ell (arrv variance side T E u u')) ->
  derivable Sigma (j_tm Gamma V star) -> derivable Sigma (j_tm Gamma h (mapT V T)) ->
  derivable Sigma (j_args Gamma [r; k; m; z; t; W] (sg_ctx (entries H))) ->
  derivable Sigma (j_tm Gamma (right_returned_last variance side W E X p T u u' ell V h t z m k r)
    (right_returned_last_type variance side W E X p T u u' ell V h t z m k r)).
Proof.
  intros registry E_type X_type p_type T_type u_type u'_type ell_type V_type h_type fields.
  destruct (read_right_cone Sigma Gamma variance side E X p V (thenm V T E h u) (thenm V T E h u') _
    W t z m k r fields) as (left_fields & k_type & r_type).
  destruct (read_left_cone Sigma Gamma variance side E V (thenm V T E h u) W t z m left_fields)
    as (W_type & t_type & z_type & m_type).
  pose proof (thenm_typed Sigma Gamma W V T t h W_type V_type T_type t_type h_type) as s_type.
  pose proof (unary_map_refl_typed Sigma Gamma W T s W_type T_type s_type) as coordinate_type.
  pose proof (chi_right_restriction_point_typed Sigma Gamma variance side E X p T u u' ell V h W t z m k r
    registry E_type X_type p_type T_type u_type u'_type ell_type V_type h_type fields) as forwarded.
  destruct (read_right_cone Sigma Gamma variance side E X p T u u' ell W s z m' k' r' forwarded)
    as (_ & _ & forward_type).
  pose proof (right_prefix_return_typed Sigma Gamma variance side W V T E t h u u' ell
    W_type V_type T_type E_type t_type h_type u_type u'_type ell_type) as prefix_compare.
  unfold right_prefix_return_type, moved_prefix_equality in prefix_compare.
  destruct (Last.pasted_equation_endpoints Sigma Gamma variance side W E (nested u) (nested u') _ _ _ _ _
    registry prefix_compare) as (_ & prefix_type).
  pose proof (right_unrestriction_at_prefix_typed variance side W E X p T u u' ell V h t s
    (reflT (mapT W T) s) z m' k' r' Sigma Gamma prefix registry E_type X_type p_type T_type u_type u'_type
    ell_type V_type h_type t_type coordinate_type forwarded prefix_type) as returned.
  change (derivable Sigma (j_tm Gamma (lft H [r''; k''; m''; z; t; W] 0) (mapT W (gen H 0)))) in returned.
  apply term_derivation_iff in returned as (premises & row & checked).
  destruct (lift_rule_inputs _ _ _ _ _ _ _ row checked) as (_ & _ & _ & return_fields).
  destruct (read_right_cone Sigma Gamma variance side E X p V (thenm V T E h u) (thenm V T E h u') _
    W t z m'' k'' r'' return_fields) as (returned_left & returned_k_type & backward_type).
  destruct (read_left_cone Sigma Gamma variance side E V (thenm V T E h u) W t z m'' returned_left)
    as (_ & _ & _ & returned_m_type).
  destruct (right_return_arrows_typed variance side E X p T u u' V h W t z m k Sigma Gamma ell r
    registry E_type X_type p_type T_type u_type u'_type V_type h_type fields) as (m_return & k_return).
  pose proof (thenm_typed Sigma Gamma V T E h u V_type T_type E_type h_type u_type) as restricted_u_type.
  pose proof (thenm_typed Sigma Gamma V T E h u' V_type T_type E_type h_type u'_type) as restricted_u'_type.
  pose proof (thenm_typed Sigma Gamma W V E t _ W_type V_type E_type t_type restricted_u_type) as nested_u_type.
  pose proof (thenm_typed Sigma Gamma W V E t _ W_type V_type E_type t_type restricted_u'_type) as nested_u'_type.
  pose proof (thenm_typed Sigma Gamma W T E s u W_type T_type E_type s_type u_type) as flat_u_type.
  pose proof (thenm_typed Sigma Gamma W E X (nested u) p W_type E_type X_type nested_u_type p_type) as a_type.
  pose proof (thenm_typed Sigma Gamma W E X (nested u') p W_type E_type X_type nested_u'_type p_type) as b_type.
  pose proof (thenm_typed Sigma Gamma W E X (flat u) p W_type E_type X_type flat_u_type p_type) as A_type.
  pose proof (thenm_typed Sigma Gamma W E X z p W_type E_type X_type z_type p_type) as c_type.
  pose proof (assoc3_typed Sigma Gamma W V T E t h u W_type V_type T_type E_type t_type h_type u_type) as assoc_type.
  pose proof (ChiRightReturnFields.back_typed Sigma Gamma W T E s u (nested u) (associate u)
    registry W_type T_type E_type s_type u_type nested_u_type assoc_type) as reverse_type.
  pose proof (unary_map_refl_typed Sigma Gamma W E z W_type E_type z_type) as z_refl.
  pose proof (sphere_post_equation_typed Sigma Gamma W E X (flat u) (nested u) (associate u) p
    registry W_type E_type X_type flat_u_type nested_u_type assoc_type p_type) as forward_path_type.
  pose proof (sphere_post_equation_typed Sigma Gamma W E X (nested u) (flat u) (reverse u) p
    registry W_type E_type X_type nested_u_type flat_u_type reverse_type p_type) as back_path_type.
  pose proof (sphere_post_equation_typed Sigma Gamma W E X z z _ p
    registry W_type E_type X_type z_type z_type z_refl p_type) as unit_type.
  pose proof (ChiRightReturnFields.posted_loop_typed Sigma Gamma W T E s u (nested u) (associate u) X p
    W_type T_type E_type X_type s_type u_type p_type nested_u_type assoc_type) as source_type.
  pose proof (ChiRightReturnFields.posted_unit_typed Sigma Gamma W E X p z
    W_type E_type X_type p_type z_type) as target_type.
  pose proof (pre_lift_cell_typed Sigma Gamma variance side V T E h u u' ell
    registry V_type T_type E_type h_type u_type u'_type ell_type) as restricted_map_type.
  pose proof (pre_lift_cell_typed Sigma Gamma variance side W V E t _ _ _
    registry W_type V_type E_type t_type restricted_u_type restricted_u'_type restricted_map_type) as restricted_type.
  pose proof (post_lift_cell_typed Sigma Gamma variance side W E X (nested u) (nested u') _ p
    registry W_type E_type X_type nested_u_type nested_u'_type restricted_type p_type) as pref_type.
  pose proof (ChiOutgoingTransportReturn.change_outgoing_typed Sigma Gamma variance side W X a (on (nested u')) c
    _ k'' k _ W_type X_type a_type b_type c_type pref_type returned_k_type k_type k_return) as back3_type.
  pose proof (post_lift_arrow_equation_typed Sigma Gamma variance side W E X p (nested u) z m'' m _
    W_type E_type X_type p_type nested_u_type z_type returned_m_type m_type m_return) as left_type.
  pose proof (right_returned_post_typed variance side W E X p T u V h t z m Sigma Gamma
    registry W_type E_type X_type T_type V_type p_type u_type h_type t_type z_type m_type) as left_compare.
  pose proof (right_returned_composition_typed variance side W E X p T u u' ell V h t z k Sigma Gamma
    registry W_type E_type X_type T_type V_type p_type u_type u'_type h_type t_type ell_type z_type k_type) as right_compare.
  pose proof (right_returned_equation_core_typed variance side W E X p T u u' ell V h t z m k r Sigma Gamma
    registry E_type X_type p_type T_type u_type V_type h_type fields) as naturality.
  rewrite ChiRightUnrestriction.right_comparison_shape in r_type, forward_type, backward_type.
  exact (Last.right_last_from_comparisons variance side W E X p T u u' ell V h t z m k r Sigma Gamma
    registry W_type X_type a_type A_type c_type forward_path_type back_path_type unit_type source_type target_type
    r_type forward_type backward_type left_type back3_type left_compare right_compare naturality).
Qed.
End Instance.
