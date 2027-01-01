(* The right restriction return recovers the carrier lift of each supplied cone. *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CanonicalCylinderPostcomposition CylinderEvaluationPostcomposition FibrationUnaryWhiskering LiftCarrierFormation
  Presupposition ProductProjectionTyping PullbackLiftTotalArrow RecordedSignatureSyntax ResidualFormation ResultTypeFormation SubstitutionJudgment TermFormation UnaryMapEquations.
From CaTTExp.Derived Require Import ChiConeStructures ChiForwardNaturality ChiRightConeLiftEquality ChiRightConeTopChange ChiRightConeTyping ChiRightPrefixReturn
  ChiRightReturnedLast ChiRightReturnedLastInstance ChiRightRestrictionNaturality ChiRightRestrictionPoint ChiRightReturnFields ChiRightUnrestriction
  ChiRightUnrestrictionCongruence ChiRestrictionEquation ChiTriangleTransportCancellation LastCarrierUnits LastLiftTopChange.
Import ListNotations.
Module Last := ChiRightReturnedLast.

Section Identity.
Context (variance : sign) (side : side) (E X p T u u' ell V h : tm).
Local Abbreviation H := (restricted_chi_right variance side E X p T u u' ell V h).
Context (W t z m k r : tm).
Local Abbreviation restricted_u := (thenm V T E h u).
Local Abbreviation restricted_u' := (thenm V T E h u').
Local Abbreviation restricted_arrow := (pre_lift_cell variance side V T E h u u' ell).
Local Abbreviation C := (right_cone_comparison_type variance side E X p V restricted_u restricted_u' restricted_arrow W t z m k).
Local Abbreviation s := (thenm W V T t h).
Local Abbreviation coord := (reflT (mapT W T) s).
Local Abbreviation rm := (restrict_m variance side E T u V h W t z m).
Local Abbreviation rk := (restrict_k variance side E X p T u' V h W t z k).
Local Abbreviation rr := (cone_comparison variance side E X p T u u' ell V h W t z m k r).
Definition right_return_at_cone :=
  right_unrestriction_at_cone variance side W E X p T u u' ell V h t s coord z rm rk rr.
Local Definition inverse := right_unrestriction_at_prefix variance side W E X p T u u' ell V h
  t s coord z rm rk rr (inverse_right_prefix variance side W V T E t h u u' ell).
Local Abbreviation m'' := (Last.m'' variance side W E T u V h t z m).
Local Abbreviation k'' := (Last.k'' variance side W E X p T u' V h t z k).
Local Abbreviation r'' := (Last.r'' variance side W E X p T u u' ell V h t z m k r).
Local Definition rebased_last := right_returned_last_rebased variance side W E X p T u u' ell V h t z m k r.
Local Definition rebased := lft H [rebased_last; k; m; z; t; W] 0.
Local Definition self := lft H [r; k; m; z; t; W] 0.
Local Definition use_inverse :=
  right_unrestriction_prefix_comparison variance side W E X p T u u' ell V h t s coord z rm rk rr
    (ChiRightUnrestriction.prefix_readout variance side W V T E t h u u' ell s coord)
    (inverse_right_prefix variance side W V T E t h u u' ell)
    (right_prefix_return variance side W V T E t h u u' ell).
Local Definition use_rebase :=
  right_cone_rebase_lift variance side E X p V restricted_u restricted_u' restricted_arrow W t z
    m'' k'' r'' m k (right_return_m variance side E T u V h W t z m) (right_return_k variance side E X p T u' V h W t z k).
Local Definition use_last :=
  last_lift_top_change true (gap_at side) H W C [k; m; z; t; W] rebased_last r
    (right_returned_last variance side W E X p T u u' ell V h t z m k r).
Definition right_return_to_lift :=
  cylinder_endpoint_chain W (gen H 0) right_return_at_cone inverse self use_inverse
    (cylinder_endpoint_chain W (gen H 0) inverse rebased self use_rebase use_last).

Local Opaque pre_lift_cell post_lift_cell thenm assoc3 postc PullbackLiftTotalArrow.move_lift_leg
  ChiRestrictionEquation.seq_ ChiRestrictionEquation.prefix_comparison reverse_transport_readout.

Theorem right_return_to_lift_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma E star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma p (mapT E X)) -> derivable Sigma (j_tm Gamma T star) ->
  derivable Sigma (j_tm Gamma u (mapT T E)) -> derivable Sigma (j_tm Gamma u' (mapT T E)) ->
  derivable Sigma (j_tm Gamma ell (arrv variance side T E u u')) ->
  derivable Sigma (j_tm Gamma V star) -> derivable Sigma (j_tm Gamma h (mapT V T)) ->
  derivable Sigma (j_args Gamma [r;k;m;z;t;W] (sg_ctx (entries H))) ->
  derivable Sigma (j_tm Gamma right_return_to_lift (eqm W (gen H 0) right_return_at_cone self)).
Proof.
  intros registry E_type X_type p_type T_type u_type u'_type ell_type V_type h_type fields.
  destruct (read_right_cone Sigma Gamma variance side E X p V restricted_u restricted_u' restricted_arrow W t z m k r fields)
    as (left & k_type & r_type).
  destruct (read_left_cone Sigma Gamma variance side E V restricted_u W t z m left)
    as (W_type & t_type & z_type & m_type).
  pose proof (thenm_typed Sigma Gamma V T E h u V_type T_type E_type h_type u_type) as ru_type.
  pose proof (thenm_typed Sigma Gamma V T E h u' V_type T_type E_type h_type u'_type) as ru'_type.
  pose proof (pre_lift_cell_typed Sigma Gamma variance side V T E h u u' ell
    registry V_type T_type E_type h_type u_type u'_type ell_type) as re_type.
  destruct (chi_right_structure Sigma Gamma variance side E X p V restricted_u restricted_u' restricted_arrow
    registry E_type X_type p_type V_type ru_type ru'_type re_type) as (signed & _).
  pose proof (thenm_typed Sigma Gamma W V T t h W_type V_type T_type t_type h_type) as s_type.
  pose proof (unary_map_refl_typed Sigma Gamma W T s W_type T_type s_type) as coord_type.
  pose proof (chi_right_restriction_point_typed Sigma Gamma variance side E X p T u u' ell V h W t z m k r
    registry E_type X_type p_type T_type u_type u'_type ell_type V_type h_type fields) as restricted.
  pose proof (right_prefix_return_typed Sigma Gamma variance side W V T E t h u u' ell
    W_type V_type T_type E_type t_type h_type u_type u'_type ell_type) as prefix.
  pose proof (right_unrestriction_prefix_comparison_typed variance side W E X p T u u' ell V h t s coord
    z rm rk rr Sigma Gamma _ _ _ registry E_type X_type p_type T_type u_type u'_type ell_type V_type h_type
    t_type coord_type restricted prefix) as first.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry first)) as first_formed.
  destruct (typed_cell_endpoints _ _ _ _ _ _ _ first_formed) as (original_type & inverse_type).
  change (derivable Sigma (j_tm Gamma (lft H [r''; k''; m''; z; t; W] 0) (mapT W (gen H 0)))) in inverse_type.
  pose proof inverse_type as inverse_lift.
  apply term_derivation_iff in inverse_lift as (premises & row & checked).
  destruct (lift_rule_inputs _ _ _ _ _ _ _ row checked) as (_ & _ & _ & returned_fields).
  destruct (read_right_cone Sigma Gamma variance side E X p V restricted_u restricted_u' restricted_arrow W t z
    m'' k'' r'' returned_fields) as (returned_left & returned_k_type & returned_r_type).
  destruct (read_left_cone Sigma Gamma variance side E V restricted_u W t z m'' returned_left) as (_ & _ & _ & returned_m_type).
  destruct (right_return_arrows_typed variance side E X p T u u' V h W t z m k Sigma Gamma ell r
    registry E_type X_type p_type T_type u_type u'_type V_type h_type fields) as (m_return & k_return).
  pose proof (right_cone_rebase_lift_typed Sigma Gamma variance side E X p V restricted_u restricted_u' restricted_arrow
    W t z m'' k'' r'' m k _ _ registry E_type X_type p_type V_type ru_type ru'_type re_type
    W_type t_type z_type returned_m_type returned_k_type returned_r_type m_type k_type m_return k_return) as second.
  pose proof (right_returned_last_typed variance side W E X p T u u' ell V h t z m k r Sigma Gamma
    registry E_type X_type p_type T_type u_type u'_type ell_type V_type h_type fields) as top_comparison.
  assert (C_shape : C =
    eqT (arrv variance side W X (Last.on W E X p (Last.nested W E T V h t u)) (Last.on W E X p z))
      (Last.x variance side W E X p T u V h t z m) (Last.y variance side W E X p T u u' ell V h t z k)).
  { rewrite ChiRightUnrestriction.right_comparison_shape. reflexivity. }
  unfold right_returned_last_type in top_comparison.
  rewrite <- C_shape in top_comparison.
  change (derivable Sigma (j_tm Gamma
    (right_returned_last variance side W E X p T u u' ell V h t z m k r) (eqT C rebased_last r))) in top_comparison.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry r_type)) as C_formed.
  assert (rebased_last_type : derivable Sigma (j_tm Gamma rebased_last C)).
  { pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry top_comparison)) as top_formed.
    destruct variance, side; now apply typed_cell_endpoints in top_formed as [typed _]. }
  pose proof (right_cone_tail_args Sigma Gamma variance side E X p V restricted_u restricted_u' restricted_arrow
    W t z m k left k_type) as tail.
  pose proof (right_cone_top_change_typed Sigma Gamma variance side E X p V restricted_u restricted_u' restricted_arrow
    W t z m k rebased_last r _ registry signed tail C_formed rebased_last_type r_type top_comparison) as third.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry second)) as second_formed.
  destruct (typed_cell_endpoints _ _ _ _ _ _ _ second_formed) as (_ & rebased_type).
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry third)) as third_formed.
  destruct (typed_cell_endpoints _ _ _ _ _ _ _ third_formed) as (_ & self_type).
  destruct (Logic.proj1 (maps_formation_iff Sigma Gamma [W] (gen H 0))
    (Logic.proj2 (term_presupposition _ _ _ _ registry self_type))) as (_ & H_type & _).
  pose proof (cylinder_endpoint_chain_typed Sigma Gamma W (gen H 0) inverse rebased self _ _
    W_type H_type inverse_type rebased_type self_type second third) as tail1.
  exact (cylinder_endpoint_chain_typed Sigma Gamma W (gen H 0) right_return_at_cone inverse self _ _
    W_type H_type original_type inverse_type self_type first tail1).
Qed.
End Identity.
