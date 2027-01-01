(* The right restriction return is the identity on the restricted right cone. *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CanonicalCylinderPostcomposition CylinderEvaluationPostcomposition FibrationUnaryWhiskering LiftCarrierFormation
  Presupposition ProductProjectionTyping PullbackLiftTotalArrow RecordedSignatureSyntax ResultTypeFormation SubstitutionJudgment TermFormation.
From CaTTExp.Derived Require Import ChiConeStructures ChiForwardNaturality ChiRightConeLiftEquality ChiRightConeTopChange ChiRightConeTyping
  ChiRightReturnedLast ChiRightReturnedLastInstance ChiRightRestrictionNaturality ChiRightRestrictionPoint ChiRightReturnFields ChiRightUnrestriction
  ChiRightUnrestrictionCongruence ChiRestrictionEquation ChiTriangleTransportCancellation LastCarrierUnits LastLiftTopChange.
Import ListNotations.
Module Last := ChiRightReturnedLast.

Section Identity.
Context (variance : sign) (side : side) (E X p T u u' ell V h : tm).
Local Abbreviation H := (restricted_chi_right variance side E X p T u u' ell V h).
Local Abbreviation W := (gen H 0).
Local Abbreviation t := (gen H 1).
Local Abbreviation z := (gen H 2).
Local Abbreviation m := (gen H 3).
Local Abbreviation k := (gen H 4).
Local Abbreviation r := (gen H 5).
Local Abbreviation restricted_u := (thenm V T E h u).
Local Abbreviation restricted_u' := (thenm V T E h u').
Local Abbreviation restricted_arrow := (pre_lift_cell variance side V T E h u u' ell).
Local Abbreviation C := (right_cone_comparison_type variance side E X p V restricted_u restricted_u' restricted_arrow W t z m k).
Local Definition original := right_restriction_return variance side E X p T u u' ell V h.
Local Definition inverse := right_restriction_return_with_inverse_prefix variance side E X p T u u' ell V h.
Local Abbreviation m'' := (Last.m'' variance side W E T u V h t z m).
Local Abbreviation k'' := (Last.k'' variance side W E X p T u' V h t z k).
Local Abbreviation r'' := (Last.r'' variance side W E X p T u u' ell V h t z m k r).
Local Definition rebased_last := right_returned_last_rebased variance side W E X p T u u' ell V h t z m k r.
Local Definition rebased := lft H [rebased_last; k; m; z; t; W] 0.
Local Definition self := lft H [r; k; m; z; t; W] 0.
Local Definition use_inverse := right_restriction_prefix_comparison variance side E X p T u u' ell V h.
Local Definition use_rebase :=
  right_cone_rebase_lift variance side E X p V restricted_u restricted_u' restricted_arrow W t z
    m'' k'' r'' m k (right_return_m variance side E T u V h W t z m) (right_return_k variance side E X p T u' V h W t z k).
Local Definition use_last :=
  last_lift_top_change true (gap_at side) H W C [k; m; z; t; W] rebased_last r
    (right_returned_last variance side W E X p T u u' ell V h t z m k r).
Local Definition use_unit := last_first_carrier_unit (firstn 5 (entries H)).

Definition right_return_identity :=
  cylinder_endpoint_chain W W original inverse (id_ob W) use_inverse
    (cylinder_endpoint_chain W W inverse rebased (id_ob W) use_rebase
      (cylinder_endpoint_chain W W rebased self (id_ob W) use_last use_unit)).

Local Opaque pre_lift_cell post_lift_cell thenm assoc3 postc PullbackLiftTotalArrow.move_lift_leg
  ChiRestrictionEquation.seq_ ChiRestrictionEquation.prefix_comparison reverse_transport_readout.

Theorem right_return_identity_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma E star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma p (mapT E X)) -> derivable Sigma (j_tm Gamma T star) ->
  derivable Sigma (j_tm Gamma u (mapT T E)) -> derivable Sigma (j_tm Gamma u' (mapT T E)) ->
  derivable Sigma (j_tm Gamma ell (arrv variance side T E u u')) ->
  derivable Sigma (j_tm Gamma V star) -> derivable Sigma (j_tm Gamma h (mapT V T)) ->
  derivable Sigma (j_tm Gamma right_return_identity (eqm W W original (id_ob W))).
Proof.
  intros registry E_type X_type p_type T_type u_type u'_type ell_type V_type h_type.
  pose proof (ChiRightUnrestriction.right_restriction_generators_typed variance side E X p T u u' ell V h
    Sigma Gamma registry E_type X_type p_type T_type u_type u'_type ell_type V_type h_type) as fields.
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
  pose proof (right_restriction_prefix_comparison_typed variance side E X p T u u' ell V h Sigma Gamma
    registry E_type X_type p_type T_type u_type u'_type ell_type V_type h_type) as first.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry first)) as first_formed.
  destruct (typed_cell_endpoints _ _ _ _ _ _ _ first_formed) as (original_type & inverse_type).
  change (derivable Sigma (j_tm Gamma (lft H [r''; k''; m''; z; t; W] 0) (mapT W W))) in inverse_type.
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
  assert (shape : Sg Last (firstn 5 (entries H) ++ [carrier]) = H).
  { destruct variance, side; reflexivity. }
  assert (generated : gens H = [r; k; m; z; t; W]).
  { destruct (ChiRightRestrictionNaturality.right_cone_widths variance side E X p V restricted_u restricted_u' restricted_arrow) as (width & _).
    change (sg_size H = 6) in width.
    unfold gens. now rewrite width. }
  pose proof (last_first_carrier_unit_typed (firstn 5 (entries H)) Sigma Gamma registry) as fourth.
  change (operation_entries (entries (Sg Last (firstn 5 (entries H) ++ [carrier]))) ->
    signature_over Sigma Gamma Last (entries (Sg Last (firstn 5 (entries H) ++ [carrier]))) ->
    derivable Sigma (j_tm Gamma use_unit
      (eqm (gen (Sg Last (firstn 5 (entries H) ++ [carrier])) 0)
        (gen (Sg Last (firstn 5 (entries H) ++ [carrier])) 0)
        (lft (Sg Last (firstn 5 (entries H) ++ [carrier])) (gens (Sg Last (firstn 5 (entries H) ++ [carrier]))) 0)
        (id_ob (gen (Sg Last (firstn 5 (entries H) ++ [carrier])) 0))))) in fourth.
  rewrite shape, generated in fourth.
  pose proof (right_cone_operations variance side E X p V restricted_u restricted_u' restricted_arrow) as operations.
  specialize (fourth operations signed).
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry second)) as second_formed.
  destruct (typed_cell_endpoints _ _ _ _ _ _ _ second_formed) as (_ & rebased_type).
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry fourth)) as fourth_formed.
  destruct (typed_cell_endpoints _ _ _ _ _ _ _ fourth_formed) as (self_type & id_type).
  pose proof (cylinder_endpoint_chain_typed Sigma Gamma W W rebased self (id_ob W) _ _
    W_type W_type rebased_type self_type id_type third fourth) as tail0.
  pose proof (cylinder_endpoint_chain_typed Sigma Gamma W W inverse rebased (id_ob W) _ _
    W_type W_type inverse_type rebased_type id_type second tail0) as tail1.
  exact (cylinder_endpoint_chain_typed Sigma Gamma W W original inverse (id_ob W) _ _
    W_type W_type original_type inverse_type id_type first tail1).
Qed.
End Identity.
