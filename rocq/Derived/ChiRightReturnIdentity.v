(* At the restricted generators, the right return recovers the identity. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CanonicalCylinderPostcomposition CylinderEvaluationPostcomposition FibrationUnaryWhiskering
  Presupposition ProductProjectionTyping RecordedSignatureSyntax ResultTypeFormation TermFormation.
From CaTTExp.Derived Require Import ChiConeStructures ChiForwardNaturality ChiRightConeTopChange ChiRightRestrictionNaturality ChiRightRestrictionPoint
  ChiRightReturnAtCone ChiRightUnrestriction ChiRestrictionEquation LastCarrierUnits.
Import ListNotations.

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
Local Definition original := right_restriction_return variance side E X p T u u' ell V h.
Local Definition self := lft H [r; k; m; z; t; W] 0.
Local Definition to_lift := right_return_to_lift variance side E X p T u u' ell V h W t z m k r.
Local Definition use_unit := last_first_carrier_unit (firstn 5 (entries H)).
Definition right_return_identity :=
  cylinder_endpoint_chain W W original self (id_ob W) to_lift use_unit.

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
  pose proof (right_return_to_lift_typed variance side E X p T u u' ell V h W t z m k r Sigma Gamma
    registry E_type X_type p_type T_type u_type u'_type ell_type V_type h_type fields) as lift_path.
  destruct (read_right_cone Sigma Gamma variance side E X p V restricted_u restricted_u' restricted_arrow W t z m k r fields)
    as (left & _).
  destruct (read_left_cone Sigma Gamma variance side E V restricted_u W t z m left) as (W_type & _).
  pose proof (thenm_typed Sigma Gamma V T E h u V_type T_type E_type h_type u_type) as ru_type.
  pose proof (thenm_typed Sigma Gamma V T E h u' V_type T_type E_type h_type u'_type) as ru'_type.
  pose proof (pre_lift_cell_typed Sigma Gamma variance side V T E h u u' ell
    registry V_type T_type E_type h_type u_type u'_type ell_type) as re_type.
  destruct (chi_right_structure Sigma Gamma variance side E X p V restricted_u restricted_u' restricted_arrow
    registry E_type X_type p_type V_type ru_type ru'_type re_type) as (signed & _).
  assert (shape : Sg Last (firstn 5 (entries H) ++ [carrier]) = H).
  { destruct variance, side; reflexivity. }
  assert (generated : gens H = [r; k; m; z; t; W]).
  { destruct (ChiRightRestrictionNaturality.right_cone_widths variance side E X p V restricted_u restricted_u' restricted_arrow) as (width & _).
    change (sg_size H = 6) in width. unfold gens. now rewrite width. }
  pose proof (last_first_carrier_unit_typed (firstn 5 (entries H)) Sigma Gamma registry) as unit.
  change (operation_entries (entries (Sg Last (firstn 5 (entries H) ++ [carrier]))) ->
    signature_over Sigma Gamma Last (entries (Sg Last (firstn 5 (entries H) ++ [carrier]))) ->
    derivable Sigma (j_tm Gamma use_unit
      (eqm (gen (Sg Last (firstn 5 (entries H) ++ [carrier])) 0)
        (gen (Sg Last (firstn 5 (entries H) ++ [carrier])) 0)
        (lft (Sg Last (firstn 5 (entries H) ++ [carrier])) (gens (Sg Last (firstn 5 (entries H) ++ [carrier]))) 0)
        (id_ob (gen (Sg Last (firstn 5 (entries H) ++ [carrier])) 0))))) in unit.
  rewrite shape, generated in unit.
  pose proof (right_cone_operations variance side E X p V restricted_u restricted_u' restricted_arrow) as operations.
  specialize (unit operations signed).
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry lift_path)) as lift_formed.
  destruct (typed_cell_endpoints _ _ _ _ _ _ _ lift_formed) as (return_type & self_type).
  pose proof (object_identity_typed Sigma Gamma W W_type) as id_type.
  unfold right_return_identity.
  exact (cylinder_endpoint_chain_typed Sigma Gamma W W original self (id_ob W) _ _
    W_type W_type return_type self_type id_type lift_path unit).
Qed.
End Identity.
