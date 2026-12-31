(* Rebase the right return along its two directed generator comparisons. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import FibrationUnaryWhiskering LiftCarrierFormation ProductProjectionTyping TermFormation.
From CaTTExp.Derived Require Import ChiForwardNaturality ChiRestrictionEquation ChiRightConeLiftEquality
  ChiRightRestrictionPoint ChiRightReturnFields ChiRightUnrestriction.
Import ListNotations.

Section Rebase.
Context (variance : sign) (side : side) (E X p T u u' ell V h : tm).
Local Abbreviation H := (restricted_chi_right variance side E X p T u u' ell V h).
Local Abbreviation W := (gen H 0).
Local Abbreviation t := (gen H 1).
Local Abbreviation z := (gen H 2).
Local Abbreviation m := (gen H 3).
Local Abbreviation k := (gen H 4).

Local Abbreviation directed_m := (right_return_generator_m variance side E X p T u u' ell V h).
Local Abbreviation directed_k := (right_return_generator_k variance side E X p T u u' ell V h).
Local Abbreviation returned := (right_restriction_return variance side E X p T u u' ell V h).
Local Abbreviation restricted_u := (thenm V T E h u).
Local Abbreviation restricted_u' := (thenm V T E h u').
Local Abbreviation restricted_lift := (pre_lift_cell variance side V T E h u u' ell).
Local Abbreviation returned_m := (ChiRightReturnFields.restored_m variance side E T u V h W t z m).
Local Abbreviation returned_k := (ChiRightReturnFields.restored_k variance side E X p T u' V h W t z k).
Local Definition returned_r :=
  ChiRightUnrestriction.r_at_t variance side W E X p T u u' ell V h t (thenm W V T t h)
    (reflT (mapT W T) (thenm W V T t h)) z
    (ChiRightUnrestriction.original_m variance side E X p T u u' ell V h)
    (ChiRightUnrestriction.original_k variance side E X p T u u' ell V h)
    (ChiRightUnrestriction.original_r variance side E X p T u u' ell V h).
Local Lemma return_carrier_shape : returned = lft H [returned_r; returned_k; returned_m; z; t; W] 0.
Proof.
  unfold right_restriction_return, right_unrestriction_at_cone, right_unrestriction_at_prefix,
    returned_r, ChiRightReturnFields.restored_m, ChiRightReturnFields.restored_k, ChiRightUnrestriction.r_at_t.
  reflexivity.
Qed.

Definition right_return_rebased_last :=
  right_cone_rebase variance side E X p V restricted_u restricted_u' restricted_lift W t z
    returned_m m returned_k k returned_r directed_m directed_k.
Definition right_return_carrier_rebase :=
  right_cone_rebase_lift variance side E X p V restricted_u restricted_u' restricted_lift W t z
    returned_m returned_k returned_r m k directed_m directed_k.

Theorem right_return_carrier_rebase_typed Sigma Gamma :
  definitions_ok Sigma -> derivable Sigma (j_tm Gamma E star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma p (mapT E X)) -> derivable Sigma (j_tm Gamma T star) ->
  derivable Sigma (j_tm Gamma u (mapT T E)) -> derivable Sigma (j_tm Gamma u' (mapT T E)) ->
  derivable Sigma (j_tm Gamma ell (arrv variance side T E u u')) ->
  derivable Sigma (j_tm Gamma V star) -> derivable Sigma (j_tm Gamma h (mapT V T)) ->
  derivable Sigma (j_tm Gamma right_return_carrier_rebase
    (eqm W W returned (lft H [right_return_rebased_last; k; m; z; t; W] 0))).
Proof.
  intros registry E_type X_type p_type T_type u_type u'_type ell_type V_type h_type.
  pose proof (thenm_typed Sigma Gamma V T E h u V_type T_type E_type h_type u_type) as restricted_u_type.
  pose proof (thenm_typed Sigma Gamma V T E h u' V_type T_type E_type h_type u'_type) as restricted_u'_type.
  pose proof (pre_lift_cell_typed Sigma Gamma variance side V T E h u u' ell
    registry V_type T_type E_type h_type u_type u'_type ell_type) as restricted_lift_type.
  pose proof (ChiRightUnrestriction.right_restriction_generators_typed variance side E X p T u u' ell V h
    Sigma Gamma registry E_type X_type p_type T_type u_type u'_type ell_type V_type h_type) as args.
  destruct (read_right_cone Sigma Gamma variance side E X p V restricted_u restricted_u' restricted_lift
    W t z m k (gen H 5) args) as (left_fields & k_type & _).
  destruct (read_left_cone Sigma Gamma variance side E V restricted_u W t z m left_fields)
    as (W_type & t_type & z_type & m_type).
  pose proof (right_restriction_return_typed variance side E X p T u u' ell V h
    Sigma Gamma registry E_type X_type p_type T_type u_type u'_type ell_type V_type h_type) as carrier.
  change (derivable Sigma (j_tm Gamma returned (mapT W W))) in carrier.
  rewrite return_carrier_shape in carrier.
  apply term_derivation_iff in carrier as (premises & rule & checked).
  destruct (lift_rule_inputs _ _ _ _ _ _ _ rule checked) as (_ & _ & _ & return_fields).
  destruct (read_right_cone Sigma Gamma variance side E X p V restricted_u restricted_u' restricted_lift
    W t z returned_m returned_k returned_r return_fields) as (left_fields_returned & returned_k_type & returned_r_type).
  destruct (read_left_cone Sigma Gamma variance side E V restricted_u W t z returned_m left_fields_returned)
    as (_ & _ & _ & returned_m_type).
  destruct (right_return_generators_typed variance side E X p T u u' ell V h Sigma Gamma registry E_type X_type p_type T_type u_type u'_type
    ell_type V_type h_type) as (m_path & k_path).
  pose proof (right_cone_rebase_lift_typed Sigma Gamma variance side E X p V restricted_u restricted_u' restricted_lift
    W t z returned_m returned_k returned_r m k directed_m directed_k registry
    E_type X_type p_type V_type restricted_u_type restricted_u'_type restricted_lift_type W_type t_type z_type
    returned_m_type returned_k_type returned_r_type m_type k_type m_path k_path) as rebased.
  unfold right_return_carrier_rebase. rewrite return_carrier_shape.
  exact rebased.
Qed.
End Rebase.
