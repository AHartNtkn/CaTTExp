(* The canonical map projection paths of a left-cone carrier lift. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import FibrationCommaFormation JudgmentPresentations LiftCarrierFormation TermFormation.
From CaTTExp.Derived Require Import ChiForwardNaturality.
Import ListNotations.

Section Coordinates.
Context (variance : sign) (side : side) (E T u : tm).
Local Abbreviation L := (Lsg variance side T E u).

Definition left_coordinate_beta (first : bool) W t z m :=
  cone_beta L [m; z; t; W] (if first then 1 else 2).

Theorem left_lift_coordinate_pair_typed Sigma Gamma W t z m :
  definitions_ok Sigma -> derivable Sigma (j_tm Gamma T star) -> derivable Sigma (j_tm Gamma E star) ->
  derivable Sigma (j_tm Gamma u (mapT T E)) ->
  derivable Sigma (j_tm Gamma (lft L [m; z; t; W] 0) (mapT W (gen L 0))) ->
  derivable Sigma (j_tm Gamma (left_coordinate_beta true W t z m)
    (eqm W T (thenm W (gen L 0) T (lft L [m; z; t; W] 0) (gen L 1)) t)) /\
  derivable Sigma (j_tm Gamma (left_coordinate_beta false W t z m)
    (eqm W E (thenm W (gen L 0) E (lft L [m; z; t; W] 0) (gen L 2)) z)).
Proof.
  intros registry T_type E_type u_type lift.
  apply term_derivation_iff in lift as (ps & row & premises).
  destruct (lift_rule_inputs _ _ _ _ _ _ _ row premises) as (_ & _ & _ & arguments).
  destruct (read_left_cone Sigma Gamma variance side E T u W t z m arguments)
    as (W_type & t_type & z_type & m_type).
  exact (Logic.proj2 (fibration_comma_lift_typed Sigma Gamma variance side T E u W t z m registry
    T_type E_type u_type W_type t_type z_type m_type)).
Qed.
End Coordinates.
