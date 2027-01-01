(* Project the comparison with a supplied comma morphism to its first component. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Derived Require Import ChiCommaEndomorphism ChiCommaReturn ChiCommaProjectionFrame ChiCommaProjectionMotive.
From CaTTExp.Derived Require Import ChiCommaProjectionTerm.
Import ChiCommaProjectionPoint ChiCommaProjectionReadout.
Import ListNotations.
(* Prefer unfolding local formulas when checking the specialized comparison. *)
Local Strategy 1000 [thenm].

Section Compatibility.
Context (variance : sign) (side : side) (V E a W u y g k beta_first beta_second directed : tm).
Local Abbreviation J := (comma_sg variance side V E a).
Local Abbreviation U := (gen J 0).
Local Abbreviation target := (thenm W U V k (gen J 1)).
Local Abbreviation first := (ChiCommaReturn.first variance side V E a W u y g k beta_first).
Local Abbreviation second := (ChiCommaReturn.second variance side V E a W u y g k beta_first beta_second).
Local Abbreviation entry := (ChiCommaReturn.morphism_entry variance side V E a W u y g k beta_first beta_second directed).
Local Abbreviation fields := [entry;second;first;k].
Local Definition comparison :=
  comma_projection_contraction variance side V E a W u y g fields.
Definition chi_comma_first_projection :=
  comma_first_projection_readout variance side V E a W u y g k beta_first beta_second directed comparison.

Theorem chi_comma_first_projection_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma V star) -> derivable Sigma (j_tm Gamma E star) ->
  derivable Sigma (j_tm Gamma a (mapT V E)) -> derivable Sigma (j_tm Gamma W star) ->
  derivable Sigma (j_tm Gamma u (mapT W V)) -> derivable Sigma (j_tm Gamma y (mapT W E)) ->
  derivable Sigma (j_tm Gamma g (arrv variance side W E (thenm W V E u a) y)) ->
  derivable Sigma (j_tm Gamma k (mapT W U)) ->
  derivable Sigma (j_tm Gamma beta_first (eqm W V target u)) ->
  derivable Sigma (j_tm Gamma beta_second (eqm W E (thenm W U E k (gen J 2)) y)) ->
  derivable Sigma (j_tm Gamma directed (ChiCommaReturn.directed_cone_type variance side V E a W u y g k beta_first beta_second)) ->
  derivable Sigma (j_tm Gamma chi_comma_first_projection
    (comma_first_projection_type variance side V E a W u y g k beta_first beta_second directed)).
Proof.
  intros registry V_type E_type a_type W_type u_type y_type g_type k_type beta_type total_beta_type directed_type.
  destruct (ChiCommaReturn.chi_comma_fields_typed variance side V E a W u y g k beta_first beta_second directed
    Sigma Gamma registry V_type E_type a_type W_type u_type y_type g_type k_type beta_type total_beta_type directed_type)
    as (first_type & second_type & entry_type).
  pose proof (chi_comma_morphism_arguments_typed variance side V E a W u y g Sigma Gamma
    k first second entry registry V_type E_type a_type k_type first_type second_type entry_type) as typed_fields.
  pose proof (chi_comma_cone_comparison_typed variance side V E a W u y g Sigma Gamma
    fields registry V_type E_type a_type W_type u_type y_type g_type typed_fields) as compare_type.
  pose proof (comma_projection_motive_formed Sigma Gamma variance side V E a W u y g
    registry V_type E_type a_type W_type u_type y_type g_type) as motive_type.
  pose proof (comma_projection_point_typed variance side V E a W u y g Sigma Gamma
    fields registry V_type E_type a_type W_type u_type y_type g_type typed_fields) as point_type.
  pose proof (comma_projection_contraction_typed variance side V E a W u y g Sigma Gamma fields
    compare_type motive_type point_type) as compat_type.
  exact (comma_first_projection_readout_typed variance side V E a W u y g k beta_first beta_second directed
    Sigma Gamma comparison registry V_type E_type a_type W_type u_type y_type g_type k_type beta_type compare_type compat_type).
Qed.
End Compatibility.
