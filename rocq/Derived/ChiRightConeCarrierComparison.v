(* Assemble the three entry comparisons into equality of right-cone lifts. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ContractionReflexivityTyping ResidualFormation ResultTypeFormation.
From CaTTExp.Derived Require Import ChiConeStructures ChiForwardNaturality ChiRightConeLiftEquality
  ChiRightConeTopChange ChiRightFrameSupport ChiRightKNormalization.
Import ListNotations.

Section Compare.
Context (variance : sign) (side : side) (E X p T u u' a W t z m k r m' k' r' mp kp rp : tm).
Local Abbreviation R := (Rsg variance side E X p T u u' a).
Local Abbreviation C := (right_cone_comparison_type variance side E X p T u u' a W t z m' k').
Local Definition r_rebased := right_cone_rebase variance side E X p T u u' a W t z m m' k k' r mp kp.
Local Definition lift0 := lft R [r; k; m; z; t; W] 0.
Local Definition lift1 := lft R [r_rebased; k'; m'; z; t; W] 0.
Local Definition lift2 := lft R [r'; k'; m'; z; t; W] 0.
Local Definition change_arrows := right_cone_rebase_lift variance side E X p T u u' a W t z m k r m' k' mp kp.
Local Definition change_last := LastLiftTopChange.last_lift_top_change true (gap_at side) R W C
  [k'; m'; z; t; W] r_rebased r' rp.
Definition right_cone_carrier_comparison :=
  ChiRightKNormalization.pair_map_comparison W (gen R 0) lift0 lift1 lift2 change_arrows change_last.

Lemma right_cone_carrier_parts_typed Sigma Gamma :
  let M := arrv variance side W E (thenm W T E t u) z in
  let K := right_cone_base_type variance side E X p T u' W t z in
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma E star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma p (mapT E X)) -> derivable Sigma (j_tm Gamma T star) ->
  derivable Sigma (j_tm Gamma u (mapT T E)) -> derivable Sigma (j_tm Gamma u' (mapT T E)) ->
  derivable Sigma (j_tm Gamma a (arrv variance side T E u u')) ->
  derivable Sigma (j_args Gamma [m; z; t; W] (sg_ctx (entries (Lsg variance side T E u)))) ->
  derivable Sigma (j_tm Gamma k K) ->
  derivable Sigma (j_tm Gamma r (right_cone_comparison_type variance side E X p T u u' a W t z m k)) ->
  derivable Sigma (j_args Gamma [m'; z; t; W] (sg_ctx (entries (Lsg variance side T E u)))) ->
  derivable Sigma (j_tm Gamma k' K) ->
  derivable Sigma (j_tm Gamma mp (eqT M m m')) -> derivable Sigma (j_tm Gamma kp (eqT K k k')) ->
  derivable Sigma (j_tm Gamma rp (eqT C r_rebased r')) ->
  derivable Sigma (j_tm Gamma W star) /\ derivable Sigma (j_tm Gamma t (mapT W T)) /\
  derivable Sigma (j_tm Gamma (gen R 0) star) /\ signature_over Sigma Gamma Last (entries R) /\
  derivable Sigma (j_args Gamma [k'; m'; z; t; W] (skipn 1 (sg_ctx (entries R)))) /\
  derivable Sigma (j_ty Gamma C) /\ derivable Sigma (j_tm Gamma r_rebased C) /\ derivable Sigma (j_tm Gamma r' C) /\
  derivable Sigma (j_sub Gamma [kp; k'; mp; m'; r; k; m; z; t; W; a; u'; u; T; p; X; E]
    (ChiRightConeLiftEquality.change_context variance side)) /\
  derivable Sigma (j_tm Gamma lift0 (mapT W (gen R 0))) /\
  derivable Sigma (j_tm Gamma lift1 (mapT W (gen R 0))) /\
  derivable Sigma (j_tm Gamma lift2 (mapT W (gen R 0))) /\
  derivable Sigma (j_tm Gamma change_arrows (eqm W (gen R 0) lift0 lift1)) /\
  derivable Sigma (j_tm Gamma change_last (eqm W (gen R 0) lift1 lift2)).
Proof.
  intros M K registry E_type X_type p_type T_type u_type u'_type a_type source k_type r_type
    target k'_type mp_type kp_type rp_type.
  destruct (read_left_cone Sigma Gamma variance side E T u W t z m source) as (W_type & t_type & z_type & m_type).
  destruct (read_left_cone Sigma Gamma variance side E T u W t z m' target) as (_ & _ & _ & m'_type).
  pose proof (right_cone_rebase_lift_typed Sigma Gamma variance side E X p T u u' a W t z m k r m' k' mp kp
    registry E_type X_type p_type T_type u_type u'_type a_type W_type t_type z_type m_type k_type r_type
    m'_type k'_type mp_type kp_type) as arrows.
  pose proof (right_cone_rebase_arguments_typed Sigma Gamma variance side E X p T u u' a W t z m k r m' k' mp kp
    E_type X_type p_type T_type u_type u'_type a_type W_type t_type z_type m_type k_type r_type
    m'_type k'_type mp_type kp_type) as input.
  change (derivable Sigma (j_tm Gamma change_arrows (eqm W (gen R 0) lift0 lift1))) in arrows.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry rp_type)) as last_equality.
  rewrite ChiRightConeTopChange.right_cone_comparison_shape in last_equality.
  destruct (right_comparison_fields Sigma Gamma variance side _ _ _ _ _ _ _ _ last_equality)
    as (C_type & rebased_type & r'_type).
  rewrite <- ChiRightConeTopChange.right_cone_comparison_shape in C_type, rebased_type, r'_type.
  destruct (chi_right_structure Sigma Gamma variance side E X p T u u' a registry
    E_type X_type p_type T_type u_type u'_type a_type) as (signed & _).
  pose proof (ChiRightConeTyping.right_cone_tail_args Sigma Gamma variance side E X p T u u' a W t z m' k'
    target k'_type) as tail.
  pose proof (right_cone_top_change_typed Sigma Gamma variance side E X p T u u' a W t z m' k' r_rebased r' rp
    registry signed tail C_type rebased_type r'_type rp_type) as last.
  change (derivable Sigma (j_tm Gamma change_last (eqm W (gen R 0) lift1 lift2))) in last.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry arrows)) as left_equality.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry last)) as right_equality.
  destruct (reflexivity_cell_premises _ _ _ _ _ _ _ left_equality) as (map_formed & lift0_type & lift1_type & _).
  destruct (reflexivity_cell_premises _ _ _ _ _ _ _ right_equality) as (_ & _ & lift2_type & _).
  destruct (Logic.proj1 (maps_formation_iff Sigma Gamma [W] (gen R 0)) map_formed) as (_ & R_type & _).
  repeat (first [assumption | split]).
Qed.

Theorem right_cone_carrier_comparison_typed Sigma Gamma :
  let M := arrv variance side W E (thenm W T E t u) z in
  let K := right_cone_base_type variance side E X p T u' W t z in
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma E star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma p (mapT E X)) -> derivable Sigma (j_tm Gamma T star) ->
  derivable Sigma (j_tm Gamma u (mapT T E)) -> derivable Sigma (j_tm Gamma u' (mapT T E)) ->
  derivable Sigma (j_tm Gamma a (arrv variance side T E u u')) ->
  derivable Sigma (j_args Gamma [m; z; t; W] (sg_ctx (entries (Lsg variance side T E u)))) ->
  derivable Sigma (j_tm Gamma k K) ->
  derivable Sigma (j_tm Gamma r (right_cone_comparison_type variance side E X p T u u' a W t z m k)) ->
  derivable Sigma (j_args Gamma [m'; z; t; W] (sg_ctx (entries (Lsg variance side T E u)))) ->
  derivable Sigma (j_tm Gamma k' K) ->
  derivable Sigma (j_tm Gamma mp (eqT M m m')) -> derivable Sigma (j_tm Gamma kp (eqT K k k')) ->
  derivable Sigma (j_tm Gamma rp (eqT C r_rebased r')) ->
  derivable Sigma (j_tm Gamma right_cone_carrier_comparison (eqm W (gen R 0) lift0 lift2)).
Proof.
  intros M K registry E_type X_type p_type T_type u_type u'_type a_type source k_type r_type
    target k'_type mp_type kp_type rp_type.
  destruct (right_cone_carrier_parts_typed Sigma Gamma
    registry E_type X_type p_type T_type u_type u'_type a_type source k_type r_type
    target k'_type mp_type kp_type rp_type)
    as (W_type & _ & R_type & _ & _ & _ & _ & _ & _ & lift0_type & lift1_type & lift2_type & arrows & last).
  exact (ChiRightKNormalization.pair_map_comparison_typed Sigma Gamma W (gen R 0) lift0 lift1 lift2
    change_arrows change_last W_type R_type lift0_type lift1_type lift2_type arrows last).
Qed.
End Compare.
