(* Project the complete right-cone comparison to its directed base cone. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import Presupposition CylinderEvaluationPostcomposition
  ResidualFormation ResultTypeFormation SignatureProjectionTyping SubstitutionJudgment.
From CaTTExp.Derived Require Import ChiConeStructures ChiRightBaseArrowChangeProjection
  ChiRightBaseCoordinate ChiRightCarrierProjections ChiRightConeLiftEquality ChiRightTopBaseProjection
  LastLiftTopChange RelativeMapVaryingProjection RelativeMapVaryingProjectionPaste.
Import ChiRightConeCarrierComparison ListNotations.

Local Lemma chain_second_typed Σ Γ W X a b c p q :
  derivable Σ (j_tm Γ (cylinder_endpoint_chain W X a b c p q) (eqm W X a c)) ->
  derivable Σ (j_tm Γ q (eqm W X b c)).
Proof.
  intro typed.
  unfold cylinder_endpoint_chain, glue in typed.
  apply SignatureProjectionTyping.typed_coherence_arguments in typed.
  cbn [app rev map] in typed.
  apply arguments_ext_iff in typed as [_ result]. exact result.
Qed.

Local Opaque thenm postc pre glue.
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
Local Definition B := gen (Lsg variance side T X (thenm T E X u' p)) 0.
Local Definition forget := right_base_projection variance side E X p T u u' a.
Local Definition target k := right_base_cone variance side E X p T u' W t z k.
Local Definition coordinate m k r := right_base_cone_naturality variance side E X p T u u' a W t z m k r.
Definition right_cone_carrier_base_path := right_cone_rebase_base_path variance side E X p T u u' a W t z m k r m' k' mp kp.
Local Definition rebase_projection := right_cone_rebase_base_projection variance side E X p T u u' a W t z m k r m' k' mp kp.
Local Definition last_projection := chi_right_top_base_projection variance side E X p T u u' a W t z m' k' r_rebased r' rp.
Definition right_cone_carrier_base_projection :=
  map_varying_projection_paste W (gen R 0) B forget lift0 lift1 lift2 (target k) (target k')
    (coordinate m k r) (coordinate m' k' r_rebased) (coordinate m' k' r') change_arrows change_last
    right_cone_carrier_base_path rebase_projection last_projection.
Definition right_cone_carrier_base_projection_type :=
  map_varying_projection_type W (gen R 0) B forget lift0 lift2 (target k) (target k')
    (coordinate m k r) (coordinate m' k' r')
    (right_cone_carrier_comparison variance side E X p T u u' a W t z m k r m' k' r' mp kp rp) right_cone_carrier_base_path.

Theorem right_cone_carrier_base_projection_typed Σ Γ :
  let M := arrv variance side W E (thenm W T E t u) z in
  let K := right_cone_base_type variance side E X p T u' W t z in
  definitions_ok Σ ->
  derivable Σ (j_tm Γ E star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ p (mapT E X)) -> derivable Σ (j_tm Γ T star) ->
  derivable Σ (j_tm Γ u (mapT T E)) -> derivable Σ (j_tm Γ u' (mapT T E)) ->
  derivable Σ (j_tm Γ a (arrv variance side T E u u')) ->
  derivable Σ (j_args Γ [m; z; t; W] (sg_ctx (entries (Lsg variance side T E u)))) ->
  derivable Σ (j_tm Γ k K) ->
  derivable Σ (j_tm Γ r (right_cone_comparison_type variance side E X p T u u' a W t z m k)) ->
  derivable Σ (j_args Γ [m'; z; t; W] (sg_ctx (entries (Lsg variance side T E u)))) ->
  derivable Σ (j_tm Γ k' K) ->
  derivable Σ (j_tm Γ mp (eqT M m m')) -> derivable Σ (j_tm Γ kp (eqT K k k')) ->
  derivable Σ (j_tm Γ rp (eqT C r_rebased r')) ->
  derivable Σ (j_tm Γ right_cone_carrier_base_projection right_cone_carrier_base_projection_type).
Proof.
  intros M K registry E_type X_type p_type T_type u_type u'_type a_type source k_type r_type
    target_args k'_type mp_type kp_type rp_type.
  destruct (right_cone_carrier_parts_typed variance side E X p T u u' a W t z m k r m' k' r' mp kp rp Σ Γ
    registry E_type X_type p_type T_type u_type u'_type a_type source k_type r_type
    target_args k'_type mp_type kp_type rp_type)
    as (W_type & t_type & R_type & signed & tail & C_type & rebased_type & r'_type & input
      & lift0_type & lift1_type & lift2_type & arrows & last).
  pose proof (right_cone_rebase_base_projection_typed Σ Γ variance side E X p T u u' a W t z m k r m' k'
    mp kp registry input) as first_projection.
  pose proof (chi_right_top_base_projection_typed variance side E X p T u u' a W t z m' k'
    Σ Γ r_rebased r' rp registry signed E_type X_type T_type p_type u'_type tail C_type rebased_type r'_type rp_type)
    as second_projection.
  pose proof (right_base_projection_typed variance side E X p T u u' a Σ Γ registry E_type X_type T_type p_type u'_type signed)
    as projection_type.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry projection_type)) as projection_formed.
  destruct (Logic.proj1 (maps_formation_iff Σ Γ [gen R 0] B) projection_formed) as (_ & Bt & _).
  pose proof (ChiRightTopBaseProjection.base_beta_from_lift_typed Σ Γ variance side E X p T u u' a W t z m k r
    registry E_type X_type T_type p_type u'_type lift0_type) as coordinate0.
  pose proof (ChiRightTopBaseProjection.base_beta_from_lift_typed Σ Γ variance side E X p T u u' a W t z m' k' r_rebased
    registry E_type X_type T_type p_type u'_type lift1_type) as coordinate1.
  pose proof (ChiRightTopBaseProjection.base_beta_from_lift_typed Σ Γ variance side E X p T u u' a W t z m' k' r'
    registry E_type X_type T_type p_type u'_type lift2_type) as coordinate2.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry coordinate0)) as coordinate0_type.
  apply typed_cell_endpoints in coordinate0_type as [_ target0t].
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry coordinate2)) as coordinate2_type.
  apply typed_cell_endpoints in coordinate2_type as [_ target2t].
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry first_projection)) as first_type.
  apply typed_cell_endpoints in first_type as [_ rhs].
  pose proof (chain_second_typed _ _ _ _ _ _ _ _ _ rhs) as path_type.
  exact (map_varying_projection_paste_typed W (gen R 0) B forget lift0 lift1 lift2 (target k) (target k')
    (coordinate m k r) (coordinate m' k' r_rebased) (coordinate m' k' r') change_arrows change_last
    right_cone_carrier_base_path rebase_projection last_projection Σ Γ registry W_type R_type Bt projection_type
    lift0_type lift1_type lift2_type target0t target2t coordinate0 coordinate1 coordinate2 arrows last path_type
    first_projection second_projection).
Qed.
End Compare.
