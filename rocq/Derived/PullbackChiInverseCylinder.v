(* Form the inverse cylinder from its actual total and base arrows. *)
From Stdlib Require Import Lia.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import DirectedPullbackCylinder FamilyPullbackCommaTyping FibrationPremiseTyping LaxCommaProjectionTransport
  Presupposition ProductProjectionTyping PullbackArrowCylinder ResidualFormation ResultTypeFormation UnaryArrowTransport.
From CaTTExp.Derived Require Import PullbackChiInverseArrow PullbackChiInverseArrowAgreement PullbackChiRightFields.
Import ListNotations.

Local Opaque thenm reverse_map_equality.

Section Lift.
Context (v : sign) (s : side) (S X t : tm) (G : list tm).
Local Definition E := PullbackChiInverseArrowAgreement.E G.
Local Definition p := PullbackChiInverseArrowAgreement.p G.
Local Definition W := PullbackChiInverseArrowAgreement.W v s S X t G.
Local Definition U := PullbackChiInverseArrowAgreement.U S X t G.
Local Definition V := PullbackChiInverseArrowAgreement.V v s S X t G.
Local Definition ha := PullbackChiInverseArrowAgreement.ha v s S X t G.
Local Definition zU := PullbackChiInverseArrowAgreement.zU v s S X t G.
Local Definition e := PullbackChiInverseArrowAgreement.e S X t G.
Local Definition q := PullbackChiInverseArrowAgreement.q S X t G.
Local Definition S_source := PullbackChiInverseArrowAgreement.S_source v s S X t G.
Local Definition S_target := PullbackChiInverseArrowAgreement.S_target v s S X t G.
Local Definition k := PullbackChiInverseArrowAgreement.k v s S X t G.
Local Definition source_amended := PullbackChiInverseArrowAgreement.source_amended v s S X t G.
Local Definition target_amended := PullbackChiInverseArrowAgreement.target_amended v s S X t G.
Local Definition xS := PullbackChiInverseArrowAgreement.xS v s S X t G.
Local Definition yS := PullbackChiInverseArrowAgreement.yS v s S X t G.
Local Definition left_square := PullbackChiInverseArrowAgreement.left_square v s S X t G.
Local Definition right_square := PullbackChiInverseArrowAgreement.right_square v s S X t G.
Local Definition l := reverse_map_equality W X (thenm W E X source_amended p) xS left_square.
Local Definition r := reverse_map_equality W X (thenm W E X target_amended p) yS right_square.
Local Definition inv_E := pullback_chi_inverse_E_arrow v s S X t G.
Local Definition agreement := pullback_chi_inverse_arrow_agreement v s S X t G.
Local Definition pulled := pullback_arrow_cylinder v s W E S X p t ha zU inv_E k l r agreement.
Local Definition selected endpoint := PullbackArrowCylinder.selected v ha zU endpoint.
Local Definition at_end endpoint := pullback_cylinder_end s W U pulled endpoint.
Local Definition as_E x := thenm W U E x e.
Local Definition as_S x := thenm W U S x q.

Definition pullback_chi_inverse_cylinder := pulled.
Definition pullback_chi_inverse_cylinder_total_endpoint :=
  pullback_arrow_cylinder_total_endpoint v s W E S X p t ha zU inv_E k l r agreement.
Definition pullback_chi_inverse_cylinder_base_endpoint :=
  pullback_arrow_cylinder_base_endpoint v s W E S X p t ha zU inv_E k l r agreement.

Theorem pullback_chi_inverse_cylinder_typed Σ Γ :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ S star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ t (mapT S X)) ->
  Forall (derivable Σ) (families_ok Γ [Fibration X v s G]) ->
  derivable Σ (j_tm Γ pullback_chi_inverse_cylinder (maps (cylinder_inputs s W) U)) /\
  forall endpoint,
    derivable Σ (j_tm Γ (pullback_chi_inverse_cylinder_total_endpoint endpoint)
      (eqm W E (as_E (at_end endpoint)) (as_E (selected endpoint)))) /\
    derivable Σ (j_tm Γ (pullback_chi_inverse_cylinder_base_endpoint endpoint)
      (eqm W S (as_S (at_end endpoint)) (as_S (selected endpoint)))).
Proof.
  intros checked St Xt tt family.
  pose proof (fun i => fibration_part_typed Σ Γ X v s G i family) as field.
  pose proof (field 0 ltac:(cbv; lia)) as Et.
  pose proof (field 1 ltac:(cbv; lia)) as pt.
  destruct (pullback_chi_right_fields_typed v s S X t G Σ Γ checked St Xt tt family)
    as (Wt & ht & zUt & _ & k_t & _).
  destruct (ordinary_family_pullback_lift_targets_typed Σ Γ v s S X t G checked Xt St tt family)
    as (Ut & _ & pulled_alpha_type & _ & _).
  destruct (Logic.proj1 (maps_formation_iff Σ Γ [W] V)
    (Logic.proj2 (term_presupposition _ _ _ _ checked ht))) as (_ & Vt & _).
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Vt Ut ht pulled_alpha_type) as ha_t.
  pose proof (pullback_chi_inverse_E_arrow_typed v s S X t G Σ Γ checked St Xt tt family) as inverse_t.
  pose proof (pullback_chi_inverse_arrow_agreement_typed v s S X t G Σ Γ checked St Xt tt family) as same.
  destruct (LaxCommaProjectionTransport.directed_equality_endpoints Σ Γ v s W X xS yS
    (PullbackLiftTotalArrow.move_lift_leg v s W X (thenm W E X source_amended p)
      (thenm W E X target_amended p) xS yS l r
      (FibrationUnaryWhiskering.post_lift_cell v s W E X source_amended target_amended inv_E p))
    (FibrationUnaryWhiskering.post_lift_cell v s W S X S_source S_target k t)
    agreement checked same) as [moved_t _].
  destruct (PullbackChiInverseArrowAgreement.inverse_E_inputs Σ Γ v s W X
    (thenm W E X source_amended p) (thenm W E X target_amended p) xS yS l r
    (FibrationUnaryWhiskering.post_lift_cell v s W E X source_amended target_amended inv_E p) moved_t)
    as (lt & rt & _).
  exact (pullback_arrow_cylinder_typed v s W E S X p t ha zU inv_E k l r agreement
    Σ Γ checked Wt Et St Xt pt tt ha_t zUt inverse_t k_t lt rt same).
Qed.
End Lift.
