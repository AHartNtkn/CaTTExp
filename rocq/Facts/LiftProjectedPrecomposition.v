(* The projected arrow of a restricted lift is prescribed by the restricted base data. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import DirectedArrowEquality FibrationUnaryWhiskering
  LiftBaseEquation LiftBasePrecomposition LiftBaseRecovery LiftEndpointNormalization ProductProjectionTyping SelfPullCellCoherences UnaryMapEquations
  PullbackLiftTotalArrow UnaryWhiskeringEquations.

Section Projection.
Context (v : sign) (s : side) (W T E X h u a b p o phi ell equation : tm).
Local Definition before := thenm T E X u p.
Local Definition after := thenm T E X a p.
Local Definition from' := thenm W T X h before.
Local Definition to' := thenm W T X h after.
Local Definition b' := thenm W T X h b.
Local Definition pre := pre_lift_cell v s.
Local Definition post := post_lift_cell v s.
Local Definition original := post T E X u a ell p.
Local Definition normalized := lift_base_arrow v s T X before after b o phi.
Local Definition prefixed := pre W T X h before after original.
Local Definition prefixed_normal := pre W T X h before after normalized.
Local Definition phi' := pre W T X h before b phi.
Local Definition o' := wh W T X h after b o.
Local Definition prescribed := lift_base_arrow v s W X from' to' b' o' phi'.
Local Definition selected := PullbackLiftTotalArrow.move_lift_leg v s W X from' b' from' to'
  (reflT (mapT W X) from') o' phi'.

Definition prefixed_lift_base_normalization :=
  directed_arrow_equality_chain v s W X from' to' prefixed prescribed selected
    (directed_arrow_equality_chain v s W X from' to' prefixed prefixed_normal prescribed
      (pre_lift_arrow_equation v s W T X h before after original normalized
        (lift_base_recovery v s T X before after b o phi original equation))
      (lift_base_precomposition v s W T X h before after b o phi))
    (lift_target_normalization v s W X from' to' b' o' phi').

Theorem prefixed_lift_base_normalization_typed Σ Γ :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ T star) ->
  derivable Σ (j_tm Γ E star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ h (mapT W T)) -> derivable Σ (j_tm Γ u (mapT T E)) ->
  derivable Σ (j_tm Γ a (mapT T E)) -> derivable Σ (j_tm Γ b (mapT T X)) ->
  derivable Σ (j_tm Γ p (mapT E X)) ->
  derivable Σ (j_tm Γ o (eqm T X after b)) ->
  derivable Σ (j_tm Γ phi (arrv v s T X before b)) ->
  derivable Σ (j_tm Γ ell (arrv v s T E u a)) ->
  derivable Σ (j_tm Γ equation (lift_ty v s E X p T u b phi 3 a o ell (var 0) (var 0))) ->
  derivable Σ (j_tm Γ prefixed_lift_base_normalization
    (eqT (arrv v s W X from' to') prefixed selected)).
Proof.
  intros reg Wt Tt Et Xt ht ut atype bt pt ot phit ellt ct.
  pose proof (thenm_typed _ _ _ _ _ _ _ Tt Et Xt ut pt) as beforet.
  pose proof (thenm_typed _ _ _ _ _ _ _ Tt Et Xt atype pt) as aftert.
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Tt Xt ht beforet) as fromt.
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Tt Xt ht aftert) as tot.
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Tt Xt ht bt) as b't.
  pose proof (post_lift_cell_typed _ _ v s T E X u a ell p reg Tt Et Xt ut atype ellt pt) as originalt.
  pose proof (lift_base_arrow_typed _ _ v s T X before after b o phi Tt Xt beforet aftert bt ot phit)
    as normalt.
  pose proof (pre_lift_cell_typed _ _ v s W T X h before after original reg Wt Tt Xt ht beforet aftert originalt)
    as prefixedt.
  pose proof (pre_lift_cell_typed _ _ v s W T X h before after normalized reg Wt Tt Xt ht beforet aftert normalt)
    as prefixed_normalt.
  pose proof (pre_lift_cell_typed _ _ v s W T X h before b phi reg Wt Tt Xt ht beforet bt phit) as phi't.
  pose proof (wh_typed _ _ _ _ _ _ _ _ _ reg Wt Tt Xt ht aftert bt ot) as ot_prefix.
  pose proof (lift_base_arrow_typed _ _ v s W X from' to' b' o' phi' Wt Xt fromt tot b't ot_prefix phi't)
    as prescribedt.
  pose proof (LiftEndpointNormalization.lift_target_normalization_typed _ _ v s W X from' to' b' o' phi'
    Wt Xt fromt tot b't ot_prefix phi't) as last_path.
  pose proof (lift_base_recover_original_typed _ _ v s T E X p u a b o phi ell equation reg Tt Et Xt pt
    ut atype bt ot phit ellt ct) as recovered.
  pose proof (pre_lift_arrow_equation_typed _ _ v s W T X h before after original normalized _
    Wt Tt Xt ht beforet aftert originalt normalt recovered) as first_path.
  pose proof (lift_base_precomposition_typed _ _ v s W T X h before after b o phi
    Wt Tt Xt ht beforet aftert bt ot phit) as middle_path.
  pose proof (unary_map_refl_typed _ _ W X from' Wt Xt fromt) as rfl.
  pose proof (PullbackLiftTotalArrow.move_lift_leg_typed _ _ v s W X from' b' from' to'
    (reflT (mapT W X) from') o' phi' Wt Xt fromt b't fromt tot rfl ot_prefix phi't) as selectedt.
  unfold prefixed_lift_base_normalization.
  eapply directed_arrow_equality_chain_typed; try eassumption.
  exact (directed_arrow_equality_chain_typed _ _ v s W X from' to' prefixed prefixed_normal prescribed
    _ _ reg Wt Xt fromt tot prefixedt prefixed_normalt prescribedt first_path middle_path).
Qed.
End Projection.
