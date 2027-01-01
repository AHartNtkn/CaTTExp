(* The relative map and its projection equation in the generic comma context (Def 19, §8). *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ConeSubstitution FibrationCommaFormation FibrationSubstitution FullStarTransportProjection
  JudgmentPresentations MorphismTelescopeFormation PasteSubstitution Presupposition ProductProjectionTyping RecordedSignatureSyntax
  RenamingSound RuleWidths SignaturePartsSubstitution SignaturePlacedContextSubstitution SourceSubstitution
  Substitution TermFormation TransportCommaNaturality.
From CaTTExp.Derived Require Import ChiConeStructures ChiForwardNaturality FibrationCommaTyping.
Import ListNotations.

Theorem full_star_relative_comma_body_typed Σ Γ v s E X p a o :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ E star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ p (mapT E X)) ->
  let J := comma_sg v s E X p in let U := gen J 0 in
  derivable Σ (j_tm Γ a (mapT U E)) ->
  derivable Σ (j_tm Γ o (eqm U X (thenm U E X a p) (gen J 2))) ->
  let Δ := sg_ctx (entries J) ++ Γ in
  let F := TransportCommaNaturality.total_map J E a in
  let e := TransportCommaNaturality.map_projection J E X p a o in
  derivable Σ (j_tm Δ F (mapT (var 3) (wk 4 E))) /\
  derivable Σ (j_tm Δ (var 1) (mapT (var 3) (wk 4 X))) /\
  derivable Σ (j_tm Δ e (eqm (var 3) (wk 4 X)
    (thenm (var 3) (wk 4 E) (wk 4 X) F (wk 4 p)) (var 1))).
Proof.
  intros checked E_type X_type p_type J U a_type o_type Δ F e.
  pose proof (lax_comma_signature_formed Σ Γ v s E X p checked E_type X_type p_type) as signed.
  pose proof (Logic.proj1 (signature_over_iff Σ Γ Last (entries J)) signed) as sg_checked.
  pose proof (Forall_inv (Forall_inv_tail sg_checked)) as context.
  pose proof (identity_chi_left_operations v s X E p) as operations.
  destruct (operation_signature_scopes Σ Γ Last (entries J) checked operations context) as (placed & _ & _).
  assert (width : length (sg_ctx (entries J)) = 4).
  { rewrite sg_ctx_length. unfold J; destruct v, s; reflexivity. }
  pose proof (variables_of_weakened_telescope Σ Γ (sg_ctx (entries J)) [] context) as variables.
  cbn [app length Nat.add] in variables. rewrite width in variables.
  pose proof (placed_signature_context_action (shift_variables 4) Last AnySignature [] [] None (entries J)
    placed [] (entries J) eq_refl) as display.
  assert (direction : Sg Last (entries J) = J) by (unfold J; destruct v, s; reflexivity).
  change (sg_ctx (entries (sub_sg (fun i => var (4+i)) (Sg Last (entries J)))) =
    sub_ctx (shift_variables 4) (sg_ctx (entries J))) in display.
  rewrite <- ConeSubstitution.wk_sg_as_sub, direction in display.
  rewrite <- display in variables.
  assert (weakened : wk_sg 4 J = comma_sg v s (wk 4 E) (wk 4 X) (wk 4 p)).
  { unfold J. rewrite ConeSubstitution.wk_sg_as_sub, comma_sig_substitution. now rewrite <- !wk_as_sub. }
  rewrite weakened in variables.
  change (derivable Σ (j_args Δ [var 0;var 1;var 2;var 3]
    (sg_ctx (entries (Lsg v s (wk 4 E) (wk 4 X) (wk 4 p)))))) in variables.
  destruct (read_left_cone Σ Δ v s (wk 4 X) (wk 4 E) (wk 4 p) (var 3) (var 2) (var 1) (var 0)
    variables) as (source & first & second & arrow).
  pose proof (fun t A typed => weaken_typed_term_aligned Σ Γ (sg_ctx (entries J)) t A
    checked context typed) as weaken.
  rewrite width in weaken.
  pose proof (weaken _ _ E_type) as EE.
  pose proof (weaken _ _ X_type) as XX.
  pose proof (weaken _ _ p_type) as pp.
  pose proof (weaken _ _ a_type) as aa.
  pose proof (weaken _ _ o_type) as oo.
  change (derivable Σ (j_tm Δ (wk 4 p) (mapT (wk 4 E) (wk 4 X)))) in pp.
  change (derivable Σ (j_tm Δ (wk 4 a) (mapT (gen (wk_sg 4 J) 0) (wk 4 E)))) in aa.
  unfold wk_ty in oo. rewrite ren_ty_as_sub, subst_eqm, subst_thenm, <- !wk_as_sub in oo.
  change (wk 4 U) with (gen (wk_sg 4 J) 0) in oo.
  change (wk 4 (gen J 2)) with (gen (wk_sg 4 J) 2) in oo.
  rewrite weakened in aa, oo.
  destruct (fibration_comma_lift_typed Σ Δ v s (wk 4 E) (wk 4 X) (wk 4 p)
    (var 3) (var 2) (var 1) (var 0) checked EE XX pp source first second arrow) as (lift & _ & beta).
  destruct (fibration_comma_typed Σ Δ v s (wk 4 E) (wk 4 X) (wk 4 p)
    checked EE XX pp) as (UU & _ & coordinate & _).
  unfold F, e, TransportCommaNaturality.total_map, TransportCommaNaturality.map_projection. cbv zeta.
  rewrite weakened.
  split; [exact (thenm_typed _ _ _ _ _ _ _ source UU EE lift aa)|].
  split; [exact second|].
  exact (transport_projection_cell_typed _ _ _ _ _ _ _ _ _ _ _ _ _
    source UU EE XX lift aa pp coordinate second oo beta).
Qed.
