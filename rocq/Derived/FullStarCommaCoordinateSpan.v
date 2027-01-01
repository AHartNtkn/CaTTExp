(* Read the target coordinate of a checked comma morphism as a span (Def 19, §8). *)
From Stdlib Require Import List Lia.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ConeProjectionFormation FullStarCommaLowerComponents FullStarCommaMorphismShape
  JudgmentPresentations MorphismPrefixFormation ProductProjectionTyping RecordedSignatureSyntax RuleWidths UnaryMapEquations.
From CaTTExp.Derived Require Import ChiConeStructures ChiForwardNaturality FibrationCommaTyping.
Import ListNotations.

Theorem full_star_comma_coordinate_span_typed Σ Γ v s E X p W e x arrow V f y psi k i j m :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ E star) -> derivable Σ (j_tm Γ X star) -> derivable Σ (j_tm Γ p (mapT E X)) ->
  let J := comma_sg v s E X p in
  let σ := [arrow;x;e;W] in let τ := [psi;y;f;V] in
  derivable Σ (j_args Γ σ (sg_ctx (entries J))) ->
  derivable Σ (j_args Γ τ (sg_ctx (entries J))) ->
  derivable Σ (j_args Γ [m;j;i;k] (mor_ctx J σ τ (one_mor Last (entries J) σ))) ->
  let part := part_at J σ 2 in let inputs := [i;k;f;V] in
  let yk := thenm W V X k y in
  derivable Σ (j_tm Γ (span (mH W X) (carried_ part inputs) yk x j (drop_ part inputs)) (eqm W X yk x)).
Proof.
  intros checked E_type X_type p_type J σ τ source target morphism part inputs yk.
  pose proof (lax_comma_signature_formed Σ Γ v s E X p checked E_type X_type p_type) as signed.
  pose proof (Logic.proj1 (signature_over_iff Σ Γ Last (entries J)) signed) as sg_checked.
  pose proof (Forall_inv (Forall_inv_tail sg_checked)) as context.
  pose proof (identity_chi_left_operations v s X E p) as operations.
  destruct (operation_signature_scopes Σ Γ Last (entries J) checked operations context) as (placed & scope & display).
  assert (shape : Sg Last (entries J) = J) by (unfold J; destruct v, s; reflexivity).
  assert (width : total entry_size (entries J) = 4) by (unfold J; destruct v, s; reflexivity).
  assert (mors : total mor_size (entries J) = 4) by (unfold J; destruct v, s; reflexivity).
  set (ones := one_mor Last (entries J) σ).
  assert (morphism_prefix_typed : derivable Σ (j_args Γ [m;j;i;k] (morphism_prefix (Sg Last (entries J)) σ τ ones 4))).
  { rewrite shape, <- mors. exact morphism. }
  assert (typed_component : forall n, n < 4 ->
    derivable Σ (j_tm Γ (nth (4 - S n) [m;j;i;k] (var 0))
      (mor_ty Last (entries J) n σ τ (skipn (4 - n) [m;j;i;k]) ones))).
  { intros n bound. apply (typed_morphism_prefix_at Σ Γ AnySignature None Last (entries J) σ τ ones [m;j;i;k]
        4 n placed scope display); try assumption; try now rewrite width; try now rewrite mors.
    rewrite mors. apply Nat.le_refl. }
  pose proof (typed_component 0 ltac:(lia)) as k_type.
  change (derivable Σ (j_tm Γ k (mapT W V))) in k_type.
  pose proof (typed_component 1 ltac:(lia)) as i_type.
  change (derivable Σ (j_tm Γ i (mor_ty Last (entries J) 1 [arrow;x;e;W] [psi;y;f;V] [k] ones))) in i_type.
  unfold J, ones in i_type. rewrite full_star_comma_total_morphism_shape in i_type.
  pose proof (typed_component 2 ltac:(lia)) as j_type.
  change (derivable Σ (j_tm Γ j (mor_ty Last (entries J) 2 [arrow;x;e;W] [psi;y;f;V] [i;k] ones))) in j_type.
  unfold J, ones in j_type. rewrite full_star_comma_target_morphism_shape in j_type.
  destruct (read_left_cone Σ Γ v s X E p W e x arrow source) as (W_type & e_type & x_type & _).
  destruct (read_left_cone Σ Γ v s X E p V f y psi target) as (V_type & f_type & y_type & _).
  destruct (FullStarCommaLowerComponents.comma_map_parts v s E X p σ) as [first_part second_part].
  change (part_at (comma_sg v s E X p) [arrow;x;e;W] 1 =
    part_at (pull_sg E X X p (id_ob X)) [arrow;x;e;W] 1) in first_part.
  rewrite first_part in i_type.
  destruct (pull_second_part_drop_typed Σ Γ E X p W e x arrow V f k i checked
    E_type X_type W_type e_type x_type V_type f_type k_type i_type) as [co_type drop_type].
  change (part = part_at (pull_sg E X X p (id_ob X)) [arrow;x;e;W] 2) in second_part.
  change (derivable Σ (j_tm Γ (carried_ (part_at (pull_sg E X X p (id_ob X)) [arrow;x;e;W] 2) inputs)
    (mapT W X))) in co_type.
  change (derivable Σ (j_tm Γ (drop_ (part_at (pull_sg E X X p (id_ob X)) [arrow;x;e;W] 2) inputs)
    (eqm W X (carried_ (part_at (pull_sg E X X p (id_ob X)) [arrow;x;e;W] 2) inputs) x))) in drop_type.
  rewrite <- second_part in co_type, drop_type.
  exact (unary_map_span_typed Σ Γ W X _ yk x _ _ checked W_type X_type co_type
    (thenm_typed _ _ _ _ _ _ _ W_type V_type X_type k_type y_type) x_type j_type drop_type).
Qed.
