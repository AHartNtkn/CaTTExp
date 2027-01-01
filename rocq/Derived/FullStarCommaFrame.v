(* The ordinary-morphism frame at a checked transport comma point (Def 19, §8). *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import FamilyCommaTransportTemplate FibrationCommaFormation FullStarCommaPoint JudgmentPresentations LiftCarrierFormation
  MorphismTelescopeFormation OrdinaryMorphismFormation RecordedSignatureSyntax RuleWidths SubstitutionJudgment.
From CaTTExp.Derived Require Import ChiConeStructures FibrationCommaTyping LastCarrierUnits LastRelativeMapNaturality.
Import ListNotations.

Theorem full_star_comma_point_arguments_typed Σ Γ v s E X p S_ u w r :
  definitions_ok Σ -> derivable Σ (j_tm Γ E star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ S_ star) -> derivable Σ (j_tm Γ p (mapT E X)) ->
  derivable Σ (j_tm Γ u (mapT S_ X)) -> derivable Σ (j_tm Γ w (mapT S_ X)) ->
  derivable Σ (j_tm Γ r (oriented_map_cell To v s S_ X u w)) ->
  derivable Σ (j_args Γ (full_star_comma_point v s E X p S_ u w r)
    (sg_ctx (entries (comma_sg v s E X p)))).
Proof.
  intros checked E_type X_type S_type p_type u_type w_type r_type.
  destruct (full_star_comma_point_typed Σ Γ v s E X p S_ u w r
    checked E_type X_type S_type p_type u_type w_type r_type) as [lift _].
  apply term_derivation_iff in lift as (ps & row & premises).
  exact (Logic.proj2 (Logic.proj2 (Logic.proj2 (lift_rule_inputs Σ Γ
    (comma_sg v s E X p) (full_star_comma_point v s E X p S_ u w r) 0 _ ps row premises)))).
Qed.

Theorem full_star_comma_naturality_frame Σ Γ v s E X p σ τ h :
  definitions_ok Σ -> derivable Σ (j_tm Γ E star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ p (mapT E X)) ->
  let J := comma_sg v s E X p in
  derivable Σ (j_args Γ σ (sg_ctx (entries J))) ->
  derivable Σ (j_args Γ τ (sg_ctx (entries J))) ->
  derivable Σ (j_args Γ h (mor_ctx J σ τ (one_mor Last (entries J) σ))) ->
  let T := morphism_frame J σ in let W := nth 3 σ (var 0) in
  telescope_contracts Σ Γ (eMor J σ) T (morphism_point J σ) /\
  derivable Σ (j_args Γ (h ++ τ) T) /\
  nth 3 (one_mor Last (entries J) σ) (var 0) = id_ob W /\
  derivable Σ (j_tm Γ W star) /\
  derivable Σ (j_tm (T ++ Γ) (var 7) star) /\
  derivable Σ (j_tm (T ++ Γ) (var 3) (mapT (wk 8 W) (var 7))) /\
  (forall U F, derivable Σ (j_tm (sg_ctx (entries J) ++ Γ) F (mapT (var 3) (wk 4 U))) ->
    derivable Σ (j_tm (T ++ Γ) (wk 4 F) (mapT (var 7) (wk 8 U)))).
Proof.
  intros checked E_type X_type p_type J source target morphism T W.
  set (later := firstn 3 (entries J)).
  assert (shape : Sg Last (later ++ [carrier]) = J) by (unfold later, J; destruct v, s; reflexivity).
  assert (size : sg_size J = 4) by (unfold J; destruct v, s; reflexivity).
  assert (mors : sg_mor J = 4) by (unfold J; destruct v, s; reflexivity).
  assert (identity : nth 3 (one_mor Last (entries J) σ) (var 0) = id_ob W).
  { pose proof (last_first_carrier_identity later σ) as id.
    assert (entries_width : total entry_size later = 3) by (unfold later, J; destruct v, s; reflexivity).
    assert (mors_width : total mor_size later = 3) by (unfold later, J; destruct v, s; reflexivity).
    rewrite entries_width, mors_width in id.
    change (nth 3 (one_mor Last (entries (Sg Last (later ++ [carrier]))) σ) (var 0) = id_ob W) in id.
    now rewrite shape in id. }
  pose proof (lax_comma_signature_formed Σ Γ v s E X p checked E_type X_type p_type) as signed.
  pose proof (identity_chi_left_operations v s X E p) as operations.
  pose proof (LastRelativeMapNaturality.last_relative_map_frame_typed later Σ Γ σ checked) as generic.
  change (later ++ [carrier]) with (entries (Sg Last (later ++ [carrier]))) in generic.
  cbv zeta in generic. rewrite shape, ?size, ?mors in generic.
  destruct (generic operations signed source) as (contract & _ & source_carrier & target_carrier & carrier_map & lift).
  pose proof (Logic.proj1 (signature_over_iff Σ Γ Last (entries J)) signed) as sg_checked.
  pose proof (Forall_inv (Forall_inv_tail sg_checked)) as context.
  destruct (operation_signature_scopes Σ Γ Last (entries J) checked operations context) as (placed & scoped & display).
  assert (J_eta : Sg Last (entries J) = J) by (unfold J; destruct v, s; reflexivity).
  pose proof (morphism_frame_arguments_at_placement Σ Γ Last (entries J) σ τ h placed scoped display source target) as combine.
  rewrite J_eta in combine.
  exact (conj contract (conj (combine morphism) (conj identity
    (conj source_carrier (conj target_carrier (conj carrier_map lift)))))).
Qed.
