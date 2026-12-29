(* Typing the morphism component at a carrier's ordinary projection. *)
From Stdlib Require Import List Lia.
From CaTTExp.Kernel Require Import Judgments Scope.
From CaTTExp.Facts Require Import CarrierSourceFormation JudgmentPresentations LiftCarrierFormation MorphismPrefixFormation
  MorphismTelescopeFormation OrdinaryFieldFormation OrdinaryMorphismFormation PlacesAmbientSyntax
  RecordedOperationFormation RelativePlacementTransport ResidualFormation RuleWidths SignatureProjectionTyping
  SimultaneousWhiskArguments SourceSubstitution StructureSourceScope SubstitutionJudgment TermFormation TypedRenaming.
Import ListNotations.

Lemma fixed_empty_hidden_over_ctx vis bz B :
  fixed vis [] bz B -> over_ctx (total entry_size vis) B.
Proof.
  inversion 1; subst; [now rewrite app_nil_r in *|now exists (val_total w)|now exists (core Z)].
Qed.

Local Lemma projection_input_record es :
  recorded (carrier :: es) (var 0) (Some (length (carrier :: es))).
Proof.
  split; [reflexivity|].
  rewrite Nat.sub_diag. exists (var 0). reflexivity.
Qed.

Local Lemma projection_input_plug Σ Γ d es σ τ h ones :
  let prefix := carrier :: es in
  derivable Σ (j_args Γ σ (sg_ctx prefix)) ->
  derivable Σ (j_args Γ τ (sg_ctx prefix)) ->
  derivable Σ (j_args Γ h (mor_ctx (Sg d prefix) σ τ (one_mor d prefix σ))) ->
  typed_input_plugs Σ Γ [at_ τ 0]
    (map (source_map self_pull d prefix σ τ h ones) [of_ty (var 0) (Some (length prefix))]).
Proof.
  intros prefix src tgt args.
  destruct (carrier_source_at_recorded_prefix Σ Γ self_pull d [] [] es σ τ h ones src tgt args)
    as (projection_map & selected & typed).
  change (source_map self_pull d prefix σ τ h ones (of_ty (var 0) (Some (length prefix))) =
    Some ([nth 0 σ (var 0)], projection_map)) in selected.
  cbn [map]. rewrite selected.
  assert (head : derivable Σ (j_tm Γ (nth 0 σ (var 0)) star)).
  { pose proof (typed_argument_at Σ Γ _ _ 0 star src eq_refl) as term. exact term. }
  assert (target : at_ τ 0 = nth 0 τ (var 0)).
  { unfold at_. now rewrite Nat.sub_0_l. }
  rewrite target. apply typed_plugs_insert; [now constructor|exact typed|constructor].
Qed.

Theorem projection_component_and_identity Σ Γ m bz d es B σ τ h x y :
  definitions_ok Σ ->
  all_entries m [] [] bz (proj B :: carrier :: es) ->
  scoped_sg (length Γ) (Sg d (carrier :: es)) -> scoped_ctx (length Γ) (sg_ctx (carrier :: es)) ->
  any_signature (Sg d (carrier :: es)) ->
  Forall (derivable Σ) (sg_ok Γ (Sg d (carrier :: es))) ->
  derivable Σ (j_ctx (sg_ctx (proj B :: carrier :: es) ++ Γ)) ->
  derivable Σ (j_args Γ (x :: σ) (sg_ctx (proj B :: carrier :: es))) ->
  derivable Σ (j_args Γ (y :: τ) (sg_ctx (proj B :: carrier :: es))) ->
  let prefix := carrier :: es in
  let P := Sg d prefix in
  let ones := one_mor d prefix σ in
  derivable Σ (j_ctx (morphism_frame P σ ++ Γ)) ->
  derivable Σ (j_args Γ h (mor_ctx P σ τ ones)) ->
  derivable Σ (j_args Γ ones (mor_ctx P σ σ ones)) ->
  derivable Σ (j_ty Γ (comp_ty d prefix (proj B) 0 (x :: σ) (y :: τ) h ones)) /\
  derivable Σ (j_tm Γ (one_comp d prefix (proj B) 0 (x :: σ) ones)
    (comp_ty d prefix (proj B) 0 (x :: σ) (x :: σ) ones ones)).
Proof.
  intros checked placed scope display any premises formed source target prefix P ones frame morphism identity.
  assert (prefix_placed : all_entries m [] [] bz prefix)
    by (inversion placed; subst; assumption).
  assert (ambient : over_ctx (total entry_size prefix) B).
  { apply (fixed_empty_hidden_over_ctx prefix bz).
    inversion placed as [|? ? ? ? ? ? _ last]; subst. inversion last; subst.
    now rewrite app_nil_r in *. }
  set (A := maps [var 0] B).
  set (records := [Some (length prefix)]).
  set (atom := operation_atom [var 0] records B).
  assert (record : recorded prefix (var 0) (Some (length prefix))) by apply projection_input_record.
  assert (records_ok : Forall2 (recorded prefix) [var 0] records) by (constructor; [exact record|constructor]).
  assert (scoped : Forall (scoped_recorded_source (length Γ) prefix) (sources atom)).
  { change (Forall (scoped_recorded_source (length Γ) prefix) [of_ty (var 0) (Some (length prefix))]).
    constructor; [|constructor]. split; [|exact record]. unfold prefix. cbn [scoped_tm total entry_size]. lia. }
  change (derivable Σ (j_ctx (A :: sg_ctx prefix ++ Γ))) in formed.
  pose proof (TypedRenaming.context_head _ _ _ formed) as declared.
  assert (B_typed : derivable Σ (j_tm (sg_ctx prefix ++ Γ) B star)).
  { apply maps_formation_iff in declared as (_ & base & _). exact base. }
  change (derivable Σ (j_args Γ (x :: σ) (A :: sg_ctx prefix))) in source.
  change (derivable Σ (j_args Γ (y :: τ) (A :: sg_ctx prefix))) in target.
  apply arguments_ext_iff in source as (src & x_typed).
  apply arguments_ext_iff in target as (tgt & y_typed).
  assert (width : length σ = total entry_size prefix) by (rewrite <- sg_ctx_length; now apply (arguments_length Σ Γ)).
  assert (inputs : Forall (fun X => derivable Σ (j_tm Γ X star)) (map (sub (at_ σ)) [var 0])).
  { constructor; [|constructor]. change (derivable Σ (j_tm Γ (at_ σ 0) star)).
    assert (typed : derivable Σ (j_tm Γ (nth 0 σ (var 0)) star)).
    { exact (typed_argument_at Σ Γ _ _ 0 star src eq_refl). }
    unfold at_. now rewrite Nat.sub_0_l. }
  assert (guard : cov (dummies (total mor_size prefix) ++ prefix) [] None (wk (total mor_size prefix) B)).
  { apply covariance_after_morphism_dummies, cov_fixed, fixed_over. now rewrite app_nil_r. }
  destruct (operation_generic_motive Σ Γ d prefix [var 0] records B σ ones checked records_ok guard
    B_typed width inputs frame) as (motive & natural).
  pose proof (ordinary_morphism_contraction Σ Γ P σ any premises src) as contract.
  pose proof (morphism_frame_arguments_at_placement Σ Γ d prefix σ τ h prefix_placed scope display src tgt morphism)
    as arguments.
  pose proof (projection_input_plug Σ Γ d es σ σ ones ones src src identity) as at_identity.
  pose proof (projection_input_plug Σ Γ d es σ τ h ones src tgt morphism) as at_morphism.
  pose proof (substitute_relative_type Σ Γ (sg_ctx prefix) σ A checked src declared) as source_type.
  pose proof (substitute_relative_type Σ Γ (sg_ctx prefix) τ A checked tgt declared) as target_type.
  change (derivable Σ (j_ty Γ (comp_at self_pull d prefix atom σ τ h ones x y)) /\
    derivable Σ (j_tm Γ (one_at self_pull d prefix atom σ ones x)
      (comp_at self_pull d prefix atom σ σ ones ones x x))).
  eapply ordinary_multimap_field_component_formation;
    [exact checked|exact I|exact scoped|exact contract|exact src|exact tgt|exact arguments|exact motive|
      exact natural|exact source_type|exact x_typed|exact target_type|exact y_typed|
      exact at_identity|exact at_morphism].
Qed.
