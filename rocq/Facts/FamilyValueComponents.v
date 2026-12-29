(* Ordinary component typing for a value-bearing source once its plugs are typed. *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CheckedSignaturePrefixes FamilyValueMotive FamilyValueSourceActions
  MorphismTelescopeFormation OrdinaryFieldFormation OrdinaryMorphismFormation RecordedOperationFormation
  RecordedSourceActions RuleWidths SignatureProjectionTyping SimultaneousWhiskArguments StructureSourceScope
  SubstitutionJudgment TermFormation.
Import ListNotations.

Lemma family_value_motive_covariance_at_frame Σ Γ d es A w r σ :
  definitions_ok Σ -> of_maps A -> fst (base_type A) = [val_total w] ->
  recorded es (val_total w) r -> scoped_recorded_source (length Γ) es (of_value w r) ->
  cov (dummies (total mor_size es) ++ es) [] None (wk (total mor_size es) (snd (base_type A))) ->
  derivable Σ (j_args Γ σ (sg_ctx es)) ->
  derivable Σ (j_ctx (morphism_frame (Sg d es) σ ++ Γ)) ->
  derivable Σ (j_ty (sg_ctx es ++ Γ) A) ->
  displayed_natural (Sg d es)
    (gen_C self_pull d es (family_value_atom A w r) σ (one_mor d es σ)) no_families.
Proof.
  intros checked based inputs record scoped target source frame declared.
  assert (width : length σ = total entry_size es).
  { rewrite <- sg_ctx_length. now apply (arguments_length Σ Γ). }
  assert (widths : r <> None -> Forall (fun F => length (data F) = fib_size) (value_families w)).
  {
    intro present. destruct r as [r|]; [|contradiction].
    destruct scoped as (_ & _ & evidence).
    destruct w; [exact evidence|exact evidence|constructor].
  }
  assert (records : Forall2 (recorded es) [val_total w] [r]) by now constructor.
  pose proof (displayed_map_objects_typed Σ (sg_ctx es ++ Γ) A based declared) as objects.
  rewrite inputs in objects.
  assert (total : derivable Σ (j_tm (sg_ctx es ++ Γ) (val_total w) star)).
  { exact (Forall_inv (Forall_inv_tail objects)). }
  assert (source_object : Forall (fun X => derivable Σ (j_tm Γ X star))
    (map (sub (at_ σ)) [val_total w])).
  {
    constructor; [|constructor].
    exact (substitute_relative_term Σ Γ _ σ (val_total w) star checked source total).
  }
  pose proof (Logic.proj2 (operation_generic_motive Σ Γ d es [val_total w] [r] (snd (base_type A))
    σ (one_mor d es σ) checked records target (Forall_inv objects) width source_object frame)) as guard.
  apply family_value_motive_natural; try assumption.
  apply ordinary_field_motive_natural; [exact based|].
  change (displayed_natural (Sg d es) (gen_C self_pull d es
    (Atom (maps (fst (base_type A)) (snd (base_type A))) [of_ty (val_total w) r])
    σ (one_mor d es σ)) no_families).
  now rewrite inputs.
Qed.

Theorem family_value_component_from_typed_actions Σ Γ d es A w r σ τ h x y :
  definitions_ok Σ -> any_signature (Sg d es) ->
  Forall (derivable Σ) (sg_ok Γ (Sg d es)) ->
  of_maps A -> fst (base_type A) = [val_total w] ->
  recorded es (val_total w) r -> scoped_recorded_source (length Γ) es (of_value w r) ->
  cov (dummies (total mor_size es) ++ es) [] None (wk (total mor_size es) (snd (base_type A))) ->
  derivable Σ (j_ty (sg_ctx es ++ Γ) A) ->
  derivable Σ (j_args Γ σ (sg_ctx es)) ->
  derivable Σ (j_args Γ τ (sg_ctx es)) ->
  derivable Σ (j_tm Γ x (sub_ty (at_ σ) A)) ->
  derivable Σ (j_tm Γ y (sub_ty (at_ τ) A)) ->
  let a := family_value_atom A w r in
  let P := Sg d es in let ones := one_mor d es σ in let Δ := morphism_frame P σ ++ Γ in
  let n := sg_size P in let m := sg_mor P in let k := n + m in
  let W := entries (wk_sg k P) in let a' := wk_atom n k a in
  derivable Σ (j_ctx Δ) ->
  derivable Σ (j_args Γ h (mor_ctx P σ τ ones)) ->
  typed_input_plugs Σ Δ (inputs (view (wk_ty m A)))
    (map (source_map self_pull d W (map (wk k) σ) (vs m n) (vs 0 m) (map (wk k) ones)) (sources a')) ->
  typed_input_plugs Σ Γ (inputs (view (sub_ty (at_ σ) A)))
    [source_map self_pull d es σ σ ones ones (of_value w r)] ->
  typed_input_plugs Σ Γ (inputs (view (sub_ty (at_ τ) A)))
    [source_map self_pull d es σ τ h ones (of_value w r)] ->
  derivable Σ (j_ty Γ (comp_at self_pull d es a σ τ h ones x y)) /\
  derivable Σ (j_tm Γ (one_at self_pull d es a σ ones x)
    (comp_at self_pull d es a σ σ ones ones x x)).
Proof.
  intros checked any premises based inputs record scope target declared source destination left right
    a P ones Δ n m k W a' frame morphism generic identity_action actual_action.
  pose proof (family_value_motive_covariance_at_frame Σ Γ d es A w r σ
    checked based inputs record scope target source frame declared) as natural.
  assert (motive : derivable Σ (j_ty Δ (gen_C self_pull d es a σ ones))).
  {
    apply ordinary_field_motive_formed; [exact checked|exact based|exact frame|exact declared|].
    cbv zeta. rewrite ordinary_field_generic_target. exact generic.
  }
  pose proof (ordinary_morphism_contraction Σ Γ P σ any premises source) as contract.
  destruct (any_signature_entries _ any) as [bz placed].
  destruct (CheckedSignaturePrefixes.checked_signature_scopes Σ Γ d es checked any premises)
    as [scoped_sig scoped_ctx].
  pose proof (morphism_frame_arguments_at_placement Σ Γ d es σ τ h placed scoped_sig scoped_ctx
    source destination morphism) as args.
  assert (scoped : Forall (scoped_recorded_source (length Γ) es) (sources a))
    by (constructor; [exact scope|constructor]).
  pose proof (substitute_relative_type Σ Γ _ _ _ checked source declared) as left_formed.
  pose proof (substitute_relative_type Σ Γ _ _ _ checked destination declared) as right_formed.
  exact (ordinary_multimap_field_component_formation Σ Γ d es a σ τ h x y checked based scoped
    contract source destination args motive natural left_formed left right_formed right identity_action actual_action).
Qed.
