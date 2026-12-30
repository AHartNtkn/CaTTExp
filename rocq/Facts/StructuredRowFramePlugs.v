(* The checked plug for a structured row in the generic morphism frame. *)
From Stdlib Require Import List Lia.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import BasedSourceActions CheckedSignaturePrefixes ConeSubstitution FamilyValueSourceActions
  MorphismTelescopeFormation CompleteSubstitution OperationFramePlugs OrdinaryMorphismFormation PartSourceArity PlacesAmbientPlacement PlacesAmbientSyntax
  RecordedOperationFormation RecordedSignatureSyntax RecordedSourceActions RelativePlaceLookup RenamingSyntax RuleWidths SignatureSourceSubstitution
  SimultaneousWhiskArguments SourceSubstitution StructuredRecordedAction StructuredValueInputs Substitution SubstitutionJudgment.
Import ListNotations.

Local Lemma no_base_in_substituted_prefix f k es :
  Forall no_base_entry (firstn k es) ->
  Forall no_base_entry (firstn k (substitute_entries f es)).
Proof.
  revert es. induction k as [|k IH]; intros [|e es] plain; try exact (Forall_nil _).
  rewrite substitute_entries_cons. cbn [firstn]. constructor.
  - pose proof (Forall_inv plain). now destruct e.
  - apply IH. exact (Forall_inv_tail plain).
Qed.

Theorem checked_initial_structured_frame_plugs Σ Γ d es e Z P r s :
  definitions_ok Σ -> any_signature (Sg d (e :: es)) ->
  Forall (derivable Σ) (sg_ok Γ (Sg d (e :: es))) ->
  all_entries AnySignature [] [] None (e :: es) ->
  value_entry e -> part_sources es e 0 = [of_value (structure Z P) (Some r)] ->
  Forall no_base_entry (source_later es r) ->
  derivable Σ (j_args Γ s (sg_ctx es)) ->
  let A := part_ty es e 0 in let U := Sg d es in
  let F := morphism_frame U s in let Δ := F ++ Γ in
  let m := sg_mor U in let n := sg_size U in let k := n + m in
  let E := entries (wk_sg k U) in let ss := map (wk k) s in
  let earlier := source_earlier E r in let a := total entry_size (source_later E r) in
  let s0 := skipn a ss in let Q := Sg d earlier in let G := morphism_frame Q s0 in
  derivable Σ (j_ctx Δ) ->
  derivable Σ (j_ctx (G ++ Δ)) ->
  checked_suffix_frames Σ (G ++ Δ) d (entries (wk_sg (sg_size Q + sg_mor Q) Q)) ->
  derivable Σ (j_args Δ (one_mor d earlier s0) (mor_ctx Q s0 s0 (one_mor d earlier s0))) ->
  typed_input_plugs Σ Δ (inputs (view (wk_ty m A)))
    (map (source_map self_pull d E ss (vs m n) (vs 0 m) (map (wk k) (one_mor d es s)))
      (sources (wk_atom n k (family_value_atom A (structure Z P) (Some r))))).
Proof.
  intros checked any premises placed shape source_exact cut_allowed s_typed
    A U F Δ m n k E ss earlier a s0 Q G frame cut_frame cut_frames cut_identity.
  set (f := shift_variables k). set (g := up_sub n f).
  set (e' := sub_entry g e). set (Z' := sub g Z). set (P' := sub_sg g P).
  assert (entriesE : E = substitute_entries f es).
  { unfold E, U, f. now rewrite ConeSubstitution.wk_sg_as_sub, substitute_entries_direction. }
  assert (wk_full : wk_sg k (Sg d (e :: es)) = Sg d (e' :: E)).
  {
    unfold e', g, n, U. change (sg_size (Sg d es)) with (total entry_size es).
    rewrite entriesE. unfold f. rewrite ConeSubstitution.wk_sg_as_sub. reflexivity.
  }
  assert (widthF : length F = k) by apply morphism_frame_width.
  assert (anyW : any_signature (Sg d (e' :: E))).
  { rewrite <- wk_full, ConeSubstitution.wk_sg_as_sub. now apply any_signature_ambient_substitution. }
  assert (premisesW : Forall (derivable Σ) (sg_ok Δ (Sg d (e' :: E)))).
  { rewrite <- wk_full, <- widthF. now apply (checked_signature_premises_weaken Σ Γ F AnySignature None). }
  destruct placement_ambient_transport as (_ & _ & _ & entries_place & _).
  pose proof (entries_place _ _ _ _ _ placed f) as image.
  change (all_entries AnySignature [] [] None (substitute_entries (up_sub 0 f) (e :: es))) in image.
  rewrite PlacesAmbientPlacement.substitute_entries_zero_lift, substitute_entries_cons, <- entriesE in image.
  fold n g e' in image.
  assert (shapeW : value_entry e') by (unfold e'; clear -shape; now destruct e).
  assert (valid : 0 < mor_size e) by (clear -shape; destruct e; cbn [value_entry mor_size] in *; try contradiction; lia).
  assert (row : entry_ok AnySignature [] [] None es e) by now inversion placed.
  pose proof (placed_entry_sources_substitution f AnySignature [] [] None es e 0 row valid) as sourcesW.
  rewrite <- entriesE, source_exact in sourcesW. fold n g e' Z' P' in sourcesW.
  change (part_sources E e' 0 = [of_value (structure Z' P') (Some r)]) in sourcesW.
  assert (cutW : Forall no_base_entry (source_later E r)).
  {
    unfold source_later. rewrite entriesE, substitute_entries_length.
    apply no_base_in_substituted_prefix. exact cut_allowed.
  }
  pose proof (CheckedSignaturePrefixes.checked_signature_scopes Σ Γ d es checked (any_signature_tail _ _ _ any)
    (checked_signature_premises_tail _ _ _ _ _ premises)) as [scope context].
  assert (placed_tail : all_entries AnySignature [] [] None es) by now inversion placed.
  destruct (frame_generic_arguments_at_placement Σ Γ d es s AnySignature None
    checked placed_tail scope context s_typed frame) as (_ & src & tgt & morphism).
  fold U F n m k E ss in src, tgt, morphism.
  destruct (checked_initial_structured_action_at_record Σ Δ d E e' Z' P' r ss (vs m n) (vs 0 m)
    checked anyW premisesW image shapeW sourcesW cutW src tgt morphism cut_frame cut_frames cut_identity)
    as (h & action & h_typed).
  destruct (StructuredValueInputs.value_entry_initial_base es e Z P r shape source_exact) as (Y & base).
  fold A in base.
  assert (based : of_maps A).
  { clear -base. induction A; cbn [view base_of of_maps] in *; try discriminate; auto. }
  rewrite map_type_base in base by exact based. injection base as base.
  assert (sub_image : forall i, g i = var (wk_in n k i)).
  { unfold g, f, wk_in. apply up_sub_ren_as_sub. }
  assert (source_term : gen P' 0 = ren (wk_in n k) (gen P 0)).
  { unfold P'. rewrite ren_tm_as_sub. exact (SourceSubstitution.sub_agree (gen P 0) _ _ sub_image). }
  assert (w_image : tr_value (nat -> nat) (fun q i => var (q i)) up_ren (wk_in n k) (structure Z P) =
    structure Z' P').
  {
    rewrite ren_value_as_sub.
    change (sub_value (fun i => var (wk_in n k i)) (structure Z P) =
      sub_value g (structure Z P)).
    change (structure (sub (fun i => var (wk_in n k i)) Z) (sub_sg (fun i => var (wk_in n k i)) P) =
      structure (sub g Z) (sub_sg g P)).
    f_equal.
    - symmetry. now apply SourceSubstitution.sub_agree.
    - symmetry. now apply CompleteSubstitution.sub_signature_ext.
  }
  assert (domain : inputs (view (wk_ty m A)) = [wk m (gen P 0)]).
  {
    unfold wk_ty. rewrite ren_ty_as_sub, OperationFramePlugs.map_field_inputs, base_type_substitution
      by (exact based || now apply of_maps_substitution).
    rewrite base. cbn [fst sub_args map]. now rewrite <- wk_as_sub.
  }
  assert (onesW : one_mor d E ss = map (wk k) (one_mor d es s)).
  {
    pose proof (arguments_length _ _ _ _ s_typed) as width. rewrite sg_ctx_length in width.
    exact (weakened_morphism_identity_at_placement (length Γ) d es k s placed_tail scope context width).
  }
  cbn [wk_atom family_value_atom sources map]. rewrite w_image, domain, <- onesW.
  destruct (checked_initial_structured_value Σ Δ d E e' Z' P' r anyW premisesW shapeW sourcesW)
    as (_ & _ & total).
  pose proof (substitute_relative_term Σ Δ (sg_ctx E) ss (gen P' 0) star checked src total) as source_total.
  cbv zeta in action. rewrite action. constructor.
  - now constructor.
  - rewrite source_term in h_typed |- *.
    rewrite RecordedOperationFormation.operation_generic_target in h_typed. exact h_typed.
  - constructor.
Qed.
