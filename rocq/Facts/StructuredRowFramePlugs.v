(* The checked plug for a structured row in the generic morphism frame. *)
From Stdlib Require Import List Lia PeanoNat.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import BasedSourceActions CheckedSignaturePrefixes ConeSubstitution FamilyValueSourceActions
  MorphismTelescopeFormation CompleteSubstitution OperationFramePlugs OrdinaryMorphismFormation PartSourceArity PlacesAmbientFrame PlacesAmbientPlacement PlacesAmbientSyntax
  RecordedOperationFormation RecordedSignatureSyntax RecordedSourceActions RelativePlaceLookup RelativePlacementFrame RenamingSound RenamingSyntax RuleWidths SignaturePlacedContextSubstitution
  SimultaneousWhiskArguments SourceSubstitution StructuredRecordedAction StructuredValueInputs Substitution SubstitutionJudgment TypedRenaming.
Import ListNotations.

Lemma detached_without_el_in_substituted_prefix f k es :
  k <= length es -> detached_without_el (firstn k es) ->
  detached_without_el (firstn k (substitute_entries f es)).
Proof.
  intros within plain.
  set (recent := firstn k es). set (old := skipn k es).
  assert (layout : recent ++ old = es) by apply firstn_skipn.
  assert (width : length (substitute_entries (up_sub (total entry_size old) f) recent) = k).
  { rewrite substitute_entries_length. unfold recent. now rewrite length_firstn, Nat.min_l. }
  rewrite <- layout at 1. rewrite substitute_entries_app, firstn_app, width, Nat.sub_diag.
  rewrite firstn_all2 by now rewrite width.
  cbn [firstn]. rewrite app_nil_r. now apply detached_without_el_substituted.
Qed.

Theorem checked_structured_frame_plugs Σ Γ d es A Z P r s :
  definitions_ok Σ -> any_signature (Sg d es) ->
  Forall (derivable Σ) (sg_ok Γ (Sg d es)) ->
  all_entries AnySignature [] [] None es ->
  star_term es [] None (structure Z P) -> recorded es (gen P 0) (Some r) ->
  derivable Σ (j_tm (sg_ctx es ++ Γ) (gen P 0) star) ->
  of_maps A -> fst (base_type A) = [gen P 0] ->
  detached_without_el (source_later es r) ->
  derivable Σ (j_args Γ s (sg_ctx es)) ->
  let U := Sg d es in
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
  intros checked any premises placed value record total based base cut_allowed s_typed
    U F Δ m n k E ss earlier a s0 Q G frame cut_frame cut_frames cut_identity.
  set (f := shift_variables k). set (g := up_sub n f).
  set (Z' := sub g Z). set (P' := sub_sg g P).
  assert (entriesE : E = substitute_entries f es).
  { unfold E, U, f. now rewrite ConeSubstitution.wk_sg_as_sub, substitute_entries_direction. }
  assert (widthF : length F = k) by apply morphism_frame_width.
  assert (anyW : any_signature (wk_sg k U)).
  { unfold U. rewrite ConeSubstitution.wk_sg_as_sub. now apply any_signature_ambient_substitution. }
  assert (premisesW : Forall (derivable Σ) (sg_ok Δ (wk_sg k U))).
  { rewrite <- widthF. now apply (checked_signature_premises_weaken Σ Γ F AnySignature None). }
  assert (same_sig : wk_sg k U = Sg d E) by reflexivity.
  rewrite same_sig in anyW, premisesW.
  destruct placement_ambient_transport as (_ & _ & _ & _ & _ & _ & _ & _ & transport_star & _).
  pose proof (transport_star _ _ _ _ value f) as valueW.
  unfold PlacesAmbientPlacement.star_term_after_substitution, place_visible_sub in valueW.
  rewrite app_nil_r in valueW.
  change (star_term (substitute_entries (up_sub 0 f) es) [] None (sub_value (up_sub n f) (structure Z P))) in valueW.
  rewrite PlacesAmbientPlacement.substitute_entries_zero_lift, <- entriesE in valueW. fold g Z' P' in valueW.
  assert (recordW : recorded E (gen P' 0) (Some r)).
  { rewrite entriesE. exact (recorded_substituted_entries f es _ _ record). }
  assert (cutW : detached_without_el (source_later E r)).
  {
    unfold source_later. rewrite entriesE, substitute_entries_length.
    apply detached_without_el_in_substituted_prefix; [lia|exact cut_allowed].
  }
  pose proof (CheckedSignaturePrefixes.checked_signature_scopes Σ Γ d es checked any premises) as [scope context].
  destruct (frame_generic_arguments_at_placement Σ Γ d es s AnySignature None
    checked placed scope context s_typed frame) as (_ & src & tgt & morphism).
  fold U F n m k E ss in src, tgt, morphism.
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
  assert (display : sg_ctx E = sub_ctx f (sg_ctx es)).
  { rewrite entriesE. exact (placed_signature_context_action f d AnySignature [] [] None _ placed [] es eq_refl). }
  assert (totalW : derivable Σ (j_tm (sg_ctx E ++ Δ) (gen P' 0) star)).
  {
    pose proof (derivable_renaming_aligned Σ checked _ total Γ Δ (sg_ctx es) (Nat.add (length F))
      eq_refl (typed_renaming_weaken Σ Γ F frame)) as image.
    cbn beta iota zeta in image. rewrite widthF in image.
    unfold ren_prefix in image. rewrite ren_tm_as_sub in image.
    rewrite display. change (derivable Σ
      (j_tm (sub_ctx f (sg_ctx es) ++ Δ) (sub g (gen P 0)) star)).
    change (derivable Σ (j_tm (sub_ctx (fun i => var (k+i)) (sg_ctx es) ++ Δ)
      (sub (fun i => var (up_ren (length (sg_ctx es)) (Nat.add k) i)) (gen P 0)) star)) in image.
    rewrite sg_ctx_length in image. fold n f in image.
    rewrite (SourceSubstitution.sub_agree (gen P 0) _ _ sub_image). exact image.
  }
  destruct (checked_structured_action_at_record Σ Δ d E Z' P' r ss (vs m n) (vs 0 m)
    checked anyW premisesW valueW recordW totalW cutW src tgt morphism cut_frame cut_frames cut_identity)
    as (h & action & h_typed).
  assert (domain : inputs (view (wk_ty m A)) = [wk m (gen P 0)]).
  {
    unfold wk_ty. rewrite ren_ty_as_sub, OperationFramePlugs.map_field_inputs, base_type_substitution
      by (exact based || now apply of_maps_substitution).
    cbn [fst]. rewrite base. cbn [sub_args map]. now rewrite <- wk_as_sub.
  }
  assert (onesW : one_mor d E ss = map (wk k) (one_mor d es s)).
  {
    pose proof (arguments_length _ _ _ _ s_typed) as width. rewrite sg_ctx_length in width.
    exact (weakened_morphism_identity_at_placement (length Γ) d es k s placed scope context width).
  }
  cbn [wk_atom family_value_atom sources map]. rewrite w_image, domain, <- onesW.
  pose proof (substitute_relative_term Σ Δ (sg_ctx E) ss (gen P' 0) star checked src totalW) as source_total.
  cbv zeta in action. rewrite action. constructor.
  - now constructor.
  - rewrite source_term in h_typed |- *.
    rewrite RecordedOperationFormation.operation_generic_target in h_typed. exact h_typed.
  - constructor.
Qed.

Theorem checked_initial_structured_frame_plugs Σ Γ d es e Z P r s :
  definitions_ok Σ -> any_signature (Sg d (e :: es)) ->
  Forall (derivable Σ) (sg_ok Γ (Sg d (e :: es))) ->
  all_entries AnySignature [] [] None (e :: es) ->
  value_entry e -> part_sources es e 0 = [of_value (structure Z P) (Some r)] ->
  detached_without_el (source_later es r) ->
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
  assert (row : entry_ok AnySignature [] [] None es e) by now inversion placed.
  assert (tail : all_entries AnySignature [] [] None es) by now inversion placed.
  destruct (StructuredValueInputs.placed_initial_structured_value None es e Z P r shape row source_exact)
    as [value record].
  destruct (checked_initial_structured_value Σ Γ d es e Z P r any premises shape source_exact)
    as (_ & _ & total).
  destruct (StructuredValueInputs.value_entry_initial_base es e Z P r shape source_exact) as (Y & base).
  fold A in base.
  assert (based : of_maps A).
  { clear -base. induction A; cbn [view base_of of_maps] in *; try discriminate; auto. }
  rewrite map_type_base in base by exact based. injection base as base.
  exact (checked_structured_frame_plugs Σ Γ d es A Z P r s checked
    (any_signature_tail _ _ _ any) (checked_signature_premises_tail _ _ _ _ _ premises)
    tail value record total based (f_equal fst base) cut_allowed s_typed frame cut_frame cut_frames cut_identity).
Qed.
