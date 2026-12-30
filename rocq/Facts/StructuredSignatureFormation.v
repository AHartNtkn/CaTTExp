(* A full or shortened structured row extends the checked signature prefixes. *)
From Stdlib Require Import List Lia Arith.Wf_nat.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import BasedSignatureFormation CheckedSignaturePrefixes FirstPartMorphismPrefix LiftComponentSubstitution
  MorphismPrefixFormation MorphismTelescopeFormation OrdinaryCutEntryFormation PlacesAmbientPlacement
  PlacesAmbientSyntax RecordedSignatureSyntax RelativePlaceLookup RuleWidths SignaturePrefixes
  SignatureSourceSubstitution StructuredCutPredecessors StructuredRowFormation StructuredRowFramePlugs
  StructuredSecondFormation StructuredValueInputs StructureSourceSubstitution SubstitutionJudgment.
Import ListNotations.

Definition recorded_structured_row es e :=
  all_entries AnySignature [] [] None (e :: es) /\ value_entry e /\
  exists Z P r, part_sources es e 0 = [of_value (structure Z P) (Some r)] /\
    Forall no_base_entry (source_later es r).

Local Lemma value_row_morphism_width e :
  value_entry e -> 0 < mor_size e <= 2.
Proof. destruct e; cbn [value_entry mor_size]; intros; try contradiction; lia. Qed.

Local Lemma recorded_structured_row_substitution f es e :
  recorded_structured_row es e ->
  recorded_structured_row (substitute_entries f es) (sub_entry (up_sub (total entry_size es) f) e).
Proof.
  intros (placed & shape & Z & P & r & exact_source & plain).
  assert (row : entry_ok AnySignature [] [] None es e) by now inversion placed.
  unfold recorded_structured_row. split.
  - destruct placement_ambient_transport as (_ & _ & _ & entries_place & _).
    pose proof (entries_place _ _ _ _ _ placed f) as image.
    change (all_entries AnySignature [] [] None (substitute_entries (up_sub 0 f) (e :: es))) in image.
    now rewrite PlacesAmbientPlacement.substitute_entries_zero_lift, substitute_entries_cons in image.
  - split; [clear -shape; now destruct e|].
    set (g := up_sub (total entry_size es) f).
    exists (sub g Z), (sub_sg g P), r. split.
    + pose proof (placed_entry_sources_substitution f AnySignature [] [] None es e 0
        row (Logic.proj1 (value_row_morphism_width e shape))) as image.
      now rewrite exact_source in image.
    + unfold source_later. rewrite substitute_entries_length.
      now apply StructuredRowFramePlugs.no_base_in_substituted_prefix.
Qed.

Local Lemma recorded_structured_row_first_part es e :
  recorded_structured_row es e -> recorded_structured_row es (first_part e).
Proof.
  intros (placed & shape & Z & P & r & exact_source & plain).
  unfold recorded_structured_row. split.
  - inversion placed; subst. constructor; [assumption|now apply first_part_entry_ok].
  - split; [clear -shape; now destruct e|].
    exists Z, P, r. now rewrite first_part_sources.
Qed.

Local Lemma structured_ordinary_cut_components Σ d es e :
  definitions_ok Σ -> recorded_structured_row es e ->
  (forall j, j < mor_size e -> checked_suffix_morphisms Σ d (cut e j es)) ->
  ordinary_cut_component_formation Σ d es e.
Proof.
  intros checked (placed & shape & Z & P & r & exact_source & plain) available Γ σ τ h j inside any premises σ_typed τ_typed D s t ones morphism.
  destruct (value_row_morphism_width e shape) as [_ bound].
  pose proof (cut_signature d es e j bound inside any) as any_cut.
  pose proof (cut_signature_premises Σ Γ d es e j bound inside premises) as data_cut.
  assert (source : derivable Σ (j_args Γ s (sg_ctx D))).
  { unfold D, s. rewrite cut_context by assumption. now apply arguments_skipn. }
  destruct (structured_row_predecessor_data Σ Γ d D r s checked any_cut data_cut source (available j inside))
    as (frame & point & actual & generic).
  destruct j as [|[|j]]; try lia.
  - unfold ones, s, t, D in *. rewrite Nat.sub_0_r in *.
    exact (checked_initial_structured_component Σ Γ d es e Z P r σ τ h checked any premises placed shape
      exact_source plain σ_typed τ_typed frame morphism point actual generic).
  - exact (checked_full_structured_second_component Σ Γ d es e Z P r σ τ h checked any premises placed shape
      ltac:(lia) exact_source plain σ_typed τ_typed frame morphism point actual generic).
Qed.

Local Lemma checked_suffix_morphisms_cons Σ d es e :
  (forall k, checked_signature_morphism_formation Σ d (entries (wk_sg k (Sg d (e :: es))))) ->
  checked_suffix_morphisms Σ d es -> checked_suffix_morphisms Σ d (e :: es).
Proof.
  intros head tail [|a later] earlier k layout.
  - cbn [app] in layout. now subst earlier.
  - cbn [app] in layout. injection layout as <- remaining.
    exact (tail later earlier k remaining).
Qed.

Theorem structured_row_extends_checked_suffixes Σ d es e :
  definitions_ok Σ -> recorded_structured_row es e ->
  checked_suffix_morphisms Σ d es -> checked_suffix_morphisms Σ d (e :: es).
Proof.
  intros checked supported predecessor.
  assert (build : forall n tail head, mor_size head = n ->
    recorded_structured_row tail head ->
    checked_suffix_morphisms Σ d tail -> checked_suffix_morphisms Σ d (head :: tail)).
  {
    induction n using lt_wf_ind.
    intros tail head rank row tail_suffixes.
    apply checked_suffix_morphisms_cons; [|exact tail_suffixes].
    intros k.
    set (F := shift_variables k).
    set (older := entries (wk_sg k (Sg d tail))).
    set (new := sub_entry (up_sub (total entry_size tail) F) head).
    assert (older_weak : older = substitute_entries F tail) by apply CheckedSignaturePrefixes.weakened_entries_eq.
    rewrite CheckedSignaturePrefixes.weakened_entries_eq, substitute_entries_cons. fold F new.
    rewrite <- older_weak.
    assert (row_weak : recorded_structured_row older new).
    { unfold new. rewrite older_weak. now apply recorded_structured_row_substitution. }
    assert (older_forms : checked_suffix_morphisms Σ d older) by now apply checked_suffix_morphisms_weaken.
    destruct (value_row_morphism_width new (Logic.proj1 (Logic.proj2 row_weak))) as [_ bound].
    intros Γ σ τ any premises source target.
    cbv zeta.
    assert (source_tail : derivable Σ (j_args Γ (skipn (entry_size new) σ) (sg_ctx older))).
    {
      pose proof (signature_context_suffix [new] older) as layout.
      cbn [total app] in layout. rewrite Nat.add_0_r in layout.
      rewrite <- layout. now apply arguments_skipn.
    }
    assert (target_tail : derivable Σ (j_args Γ (skipn (entry_size new) τ) (sg_ctx older))).
    {
      pose proof (signature_context_suffix [new] older) as layout.
      cbn [total app] in layout. rewrite Nat.add_0_r in layout.
      rewrite <- layout. now apply arguments_skipn.
    }
    pose proof (older_forms [] older 0 eq_refl) as base.
    rewrite StructureSourceSubstitution.wk_sg_zero in base.
    destruct (base Γ _ _ (any_signature_tail _ _ _ any) (checked_signature_premises_tail _ _ _ _ _ premises)
      source_tail target_tail) as [formed point].
    apply (checked_ordinary_entry_from_cut_components Σ Γ d older new σ τ checked bound any premises source target);
      [|exact formed|exact point].
    intro i.
    set (D := entries (wk_sg i (Sg d older))).
    set (e' := sub_entry (up_sub (total entry_size older) (shift_variables i)) new).
    assert (row' : recorded_structured_row D e').
    {
      unfold D, e'. rewrite CheckedSignaturePrefixes.weakened_entries_eq.
      now apply recorded_structured_row_substitution.
    }
    assert (available : checked_suffix_morphisms Σ d D) by now apply checked_suffix_morphisms_weaken.
    apply (structured_ordinary_cut_components Σ d D e' checked row').
    intros j inside. destruct j as [|[|j]].
    - exact available.
    - change (checked_suffix_morphisms Σ d (first_part e' :: D)).
      assert (full : mor_size e' = 2).
      { destruct (value_row_morphism_width e' (Logic.proj1 (Logic.proj2 row'))). lia. }
      assert (short : mor_size (first_part e') = 1).
      { exact (Logic.proj2 (Logic.proj2 (FirstPartMorphismPrefix.first_part_morphism_width e' full))). }
      assert (rank' : mor_size e' = n).
      { unfold e', new. now rewrite !sub_entry_mor_size. }
      exact (H 1 ltac:(lia) D (first_part e') short (recorded_structured_row_first_part D e' row') available).
    - destruct (value_row_morphism_width e' (Logic.proj1 (Logic.proj2 row'))). lia.
  }
  exact (build (mor_size e) es e eq_refl supported predecessor).
Qed.

Inductive structured_signature_entries : list entry -> Prop :=
| structured_signature_base es : ordinary_based_entries es -> structured_signature_entries es
| structured_signature_value es e : structured_signature_entries es ->
  recorded_structured_row es e -> structured_signature_entries (e :: es).

Theorem structured_signature_checked_suffixes Σ d es :
  definitions_ok Σ -> structured_signature_entries es -> checked_suffix_morphisms Σ d es.
Proof.
  intros checked supported. induction supported as [es base|es e tail IH row].
  - intros later earlier k layout. apply ordinary_based_signature_morphism_formation; [exact checked|].
    apply ordinary_based_entries_weaken.
    apply (BasedSignatureFormation.ordinary_based_entries_suffix later).
    now rewrite layout.
  - exact (structured_row_extends_checked_suffixes Σ d es e checked row IH).
Qed.

Theorem structured_signature_morphism_formation Σ d es :
  definitions_ok Σ -> structured_signature_entries es -> checked_signature_morphism_formation Σ d es.
Proof.
  intros checked supported.
  pose proof (structured_signature_checked_suffixes Σ d es checked supported [] es 0 eq_refl) as formation.
  now rewrite StructureSourceSubstitution.wk_sg_zero in formation.
Qed.

Theorem structured_signature_mor_contraction_formation Σ Γ d es s T δ :
  definitions_ok Σ -> structured_signature_entries es ->
  telescope_contracts Σ Γ (eMor (Sg d es) s) T δ ->
  derivable Σ (j_ctx (T ++ Γ)) /\ derivable Σ (j_args Γ δ T).
Proof.
  intros checked supported. apply morphism_contraction_formation_from_checked_prefixes; [exact checked|].
  intro any. split.
  - now apply structured_signature_morphism_formation.
  - exact (structured_signature_checked_suffixes Σ d es checked supported [] es (total entry_size es) eq_refl).
Qed.
