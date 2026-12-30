(* A full or shortened structured row extends the checked signature prefixes. *)
From Stdlib Require Import List Lia Arith.Wf_nat.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import BaselessValueRowFormation BasedSignatureFormation BasedSignatureInterleaving FamilyValueSourceActions CheckedSignaturePrefixes FirstPartMorphismPrefix LiftComponentSubstitution
  MorphismPrefixFormation MorphismTelescopeFormation OrdinaryCutEntryFormation PlacesAmbientPlacement
  OverCellFormation PlacesAmbientSyntax RecordedSignatureSyntax RelativePlaceLookup RuleWidths SignaturePrefixes
  SignatureScope SignatureSourceSubstitution StructuredCutPredecessors StructuredRowFormation StructuredRowFramePlugs
  StructuredSecondFormation StructuredValueInputs StructureSourceSubstitution SubstitutionJudgment.
Import ListNotations.

Definition recorded_structured_row es e :=
  all_entries AnySignature [] [] None (e :: es) /\ value_entry e /\
  exists Z P r, part_sources es e 0 = [of_value (structure Z P) (Some r)].

Local Lemma value_row_morphism_width e :
  value_entry e -> 0 < mor_size e <= 2.
Proof. destruct e; cbn [value_entry mor_size]; intros; try contradiction; lia. Qed.

Local Lemma baseless_any_entries_substitution f es :
  all_entries AnySignature [] [] None es ->
  all_entries AnySignature [] [] None (substitute_entries f es).
Proof.
  intro placed.
  destruct placement_ambient_transport as (_ & _ & _ & entries_place & _).
  pose proof (entries_place _ _ _ _ _ placed f) as image.
  change (all_entries AnySignature [] [] None (substitute_entries (up_sub 0 f) es)) in image.
  now rewrite PlacesAmbientPlacement.substitute_entries_zero_lift in image.
Qed.

Local Lemma recorded_structured_row_substitution f es e :
  recorded_structured_row es e ->
  recorded_structured_row (substitute_entries f es) (sub_entry (up_sub (total entry_size es) f) e).
Proof.
  intros (placed & shape & Z & P & r & exact_source).
  assert (row : entry_ok AnySignature [] [] None es e) by now inversion placed.
  unfold recorded_structured_row. split.
  - rewrite <- substitute_entries_cons. now apply baseless_any_entries_substitution.
  - split; [clear -shape; now destruct e|].
    set (g := up_sub (total entry_size es) f).
    exists (sub g Z), (sub_sg g P), r.
    pose proof (placed_entry_sources_substitution f AnySignature [] [] None es e 0
        row (Logic.proj1 (value_row_morphism_width e shape))) as image.
    now rewrite exact_source in image.
Qed.

Local Lemma recorded_structured_row_first_part es e :
  recorded_structured_row es e -> recorded_structured_row es (first_part e).
Proof.
  intros (placed & shape & Z & P & r & exact_source).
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
  intros checked (placed & shape & Z & P & r & exact_source) available Γ σ τ h j inside any premises σ_typed τ_typed D s t ones morphism.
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
      exact_source σ_typed τ_typed frame morphism point actual generic).
  - exact (checked_full_structured_second_component Σ Γ d es e Z P r σ τ h checked any premises placed shape
      ltac:(lia) exact_source σ_typed τ_typed frame morphism point actual generic).
Qed.

Definition recorded_baseless_value_row es e :=
  all_entries AnySignature [] [] None (e :: es) /\ value_entry e /\
  exists w r, part_sources es e 0 = [of_value w r] /\
    (r <> None -> uses_object_source w).

Definition supported_value_row es e :=
  recorded_structured_row es e \/ recorded_baseless_value_row es e.

Local Lemma supported_value_row_substitution f es e :
  supported_value_row es e ->
  supported_value_row (substitute_entries f es) (sub_entry (up_sub (total entry_size es) f) e).
Proof.
  intros [structure|(placed & shape & w & r & sources & ordinary)].
  - left. now apply recorded_structured_row_substitution.
  - right. repeat split.
    + rewrite <- substitute_entries_cons. now apply baseless_any_entries_substitution.
    + clear -shape. now destruct e.
    + set (g := up_sub (total entry_size es) f).
      exists (sub_value g w), r. split.
      * assert (entry : entry_ok AnySignature [] [] None es e) by now inversion placed.
        pose proof (placed_entry_sources_substitution f AnySignature [] [] None es e 0
          entry (Logic.proj1 (value_row_morphism_width e shape))) as image.
        now rewrite sources in image.
      * intro present. specialize (ordinary present). now destruct w.
Qed.

Local Lemma supported_value_row_first_part es e :
  supported_value_row es e -> supported_value_row es (first_part e).
Proof.
  intros [structure|(placed & shape & w & r & sources & ordinary)].
  - left. now apply recorded_structured_row_first_part.
  - right. repeat split.
    + inversion placed; subst. constructor; [assumption|now apply first_part_entry_ok].
    + clear -shape. now destruct e.
    + exists w, r. now rewrite first_part_sources.
Qed.

Local Lemma supported_value_cut_components Σ d es e :
  definitions_ok Σ -> supported_value_row es e ->
  (forall j, j < mor_size e -> checked_suffix_morphisms Σ d (cut e j es)) ->
  ordinary_cut_component_formation Σ d es e.
Proof.
  intros checked [structure|(placed & shape & w & r & sources & ordinary)] available.
  - exact (structured_ordinary_cut_components Σ d es e checked structure available).
  - intros Γ σ τ h j inside any premises σ_typed τ_typed D s t ones morphism.
    destruct (value_row_morphism_width e shape) as [_ bound].
    specialize (available j inside). destruct j as [|[|j]]; try lia.
    + unfold ones, s, t, D in morphism |- *. rewrite !Nat.sub_0_r in morphism |- *.
      exact (checked_initial_baseless_row_component Σ Γ d es e w r σ τ h checked any premises placed shape
        sources ordinary available σ_typed τ_typed morphism).
    + exact (checked_full_baseless_row_second_component Σ Γ d es e w r σ τ h checked any premises placed shape
        ltac:(lia) sources ordinary available σ_typed τ_typed morphism).
Qed.

Definition supported_cut_row es e :=
  supported_value_row es e \/ recorded_over_cell es e.

Local Lemma supported_cut_row_width es e :
  supported_cut_row es e -> 0 < mor_size e <= 2.
Proof.
  intros [[(_ & shape & _)|(_ & shape & _)]|(_ & X & r & selected & _)].
  - now apply value_row_morphism_width.
  - now apply value_row_morphism_width.
  - exact (OverCellFormation.over_cell_morphism_width e r selected).
Qed.

Local Lemma recorded_over_cell_substitution f es e :
  recorded_over_cell es e ->
  recorded_over_cell (substitute_entries f es) (sub_entry (up_sub (total entry_size es) f) e).
Proof.
  intros (placed & X & r & selected & sources & action). split.
  - rewrite <- substitute_entries_cons. now apply baseless_any_entries_substitution.
  - set (g := up_sub (total entry_size es) f).
    exists (sub g X), r. split; [now destruct e|]. split.
    + assert (head : entry_ok AnySignature [] [] None es e) by now inversion placed.
      assert (inside : 0 < mor_size e).
      { exact (Logic.proj1 (OverCellFormation.over_cell_morphism_width e r selected)). }
      pose proof (placed_entry_sources_substitution f AnySignature [] [] None es e 0 head inside) as image.
      now rewrite sources in image.
    + now apply operation_source_substitution.
Qed.

Local Lemma supported_cut_row_substitution f es e :
  supported_cut_row es e ->
  supported_cut_row (substitute_entries f es) (sub_entry (up_sub (total entry_size es) f) e).
Proof.
  intros [value|cell].
  - left. now apply supported_value_row_substitution.
  - right. now apply recorded_over_cell_substitution.
Qed.

Local Lemma supported_cut_row_first_part es e :
  supported_cut_row es e -> supported_cut_row es (first_part e).
Proof.
  intros [value|(placed & X & r & selected & sources & action)].
  - left. now apply supported_value_row_first_part.
  - right. split.
    + inversion placed; subst. constructor; [assumption|now apply first_part_entry_ok].
    + exists X, r. split; [now destruct e|]. now rewrite first_part_sources.
Qed.

Local Lemma supported_cut_components Σ d es e :
  definitions_ok Σ -> supported_cut_row es e ->
  (forall j, j < mor_size e -> checked_suffix_morphisms Σ d (cut e j es)) ->
  ordinary_cut_component_formation Σ d es e.
Proof.
  intros checked [value|cell] available.
  - now apply supported_value_cut_components.
  - now apply checked_over_cell_cut_components.
Qed.

Theorem cut_row_extends_checked_suffixes Σ d es e :
  definitions_ok Σ -> supported_cut_row es e ->
  checked_suffix_morphisms Σ d es -> checked_suffix_morphisms Σ d (e :: es).
Proof.
  intros checked supported predecessor.
  assert (build : forall n tail head, mor_size head = n ->
    supported_cut_row tail head ->
    checked_suffix_morphisms Σ d tail -> checked_suffix_morphisms Σ d (head :: tail)).
  {
    induction n using lt_wf_ind.
    intros tail head rank row tail_suffixes.
    apply checked_suffix_morphisms_extend; [exact tail_suffixes|].
    intros k older new older_forms.
    assert (row_weak : supported_cut_row older new).
    {
      unfold older, new. rewrite CheckedSignaturePrefixes.weakened_entries_eq.
      now apply supported_cut_row_substitution.
    }
    destruct (supported_cut_row_width _ _ row_weak) as [_ bound].
    unfold checked_signature_head_extension.
    intros Γ σ τ any premises source target. cbv zeta. intros formed point.
    apply (checked_ordinary_entry_from_cut_components Σ Γ d older new σ τ checked bound any premises source target);
      [|exact formed|exact point].
    intro i.
    set (D := entries (wk_sg i (Sg d older))).
    set (e' := sub_entry (up_sub (total entry_size older) (shift_variables i)) new).
    assert (row' : supported_cut_row D e').
    {
      unfold D, e'. rewrite CheckedSignaturePrefixes.weakened_entries_eq.
      now apply supported_cut_row_substitution.
    }
    assert (available : checked_suffix_morphisms Σ d D) by now apply checked_suffix_morphisms_weaken.
    apply (supported_cut_components Σ d D e' checked row').
    intros j inside. destruct j as [|[|j]].
    - exact available.
    - change (checked_suffix_morphisms Σ d (first_part e' :: D)).
      assert (full : mor_size e' = 2).
      { destruct (supported_cut_row_width _ _ row'). lia. }
      assert (short : mor_size (first_part e') = 1).
      { exact (Logic.proj2 (Logic.proj2 (FirstPartMorphismPrefix.first_part_morphism_width e' full))). }
      assert (rank' : mor_size e' = n).
      { unfold e', new. now rewrite !sub_entry_mor_size. }
      exact (H 1 ltac:(lia) D (first_part e') short (supported_cut_row_first_part D e' row') available).
    - destruct (supported_cut_row_width _ _ row'). lia.
  }
  exact (build (mor_size e) es e eq_refl supported predecessor).
Qed.

Theorem value_row_extends_checked_suffixes Σ d es e :
  definitions_ok Σ -> supported_value_row es e ->
  checked_suffix_morphisms Σ d es -> checked_suffix_morphisms Σ d (e :: es).
Proof.
  intros checked row. apply cut_row_extends_checked_suffixes; [exact checked|now left].
Qed.

Theorem structured_row_extends_checked_suffixes Σ d es e :
  definitions_ok Σ -> recorded_structured_row es e ->
  checked_suffix_morphisms Σ d es -> checked_suffix_morphisms Σ d (e :: es).
Proof.
  intros checked row suffixes.
  exact (value_row_extends_checked_suffixes Σ d es e checked (or_introl row) suffixes).
Qed.

Inductive structured_signature_entries : list entry -> Prop :=
| structured_signature_base es : ordinary_based_entries es -> structured_signature_entries es
| structured_signature_value es e : structured_signature_entries es ->
  recorded_structured_row es e -> structured_signature_entries (e :: es)
| structured_signature_ordinary es e : structured_signature_entries es ->
  ordinary_based_head es e -> structured_signature_entries (e :: es)
| structured_signature_baseless_value es e : structured_signature_entries es ->
  recorded_baseless_value_row es e -> structured_signature_entries (e :: es)
| structured_signature_over_cell es e : structured_signature_entries es ->
  recorded_over_cell es e -> structured_signature_entries (e :: es).

Local Lemma placed_value_row_supported es e :
  all_entries AnySignature [] [] None (e :: es) -> value_entry e -> supported_value_row es e.
Proof.
  intros placed shape.
  assert (source : exists w r, part_sources es e 0 = [of_value w r]).
  {
    destruct e; cbn [value_entry] in shape; try contradiction;
      cbn [part_sources]; rewrite wk_value_zero; now do 2 eexists.
  }
  destruct source as (w & r & source).
  destruct w as [S t N F | N F | Z P].
  - right. split; [exact placed|]. split; [exact shape|].
    exists (pulled S t N F), r. split; [exact source|intros _; exact I].
  - right. split; [exact placed|]. split; [exact shape|].
    exists (itself N F), r. split; [exact source|intros _; exact I].
  - destruct r as [r|].
    + left. split; [exact placed|]. split; [exact shape|]. now exists Z, P, r.
    + right. split; [exact placed|]. split; [exact shape|].
      exists (structure Z P), None. split; [exact source|intros absurd; exact (False_rect _ (absurd eq_refl))].
Qed.

Theorem baseless_placed_signature_supported es :
  all_entries AnySignature [] [] None es -> structured_signature_entries es.
Proof.
  induction es as [|e es IH]; intro entries.
  - apply structured_signature_base. constructor.
  - assert (head : entry_ok AnySignature [] [] None es e) by now inversion entries.
    assert (tail : all_entries AnySignature [] [] None es) by now inversion entries.
    specialize (IH tail).
    assert (value_case : value_entry e -> structured_signature_entries (e :: es)).
    {
      intro shape. destruct (placed_value_row_supported es e entries shape) as [structure|plain].
      - now apply structured_signature_value.
      - now apply structured_signature_baseless_value.
    }
    destruct e as [|B|v s|A R|w|w r|w c inverses r|k F G r bs|w r|w r|F G r bs];
      try solve [apply structured_signature_ordinary; [exact IH|constructor]];
      try solve [apply value_case; exact I].
    + apply structured_signature_ordinary; [exact IH|now apply ordinary_field_head_from_placement].
    + inversion head; subst. apply structured_signature_ordinary; [exact IH|].
      now apply ordinary_over_head_from_placement.
    + apply structured_signature_over_cell; [exact IH|].
      exact (recorded_over_cell_from_placement _ _ r entries eq_refl).
    + apply structured_signature_over_cell; [exact IH|].
      exact (recorded_over_cell_from_placement _ _ r entries eq_refl).
Qed.

Theorem structured_signature_checked_suffixes Σ d es :
  definitions_ok Σ -> structured_signature_entries es -> checked_suffix_morphisms Σ d es.
Proof.
  intros checked supported. induction supported as [es base|es e tail IH row|es e tail IH ordinary|es e tail IH baseless|es e tail IH over_cell_row].
  - intros later earlier k layout. apply ordinary_based_signature_morphism_formation; [exact checked|].
    apply ordinary_based_entries_weaken.
    apply (BasedSignatureFormation.ordinary_based_entries_suffix later).
    now rewrite layout.
  - exact (structured_row_extends_checked_suffixes Σ d es e checked row IH).
  - exact (ordinary_head_extends_checked_suffixes Σ d es e checked ordinary IH).
  - exact (value_row_extends_checked_suffixes Σ d es e checked (or_intror baseless) IH).
  - exact (cut_row_extends_checked_suffixes Σ d es e checked (or_intror over_cell_row) IH).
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

Theorem baseless_placed_signature_morphism_formation Σ d es :
  definitions_ok Σ -> all_entries AnySignature [] [] None es ->
  checked_signature_morphism_formation Σ d es.
Proof.
  intros checked placed.
  exact (structured_signature_morphism_formation Σ d es checked (baseless_placed_signature_supported es placed)).
Qed.

Theorem baseless_placed_mor_contraction_formation Σ Γ d es s T δ :
  definitions_ok Σ -> all_entries AnySignature [] [] None es ->
  telescope_contracts Σ Γ (eMor (Sg d es) s) T δ ->
  derivable Σ (j_ctx (T ++ Γ)) /\ derivable Σ (j_args Γ δ T).
Proof.
  intros checked placed.
  exact (structured_signature_mor_contraction_formation Σ Γ d es s T δ checked
    (baseless_placed_signature_supported es placed)).
Qed.
