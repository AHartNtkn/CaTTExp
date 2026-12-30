(* Ordinary declarations over any prefix covered by the shared invariant. *)
From Stdlib Require Import List Lia.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import BasedSignatureFormation CheckedSignaturePrefixes ElMorphismPrefixFormation
  LiftComponentSubstitution MorphismTelescopeFormation OrdinaryCutEntryFormation RecordedAmbientMotive RecordedMotivePlacement RecordedSignatureSyntax RuleWidths
  StructuredCutPredecessors SubstitutionJudgment.
Import ListNotations.

Local Lemma ordinary_single_head_components Σ d es e :
  definitions_ok Σ -> ordinary_based_head es e -> entry_size e = 1 -> mor_size e = 1 ->
  checked_suffix_morphisms Σ d es -> ordinary_cut_component_formation Σ d es e.
Proof.
  intros checked head width size available Γ σ τ h j index any premises source target D s t ones morphism.
  assert (zero : j = 0) by lia. subst j.
  unfold ones, D, s, t in morphism |- *. cbn [cut] in morphism |- *.
  rewrite !Nat.sub_0_r, width in morphism |- *.
  assert (layout : sg_ctx (e :: es) = part_ty es e 0 :: sg_ctx es).
  { cbn [sg_ctx]. now rewrite width. }
  destruct σ as [|x σ], τ as [|y τ].
  all: try match goal with typed : derivable _ (j_args _ [] (sg_ctx (?e :: ?es))) |- _ =>
    rewrite layout in typed; apply arguments_length in typed; discriminate
  end.
  pose proof source as source_tail.
  rewrite layout in source_tail. apply arguments_ext_iff in source_tail as [source_tail _].
  destruct (checked_predecessor_frame_data Σ Γ d es σ checked (any_signature_tail _ _ _ any)
    (checked_signature_premises_tail _ _ _ _ _ premises) source_tail available)
    as (frame & identity & frames & generic).
  exact (supported_head_component Σ Γ d es e σ τ h x y checked head width any premises source target
    frame frames generic morphism identity).
Qed.

Theorem ordinary_head_extends_checked_suffixes Σ d es e :
  definitions_ok Σ -> ordinary_based_head es e ->
  checked_suffix_morphisms Σ d es -> checked_suffix_morphisms Σ d (e :: es).
Proof.
  intros checked head tail. apply checked_suffix_morphisms_extend; [exact tail|].
  intros k older new older_forms.
  assert (shape : ordinary_based_head older new).
  {
    unfold older, new. rewrite CheckedSignaturePrefixes.weakened_entries_eq.
    now apply ordinary_based_head_substitution.
  }
  assert (form : (exists v s, new = el v s) \/ (entry_size new = 1 /\ mor_size new = 1)).
  { destruct shape; try (now right); left; now do 2 eexists. }
  unfold checked_signature_head_extension.
  intros Γ σ τ any premises source target. cbv zeta. intros context identity.
  destruct form as [(sign & side & ->)|[width size]].
  - destruct (any_signature_entries _ any) as [bz placed].
    destruct (CheckedSignaturePrefixes.checked_signature_scopes Σ Γ d _ checked any premises) as [scope display].
    exact (el_entry_morphism_formation Σ Γ AnySignature bz d sign side older σ τ checked placed scope display
      source target context identity).
  - apply (checked_ordinary_entry_from_cut_components Σ Γ d older new σ τ checked ltac:(lia)
      any premises source target); [|exact context|exact identity].
    intro a.
    set (D := entries (wk_sg a (Sg d older))).
    set (e' := sub_entry (up_sub (total entry_size older) (shift_variables a)) new).
    apply ordinary_single_head_components; [exact checked| | | |].
    + unfold D, e'. rewrite CheckedSignaturePrefixes.weakened_entries_eq.
      now apply ordinary_based_head_substitution.
    + unfold e'. now rewrite sub_entry_size.
    + unfold e'. now rewrite sub_entry_mor_size.
    + unfold D. now apply checked_suffix_morphisms_weaken.
Qed.

(* An ambient source at record zero can discard any entries. *)
Theorem ordinary_field_head_from_recorded_cuts es A R :
  all_entries AnySignature [] [] None (field A R :: es) ->
  (forall r, In (Some r) R -> empty_or_detached_recorded_cut es r) ->
  ordinary_based_head es (field A R).
Proof.
  intros placed cuts.
  assert (field_ok : entry_ok AnySignature [] [] None es (field A R)) by now inversion placed.
  assert (maps : of_maps A) by now inversion field_ok.
  assert (records : Forall2 (recorded es) (fst (base_type A)) R) by now inversion field_ok.
  assert (endpoints : between AnySignature [] [] None es (fst (base_type A)) (snd (base_type A))).
  { now inversion field_ok. }
  assert (covariance : Forall (cov es [] None) (fst (base_type A)) /\ cov es [] None (snd (base_type A))).
  { inversion endpoints; subst; try discriminate. now rewrite app_nil_r in *. }
  destruct covariance as [inputs target]. apply ordinary_head_field; [exact maps| |exact target].
  clear -records inputs cuts.
  revert inputs cuts. induction records as [|X r Xs Rs record rest IH]; intros inputs cuts.
  - constructor.
  - constructor.
    + apply operation_source_at_empty_or_detached_cut; [exact (Forall_inv inputs)|exact record|].
      intros k equal. apply cuts. rewrite equal. now left.
    + apply IH; [exact (Forall_inv_tail inputs)|]. intros k member. apply cuts. now right.
Qed.

Lemma ordinary_over_head_from_recorded_cuts es A R w :
  all_entries AnySignature [] [] None (over w :: field A R :: es) ->
  (forall r, In (Some r) R -> empty_or_detached_recorded_cut es r) ->
  ordinary_based_head (field A R :: es) (over w).
Proof.
  intros placed cuts.
  assert (field_placed : all_entries AnySignature [] [] None (field A R :: es)) by now inversion placed.
  pose proof (ordinary_field_head_from_recorded_cuts es A R field_placed cuts) as head.
  inversion head; subst. now apply ordinary_head_over.
Qed.

Theorem ordinary_field_head_from_detached_cuts es A R :
  all_entries AnySignature [] [] None (field A R :: es) ->
  (forall r, In (Some r) R -> detached_without_el (source_later es r)) ->
  ordinary_based_head es (field A R).
Proof.
  intros placed cuts. apply ordinary_field_head_from_recorded_cuts; [exact placed|].
  intros r member. right. now apply cuts.
Qed.

Lemma ordinary_over_head_from_detached_cuts es A R w :
  all_entries AnySignature [] [] None (over w :: field A R :: es) ->
  (forall r, In (Some r) R -> detached_without_el (source_later es r)) ->
  ordinary_based_head (field A R :: es) (over w).
Proof.
  intros placed cuts. apply ordinary_over_head_from_recorded_cuts; [exact placed|].
  intros r member. right. now apply cuts.
Qed.
