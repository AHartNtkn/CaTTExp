(* Ordinary multimap components on an arbitrary checked prefix. *)
From Stdlib Require Import List Lia.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import BasedProjectionFormation BasedSourceActions CheckedSignaturePrefixes ConeSubstitution OperationFramePlugs
  MorphismTelescopeFormation OrdinaryFieldFormation OrdinaryMorphismFormation PartSourceArity PartSourceScope
  PlacesAmbientSyntax RecordedMotivePlacement RecordedOperationFormation RecordedSignatureSyntax RecordedSourceActions
  RelativePlacementTransport RenamingSound RenamingSyntax RuleWidths
  SignaturePlacedContextSubstitution SignatureProjectionTyping SimultaneousWhiskArguments SourceSubstitution
  StructureSourceScope Substitution SubstitutionJudgment TypedRenaming.
Import ListNotations.

Lemma checked_frame_generic_plugs Σ Γ d es σ Xs R :
  definitions_ok Σ -> any_signature (Sg d es) -> Forall (derivable Σ) (sg_ok Γ (Sg d es)) ->
  Forall2 (operation_source es) Xs R ->
  derivable Σ (j_args Γ σ (sg_ctx es)) ->
  Forall (fun X => derivable Σ (j_tm (sg_ctx es ++ Γ) X star)) Xs ->
  let P := Sg d es in let F := morphism_frame P σ in
  let n := sg_size P in let m := sg_mor P in let K := n + m in
  let W := wk_sg K P in
  checked_suffix_frames Σ (F ++ Γ) d (entries W) -> derivable Σ (j_ctx (F ++ Γ)) ->
  let Xs' := map (ren (wk_in n K)) Xs in
  typed_input_plugs Σ (F ++ Γ) (map (sub (at_ (vs m n))) Xs')
    (map (source_map self_pull d (entries W) (map (wk K) σ) (vs m n) (vs 0 m)
      (map (wk K) (one_mor d es σ))) (with_records Xs' R)).
Proof.
  intros checked placement premises records source objects P F n m K W framesW frame Xs'.
  destruct (any_signature_entries _ placement) as [bz placed].
  destruct (CheckedSignaturePrefixes.checked_signature_scopes Σ Γ d es checked placement premises)
    as [scope display].
  destruct (frame_generic_arguments_at_placement Σ Γ d es σ AnySignature bz
    checked placed scope display source frame) as (_ & sourceW & targetW & morphismW).
  fold P F n m K W in sourceW, targetW, morphismW.
  assert (widthF : length F = K) by apply morphism_frame_width.
  assert (placementW : any_signature W).
  { unfold W. rewrite ConeSubstitution.wk_sg_as_sub. now apply PlacesAmbientPlacement.any_signature_ambient_substitution. }
  assert (direction : W = Sg d (entries W)) by reflexivity.
  assert (premisesW : Forall (derivable Σ) (sg_ok (F ++ Γ) W)).
  {
    unfold W. rewrite <- widthF.
    exact (checked_signature_premises_weaken Σ Γ F AnySignature bz d es checked frame placed premises).
  }
  assert (displayW : sg_ctx (entries W) = sub_ctx (shift_variables K) (sg_ctx es)).
  {
    unfold W, P. rewrite ConeSubstitution.wk_sg_as_sub.
    exact (placed_signature_context_action (shift_variables K) d AnySignature [] [] bz es placed [] es eq_refl).
  }
  assert (declared : Forall (fun X => derivable Σ (j_tm (sg_ctx (entries W) ++ F ++ Γ) X star)) Xs').
  {
    unfold Xs'. apply Forall_map. eapply Forall_impl; [|exact objects].
    intros X typed.
    pose proof (derivable_renaming_aligned Σ checked _ typed Γ (F ++ Γ) (sg_ctx es)
      (Nat.add (length F)) eq_refl (typed_renaming_weaken Σ Γ F frame)) as image.
    change (derivable Σ (j_tm
      (sub_ctx (shift_variables (length F)) (sg_ctx es) ++ F ++ Γ)
      (ren (wk_in (length (sg_ctx es)) (length F)) X) star)) in image.
    rewrite sg_ctx_length, widthF in image. fold n in image.
    now rewrite displayW.
  }
  assert (recordsW : Forall2 (operation_source (entries W)) Xs' R)
    by exact (OperationFramePlugs.weaken_operation_sources K d es Xs R records).
  exact (checked_recorded_operation_plugs Σ (F ++ Γ) d (entries W)
    (map (wk K) σ) (vs m n) (vs 0 m) (map (wk K) (one_mor d es σ)) Xs' R
    checked ltac:(now rewrite <- direction) ltac:(now rewrite <- direction)
    recordsW declared sourceW targetW morphismW framesW).
Qed.

Theorem checked_ordinary_component_and_identity Σ Γ d es e A R σ τ h x y :
  definitions_ok Σ -> any_signature (Sg d es) -> Forall (derivable Σ) (sg_ok Γ (Sg d es)) ->
  entry_size e = 1 ->
  part_ty es e 0 = A -> of_maps A ->
  part_sources es e 0 = with_records (fst (base_type A)) R ->
  Forall2 (operation_source es) (fst (base_type A)) R ->
  cov (dummies (total mor_size es) ++ es) [] None (wk (total mor_size es) (snd (base_type A))) ->
  Forall (scoped_recorded_source (length Γ) es) (part_sources es e 0) ->
  (forall σ τ h ones,
    comp_ty d es e 0 σ τ h ones = comp_ty d es (field A R) 0 σ τ h ones) ->
  (forall σ ones, one_comp d es e 0 σ ones = one_comp d es (field A R) 0 σ ones) ->
  derivable Σ (j_ctx (sg_ctx (e :: es) ++ Γ)) ->
  derivable Σ (j_args Γ (x :: σ) (sg_ctx (e :: es))) ->
  derivable Σ (j_args Γ (y :: τ) (sg_ctx (e :: es))) ->
  let P := Sg d es in let ones := one_mor d es σ in
  derivable Σ (j_ctx (morphism_frame P σ ++ Γ)) ->
  checked_suffix_frames Σ Γ d es ->
  checked_suffix_frames Σ (morphism_frame P σ ++ Γ) d
    (entries (wk_sg (sg_size P + sg_mor P) P)) ->
  derivable Σ (j_args Γ h (mor_ctx P σ τ ones)) ->
  derivable Σ (j_args Γ ones (mor_ctx P σ σ ones)) ->
  derivable Σ (j_ty Γ (comp_ty d es e 0 (x :: σ) (y :: τ) h ones)) /\
  derivable Σ (j_tm Γ (one_comp d es e 0 (x :: σ) ones)
    (comp_ty d es e 0 (x :: σ) (x :: σ) ones ones)).
Proof.
  intros checked placement premises one_slot type_eq based sources_eq records guard scoped comp_eq id_eq
    formed left right P ones frame frames framesW morphism identity.
  assert (telescope : sg_ctx (e :: es) = A :: sg_ctx es).
  {
    cbn [sg_ctx]. rewrite one_slot.
    change (part_ty es e 0 :: sg_ctx es = A :: sg_ctx es). now rewrite type_eq.
  }
  rewrite telescope in formed, left, right.
  pose proof (Logic.proj1 (Logic.proj1 (arguments_ext_iff _ _ _ _ _ _) left)) as source.
  pose proof (Logic.proj1 (Logic.proj1 (arguments_ext_iff _ _ _ _ _ _) right)) as target.
  assert (A_formed : derivable Σ (j_ctx (sg_ctx (field A R :: es) ++ Γ))) by exact formed.
  pose proof (displayed_field_objects_typed Σ Γ es A R based A_formed) as endpoints.
  set (Xs := fst (base_type A)) in *. set (Z := snd (base_type A)) in *.
  pose proof (Forall_inv_tail endpoints) as declared_inputs.
  pose proof (ordinary_morphism_contraction Σ Γ P σ placement premises source) as contract.
  destruct (any_signature_entries _ placement) as [bz placed].
  destruct (CheckedSignaturePrefixes.checked_signature_scopes Σ Γ d es checked placement premises)
    as [scope display].
  pose proof (morphism_frame_arguments_at_placement Σ Γ d es σ τ h placed scope display source target morphism)
    as args.
  pose proof (checked_recorded_operation_plugs Σ Γ d es σ σ ones ones Xs R checked placement premises
    records declared_inputs source source identity frames) as plugs_id.
  pose proof (checked_recorded_operation_plugs Σ Γ d es σ τ h ones Xs R checked placement premises
    records declared_inputs source target morphism frames) as plugs.
  assert (width : length σ = total entry_size es).
  { rewrite <- sg_ctx_length. now apply (arguments_length Σ Γ). }
  assert (instantiated : Forall (fun X => derivable Σ (j_tm Γ X star)) (map (sub (at_ σ)) Xs)).
  {
    apply Forall_map. eapply Forall_impl; [|exact declared_inputs]. intros X typed.
    exact (substitute_relative_term Σ Γ _ σ X star checked source typed).
  }
  pose proof (Logic.proj2 (operation_generic_motive Σ Γ d es Xs R Z σ ones checked
    (operation_inputs_recorded es Xs R records) guard (Forall_inv endpoints) width instantiated frame)) as natural.
  assert (atom_sources : part_sources es (field A R) 0 = with_records Xs R).
  { cbn [part_sources]. now rewrite OperationFramePlugs.map_field_inputs. }
  assert (source_inputs : forall s, inputs (view (sub_ty (at_ s) A)) = map (sub (at_ s)) Xs).
  {
    intro s. rewrite OperationFramePlugs.map_field_inputs, base_type_substitution
      by (assumption || now apply of_maps_substitution).
    reflexivity.
  }
  pose proof (checked_frame_generic_plugs Σ Γ d es σ Xs R checked placement premises records source declared_inputs
    framesW frame) as generic.
  assert (generic_domain : inputs (view (wk_ty (sg_mor P) A)) =
    map (sub (at_ (vs (sg_mor P) (sg_size P))))
      (map (ren (wk_in (sg_size P) (sg_size P + sg_mor P))) Xs)).
  {
    rewrite map_map. simpl. rewrite (map_ext _ (wk (sg_mor P))) by apply RecordedOperationFormation.operation_generic_target.
    unfold wk_ty. rewrite ren_ty_as_sub.
    rewrite OperationFramePlugs.map_field_inputs, base_type_substitution
      by (assumption || now apply of_maps_substitution).
    unfold sub_args. cbn [fst]. apply map_ext. intro X. symmetry. apply wk_as_sub.
  }
  assert (field_scoped : Forall (scoped_recorded_source (length Γ) es) (part_sources es (field A R) 0)).
  { now rewrite atom_sources, <- sources_eq. }
  rewrite !comp_eq, id_eq.
  eapply (ordinary_field_entry_component_formation Σ Γ d es A R σ τ h x y
    checked based field_scoped contract A_formed frame left right args).
  - now rewrite atom_sources.
  - cbv zeta. fold P.
    now rewrite generic_domain, atom_sources, OperationFramePlugs.weaken_atom_recorded_sources.
  - now rewrite source_inputs, atom_sources.
  - now rewrite source_inputs, atom_sources.
Qed.

Theorem checked_field_component_and_identity Σ Γ d es A R σ τ h x y :
  definitions_ok Σ -> any_signature (Sg d (field A R :: es)) ->
  Forall (derivable Σ) (sg_ok Γ (Sg d (field A R :: es))) ->
  Forall2 (operation_source es) (fst (base_type A)) R ->
  cov (dummies (total mor_size es) ++ es) [] None (wk (total mor_size es) (snd (base_type A))) ->
  derivable Σ (j_args Γ (x :: σ) (sg_ctx (field A R :: es))) ->
  derivable Σ (j_args Γ (y :: τ) (sg_ctx (field A R :: es))) ->
  let P := Sg d es in let ones := one_mor d es σ in
  derivable Σ (j_ctx (morphism_frame P σ ++ Γ)) ->
  checked_suffix_frames Σ Γ d es ->
  checked_suffix_frames Σ (morphism_frame P σ ++ Γ) d
    (entries (wk_sg (sg_size P + sg_mor P) P)) ->
  derivable Σ (j_args Γ h (mor_ctx P σ τ ones)) ->
  derivable Σ (j_args Γ ones (mor_ctx P σ σ ones)) ->
  derivable Σ (j_ty Γ (comp_ty d es (field A R) 0 (x :: σ) (y :: τ) h ones)) /\
  derivable Σ (j_tm Γ (one_comp d es (field A R) 0 (x :: σ) ones)
    (comp_ty d es (field A R) 0 (x :: σ) (x :: σ) ones ones)).
Proof.
  intros checked placed premises records guard source target P ones frame frames framesW morphism identity.
  destruct (any_signature_entries _ placed) as [bz entries_placed].
  destruct (CheckedSignaturePrefixes.checked_signature_scopes Σ Γ d _ checked placed premises) as [scope display].
  assert (based : of_maps A).
  { inversion entries_placed as [|? ? ? ? ? ? _ head]; subst. now inversion head. }
  destruct (ordinary_component_sources_scoped (length Γ) AnySignature d es (field A R) 0 bz
    ltac:(discriminate) ltac:(cbn [mor_size]; lia) ltac:(cbn [mor_size]; lia)
    entries_placed scope display) as (_ & _ & _ & _ & scoped).
  apply (checked_ordinary_component_and_identity Σ Γ d es (field A R) A R σ τ h x y);
    try assumption; try reflexivity.
  - now apply any_signature_tail in placed.
  - now apply checked_signature_premises_tail in premises.
  - cbn [part_sources]. now rewrite OperationFramePlugs.map_field_inputs.
  - exact (Forall_inv premises).
Qed.

Lemma covariance_without_base vis bz X :
  cov vis [] bz X -> cov vis [] None X.
Proof.
  inversion 1; subst.
  - apply cov_fixed, fixed_over. rewrite app_nil_r.
    now apply (fixed_empty_hidden_over_ctx vis bz).
  - now apply cov_carrier.
  - eapply cov_form; [eassumption|eassumption|reflexivity|now right|eassumption].
Qed.

(* Ambient terms and actual place variables do not use a companion lookup
   during transport through the band between a source and its recorded cut. *)
Definition plain_operation_object es (X : tm) : Prop :=
  over_ctx (total entry_size es) X \/ exists i, X = var i.

Lemma plain_operation_covariance es bz X :
  plain_operation_object es X -> cov es [] bz X -> cov es [] None X.
Proof.
  intros _. apply covariance_without_base.
Qed.

Local Lemma plain_recorded_operation_source es bz X r :
  recorded es X r -> cov es [] bz X ->
  (r <> None -> plain_operation_object es X) -> operation_source es X r.
Proof.
  intros record covariance plain.
  destruct r as [r|].
  - destruct (plain ltac:(discriminate)) as [[Y <-] | (i & ->)].
    + apply recorded_fixed_operation_source. exact (Logic.proj1 record).
    + inversion covariance; subst.
      * assert (ambient : over_ctx (total entry_size es) (var i)).
        { now apply (fixed_empty_hidden_over_ctx es bz). }
        destruct ambient as [Y equality].
        rewrite <- equality. apply recorded_fixed_operation_source. exact (Logic.proj1 record).
      * apply recorded_operation_source; [exact record|now apply cov_carrier|].
        now apply variable_place_recorded_motive_covariance.
  - destruct record as [Y <-]. apply omitted_operation_source.
Qed.

Theorem plain_field_placement_guards bz es A R :
  all_entries AnySignature [] [] bz (field A R :: es) ->
  Forall2 (fun X r => r <> None -> plain_operation_object es X) (fst (base_type A)) R ->
  plain_operation_object es (snd (base_type A)) ->
  Forall2 (operation_source es) (fst (base_type A)) R /\
  cov (dummies (total mor_size es) ++ es) [] None (wk (total mor_size es) (snd (base_type A))).
Proof.
  intros placed plain_inputs plain_target.
  inversion placed as [|? ? ? ? ? ? _ head]; subst.
  assert (records : Forall2 (recorded es) (fst (base_type A)) R) by now inversion head.
  assert (endpoints : between AnySignature [] [] bz es (fst (base_type A)) (snd (base_type A))) by now inversion head.
  assert (covariant : Forall (cov es [] bz) (fst (base_type A)) /\ cov es [] bz (snd (base_type A))).
  { inversion endpoints; try discriminate. now rewrite app_nil_r in *. }
  destruct covariant as [cov_inputs cov_target].
  split.
  - clear head endpoints plain_target placed cov_target.
    revert plain_inputs cov_inputs. induction records as [|X r Xs Rs record records IH]; intros plain_inputs cov_inputs.
    + constructor.
    + inversion plain_inputs; subst. inversion cov_inputs; subst.
      constructor; [eapply plain_recorded_operation_source; eassumption|now apply IH].
  - now apply covariance_after_morphism_dummies, (plain_operation_covariance es bz).
Qed.
