(* Checked signature prefixes and numbered morphism types. *)
From Stdlib Require Import Arith.Wf_nat List Lia.
From CaTTExp.Kernel Require Import Judgments Scope.
From CaTTExp.Facts Require Import CompleteSubstitution ConeSubstitution JudgmentPresentations
  MorphismContextSubstitution MorphismPrefixFormation MorphismTelescopeFormation OrdinaryMorphismFormation
  PlacesAmbientFrame PlacesAmbientPlacement PlacesAmbientSyntax Presupposition RenamingInduction RenamingSound
  ResidualFormation RuleScope RuleWidths ScopePremises ScopeTraversal SignatureInversePremises SignaturePlacedContextSubstitution SignaturePremiseRenaming
  SignatureScope SourceSubstitution StructureSourceSubstitution Substitution SubstitutionJudgment TypedRenaming TypingScope.
Import ListNotations.

Local Lemma over_core_cons_tail Z e es :
  over_core Z (e :: es) -> es = [] \/ es = [carrier] \/ over_core Z es.
Proof.
  unfold over_core. cbn [rev].
  destruct (rev es) as [|first [|next older]] eqn:found.
  - left. apply (f_equal (@rev entry)) in found. now rewrite rev_involutive in found.
  - cbn [app]. intro over. destruct first; try contradiction.
    right. left. apply (f_equal (@rev entry)) in found. now rewrite rev_involutive in found.
  - cbn [app]. intros over. right. right. now destruct first, next.
Qed.

Lemma any_signature_tail d e es : any_signature (Sg d (e :: es)) -> any_signature (Sg d es).
Proof.
  intros [placement full]. split.
  - destruct placement as [ordinary|[Z [slice over]]].
    + left. now inversion ordinary.
    + destruct (over_core_cons_tail Z e es over) as [-> | [-> | core_tail]].
      * left. constructor.
      * left. repeat constructor.
      * right. exists Z. split; [now inversion slice|exact core_tail].
  - destruct es as [|e' es]; [exact I|exact (Forall_inv_tail full)].
Qed.

Lemma checked_signature_premises_tail Σ Γ d e es :
  Forall (derivable Σ) (sg_ok Γ (Sg d (e :: es))) ->
  Forall (derivable Σ) (sg_ok Γ (Sg d es)).
Proof.
  intro typed. apply Forall_cons_iff in typed as [formed extras]. constructor.
  - cbn [entries sg_ctx] in formed.
    rewrite <- app_assoc in formed. now apply context_suffix in formed.
  - cbn [entries entry_premises] in extras.
    apply Forall_app in extras as [_ extras]. now apply Forall_app in extras as [_ extras].
Qed.

Lemma checked_signature_premises_weaken Σ Γ F m bz d es :
  definitions_ok Σ -> derivable Σ (j_ctx (F ++ Γ)) ->
  all_entries m [] [] bz es ->
  Forall (derivable Σ) (sg_ok Γ (Sg d es)) ->
  Forall (derivable Σ) (sg_ok (F ++ Γ) (wk_sg (length F) (Sg d es))).
Proof.
  intros checked context placed premises.
  set (ρ := Nat.add (length F)).
  set (f := fun i => var (up_ren 0 ρ i)).
  assert (images : Forall (renaming_preserves_at Σ) (sg_ok Γ (Sg d es))).
  { eapply Forall_impl; [|exact premises]. apply derivable_renaming_aligned, checked. }
  pose proof (rename_signature_ok Σ Γ Γ (F ++ Γ) [] ρ d es eq_refl
    (typed_renaming_weaken Σ Γ F context)
    (placed_signature_context_action f d m [] [] bz es placed)
    (signature_entry_action_from_checked_entries f d m [] [] bz es placed) images) as renaming.
  change (Forall (derivable Σ) (sg_ok (F ++ Γ) (sub_sg f (Sg d es)))) in renaming.
  rewrite ConeSubstitution.wk_sg_as_sub.
  assert (agree : forall i, f i = shift_variables (length F) i).
  { intro i. unfold f, shift_variables, ρ. f_equal. exact (shift_lookup 0 (Nat.add (length F)) i). }
  now rewrite (CompleteSubstitution.sub_signature_ext _ _ _ agree) in renaming.
Qed.

Local Lemma weakened_entries_eq d es k :
  entries (wk_sg k (Sg d es)) = substitute_entries (shift_variables k) es.
Proof. now rewrite ConeSubstitution.wk_sg_as_sub, substitute_entries_direction. Qed.

Definition checked_signature_morphism_formation Σ d es : Prop :=
  forall Γ (σ τ : list tm),
    any_signature (Sg d es) -> Forall (derivable Σ) (sg_ok Γ (Sg d es)) ->
    derivable Σ (j_args Γ σ (sg_ctx es)) -> derivable Σ (j_args Γ τ (sg_ctx es)) ->
    let P := Sg d es in let ones := one_mor d es σ in
    derivable Σ (j_ctx (mor_ctx P σ τ ones ++ Γ)) /\
    derivable Σ (j_args Γ ones (mor_ctx P σ σ ones)).

Lemma morphism_frame_from_checked_tail Σ Γ d es σ :
  definitions_ok Σ -> any_signature (Sg d es) ->
  Forall (derivable Σ) (sg_ok Γ (Sg d es)) ->
  derivable Σ (j_args Γ σ (sg_ctx es)) ->
  checked_signature_morphism_formation Σ d (entries (wk_sg (total entry_size es) (Sg d es))) ->
  derivable Σ (j_ctx (morphism_frame (Sg d es) σ ++ Γ)).
Proof.
  intros checked any premises source shorter.
  pose proof (Forall_inv premises) as formed.
  destruct (any_signature_entries _ any) as [bz placed].
  assert (scopes : Forall full_premise_scope (sg_ok Γ (Sg d es))).
  { eapply Forall_impl; [|exact premises].
    now apply RuleScope.derivable_full_scope, checked_registry_term_results. }
  pose proof (any_signature_scoped Γ _ any scopes) as signature.
  pose proof (checked_context_scope Σ checked _ formed) as whole.
  apply scoped_ctx_app in whole as [display _]. rewrite Nat.add_0_r in display.
  pose proof (arguments_length _ _ _ _ source) as width. rewrite sg_ctx_length in width.
  set (n := total entry_size es). set (P := Sg d es). set (W := wk_sg n P).
  set (Δ := sg_ctx es ++ Γ).
  assert (shape : sg_ctx (entries W) = sub_ctx (shift_variables n) (sg_ctx es)).
  {
    unfold W, P. rewrite weakened_entries_eq.
    exact (placed_signature_context_action (shift_variables n) d AnySignature [] [] bz es placed [] es eq_refl).
  }
  assert (typedW : Forall (derivable Σ) (sg_ok Δ W)).
  { unfold Δ, W, P, n. rewrite <- sg_ctx_length.
    now apply (checked_signature_premises_weaken Σ Γ (sg_ctx es) AnySignature bz). }
  assert (anyW : any_signature W).
  { unfold W. rewrite ConeSubstitution.wk_sg_as_sub. now apply any_signature_ambient_substitution. }
  assert (sourceW : derivable Σ (j_args Δ (map (wk n) σ) (sg_ctx (entries W)))).
  {
    rewrite shape. unfold n, Δ. rewrite <- sg_ctx_length.
    now apply weaken_relative_arguments.
  }
  assert (targetW : derivable Σ (j_args Δ (vs 0 n) (sg_ctx (entries W)))).
  {
    rewrite shape. unfold n, Δ. rewrite <- sg_ctx_length.
    exact (variables_of_weakened_telescope Σ Γ (sg_ctx es) [] formed).
  }
  specialize (shorter Δ _ _ anyW typedW sourceW targetW) as [context _].
  change (derivable Σ (j_ctx (mor_ctx (wk_sg n (Sg d es)) (map (wk n) σ) (vs 0 n)
    (one_mor d (entries (wk_sg n (Sg d es))) (map (wk n) σ)) ++ Δ))) in context.
  rewrite (weakened_morphism_identity_at_placement (length Γ) d es n σ
    (m := AnySignature) (bz := bz) placed signature display width) in context.
  unfold morphism_frame. rewrite <- app_assoc. exact context.
Qed.

Local Lemma checked_signature_scopes Σ Γ d es :
  definitions_ok Σ -> any_signature (Sg d es) ->
  Forall (derivable Σ) (sg_ok Γ (Sg d es)) ->
  scoped_sg (length Γ) (Sg d es) /\ scoped_ctx (length Γ) (sg_ctx es).
Proof.
  intros checked any premises.
  assert (scopes : Forall full_premise_scope (sg_ok Γ (Sg d es))).
  { eapply Forall_impl; [|exact premises].
    now apply RuleScope.derivable_full_scope, checked_registry_term_results. }
  split; [exact (any_signature_scoped Γ _ any scopes)|].
  pose proof (checked_context_scope Σ checked _ (Forall_inv premises)) as whole.
  apply scoped_ctx_app in whole as [display _]. now rewrite Nat.add_0_r in display.
Qed.

Lemma checked_single_slot_numbered_type Σ Γ d e es σ τ x y :
  entry_size e = 1 -> definitions_ok Σ -> any_signature (Sg d (e :: es)) ->
  Forall (derivable Σ) (sg_ok Γ (Sg d (e :: es))) ->
  derivable Σ (j_args Γ (x :: σ) (sg_ctx (e :: es))) ->
  derivable Σ (j_args Γ (y :: τ) (sg_ctx (e :: es))) ->
  (forall k a, checked_signature_morphism_formation Σ d
    (entries (wk_sg a (wk_sg k (Sg d es))))) ->
  (forall k G source target h x y,
    let E := entries (wk_sg k (Sg d es)) in
    let e' := sub_entry (up_sub (total entry_size es) (shift_variables k)) e in
    let ones := one_mor d E source in
    any_signature (Sg d (e' :: E)) ->
    Forall (derivable Σ) (sg_ok G (Sg d (e' :: E))) ->
    derivable Σ (j_args G (x :: source) (sg_ctx (e' :: E))) ->
    derivable Σ (j_args G (y :: target) (sg_ctx (e' :: E))) ->
    derivable Σ (j_ctx (morphism_frame (Sg d E) source ++ G)) ->
    derivable Σ (j_args G h (mor_ctx (Sg d E) source target ones)) ->
    derivable Σ (j_args G ones (mor_ctx (Sg d E) source source ones)) ->
    derivable Σ (j_ty G (comp_ty d E e' 0 (x :: source) (y :: target) h ones))) ->
  let P := Sg d (e :: es) in
  let i := total mor_size es in let ones := one_mor d (e :: es) (x :: σ) in
  let T := morphism_prefix P (x :: σ) (y :: τ) ones i in
  derivable Σ (j_ctx (T ++ Γ)) ->
  derivable Σ (j_ty (T ++ Γ) (numbered_morphism_type P (x :: σ) (y :: τ) ones i)).
Proof.
  intros entry_width checked any premises src tgt shorter new_component P i ones T formed.
  destruct (any_signature_entries _ any) as [bz placed].
  destruct (checked_signature_scopes Σ Γ d _ checked any premises) as [scope display].
  pose proof (arguments_length _ _ _ _ src) as widthσ. rewrite sg_ctx_length in widthσ.
  pose proof (arguments_length _ _ _ _ tgt) as widthτ. rewrite sg_ctx_length in widthτ.
  assert (inside : i <= total mor_size (e :: es)) by (unfold i; cbn [total mor_size]; lia).
  set (W := wk_sg i P).
  set (earlier := entries (wk_sg i (Sg d es))).
  set (e' := sub_entry (up_sub (total entry_size es) (shift_variables i)) e).
  set (source := map (wk i) σ). set (target := map (wk i) τ).
  set (G := T ++ Γ).
  assert (widthT : length T = i) by apply morphism_prefix_length.
  assert (weak_entries : entries W = e' :: earlier).
  {
    unfold W, P, e', earlier. rewrite !weakened_entries_eq.
    rewrite substitute_entries_cons. reflexivity.
  }
  assert (weak_width : total mor_size earlier = i).
  { exact (RuleWidths.wk_signature_mor_length i (Sg d es)). }
  assert (weak_entry_width : entry_size e' = 1).
  { unfold e', sub_entry. rewrite entry_size_tr. exact entry_width. }
  assert (weak_any : any_signature W).
  { unfold W. rewrite ConeSubstitution.wk_sg_as_sub. now apply any_signature_ambient_substitution. }
  assert (weak_premises : Forall (derivable Σ) (sg_ok G W)).
  {
    unfold W, G. rewrite <- widthT. eapply checked_signature_premises_weaken;
      [exact checked|exact formed|exact placed|exact premises].
  }
  assert (shape : sg_ctx (entries W) = sub_ctx (shift_variables i) (sg_ctx (e :: es))).
  {
    unfold W, P. rewrite weakened_entries_eq.
    exact (placed_signature_context_action (shift_variables i) d AnySignature [] [] bz _ placed [] _ eq_refl).
  }
  assert (weak_src : derivable Σ (j_args G (wk i x :: source) (sg_ctx (entries W)))).
  {
    rewrite shape. pose proof (weaken_relative_arguments Σ Γ T (x :: σ) _ checked formed src) as image.
    now rewrite widthT in image.
  }
  assert (weak_tgt : derivable Σ (j_args G (wk i y :: target) (sg_ctx (entries W)))).
  {
    rewrite shape. pose proof (weaken_relative_arguments Σ Γ T (y :: τ) _ checked formed tgt) as image.
    now rewrite widthT in image.
  }
  pose proof (generic_morphism_prefix_arguments Σ Γ AnySignature bz d (e :: es)
    (x :: σ) (y :: τ) i checked placed scope display widthσ widthτ inside formed) as h.
  change (derivable Σ (j_args G (vs 0 i)
    (morphism_prefix W (wk i x :: source) (wk i y :: target)
      (one_mor d (entries W) (wk i x :: source)) i))) in h.
  assert (direction : W = Sg d (e' :: earlier)).
  { change (Sg d (entries W) = Sg d (e' :: earlier)). now rewrite weak_entries. }
  rewrite direction in weak_any, weak_premises, weak_src, weak_tgt, h.
  pose proof (any_signature_tail _ _ _ weak_any) as prefixW.
  pose proof (checked_signature_premises_tail _ _ _ _ _ weak_premises) as premisesW.
  assert (split_ctx : sg_ctx (e' :: earlier) = part_ty earlier e' 0 :: sg_ctx earlier).
  { cbn [sg_ctx]. now rewrite weak_entry_width. }
  pose proof weak_src as source_full. pose proof weak_tgt as target_full.
  change (derivable Σ (j_args G (wk i x :: source) (sg_ctx (e' :: earlier)))) in weak_src.
  change (derivable Σ (j_args G (wk i y :: target) (sg_ctx (e' :: earlier)))) in weak_tgt.
  rewrite split_ctx in weak_src, weak_tgt.
  apply arguments_ext_iff in weak_src as [sourceW _]. apply arguments_ext_iff in weak_tgt as [targetW _].
  assert (framesW : checked_signature_morphism_formation Σ d
    (entries (wk_sg (total entry_size earlier) (Sg d earlier)))) by apply shorter.
  pose proof (morphism_frame_from_checked_tail Σ G d earlier source checked prefixW
    premisesW sourceW framesW) as frameW.
  pose proof (shorter i 0) as identityW.
  rewrite StructureSourceSubstitution.wk_sg_zero in identityW. fold earlier in identityW.
  specialize (identityW G source source prefixW premisesW sourceW sourceW) as [_ identityW].
  assert (morphismW : derivable Σ (j_args G (vs 0 i)
    (mor_ctx (Sg d earlier) source target (one_mor d earlier source)))).
  {
    pose proof (morphism_context_at_entry_prefix d earlier e'
      (wk i x :: source) (wk i y :: target) (one_mor d (e' :: earlier) (wk i x :: source))) as cut.
    rewrite weak_width, entry_identity_suffix, weak_entry_width in cut.
    change (derivable Σ (j_args G (vs 0 i)
      (morphism_prefix (Sg d (e' :: earlier)) (wk i x :: source)
        (wk i y :: target) (one_mor d (e' :: earlier) (wk i x :: source)) i))) in h.
    now rewrite cut in h.
  }
  pose proof (new_component i G source target (vs 0 i) (wk i x) (wk i y)
    weak_any weak_premises source_full target_full frameW morphismW identityW) as head.
  fold earlier e' in head.
  change (derivable Σ (j_ty G
    (mor_ty d (entries W) i (wk i x :: source) (wk i y :: target) (vs 0 i) (map (wk i) ones)))).
  rewrite weak_entries.
  pose proof (weakened_morphism_identity_at_placement (length Γ) d (e :: es) i
    (x :: σ) (m := AnySignature) (bz := bz) placed scope display widthσ) as image.
  fold P W ones in image. rewrite weak_entries in image.
  rewrite <- image. unfold source at 1. cbn [map].
  replace i with (total mor_size earlier + 0) at 1 by now rewrite weak_width, Nat.add_0_r.
  rewrite mor_type_at_entry_component, Nat.sub_0_r, entry_identity_suffix, weak_entry_width.
  exact head.
Qed.


Theorem morphism_contraction_formation_from_checked_prefixes Σ Γ d es σ T δ :
  definitions_ok Σ ->
  (any_signature (Sg d es) -> checked_signature_morphism_formation Σ d es /\
    checked_signature_morphism_formation Σ d (entries (wk_sg (total entry_size es) (Sg d es)))) ->
  telescope_contracts Σ Γ (eMor (Sg d es) σ) T δ ->
  derivable Σ (j_ctx (T ++ Γ)) /\ derivable Σ (j_args Γ δ T).
Proof.
  intros checked forms contract.
  apply telescope_contracts_iff in contract as (K & computed & -> & -> & premises).
  cbn [contracts_to entries] in computed.
  destruct (subst_ok Γ σ (sg_ctx es)) as [ps|] eqn:flat; [|discriminate].
  injection computed as <-.
  change (Forall (derivable Σ) (j_side (s_any (Sg d es)) :: sg_ok Γ (Sg d es) ++ ps)) in premises.
  apply Forall_cons_iff in premises as [placement rest].
  apply Forall_app in rest as [premises args].
  pose proof (derivable_side_holds Σ _ placement) as any.
  change (any_signature (Sg d es)) in any.
  destruct (forms any) as [original weakened].
  assert (source : derivable Σ (j_args Γ σ (sg_ctx es))) by (apply arguments_premises_iff; now exists ps).
  change (derivable Σ (j_ctx (morphism_frame (Sg d es) σ ++ Γ)) /\
    derivable Σ (j_args Γ (morphism_point (Sg d es) σ) (morphism_frame (Sg d es) σ))).
  split.
  - now apply morphism_frame_from_checked_tail.
  - destruct (any_signature_entries _ any) as [bz placed].
    destruct (checked_signature_scopes Σ Γ d es checked any premises) as [scope display].
    unfold morphism_point.
    apply (morphism_frame_arguments_at_placement Σ Γ d es σ σ (one_mor d es σ) (m := AnySignature) (bz := bz));
      try assumption.
    exact (Logic.proj2 (original Γ σ σ any premises source source)).
Qed.
