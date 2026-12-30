(* Assemble the checked cuts of an ordinary entry into its morphism telescope. *)
From Stdlib Require Import List Lia.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CheckedSignaturePrefixes ConeSubstitution FirstPartMorphismPrefix
  LiftComponentSubstitution MorphismPrefixFormation MorphismTelescopeFormation PlacesAmbientPlacement
  PlacesAmbientSyntax RuleWidths Substitution SignaturePlacedContextSubstitution SourceSubstitution
  StructureSourceSubstitution SubstitutionJudgment.
Import ListNotations.

Definition ordinary_cut_component_formation Σ d es e :=
  forall Γ σ τ h j,
    j < mor_size e ->
    any_signature (Sg d (e :: es)) ->
    Forall (derivable Σ) (sg_ok Γ (Sg d (e :: es))) ->
    derivable Σ (j_args Γ σ (sg_ctx (e :: es))) ->
    derivable Σ (j_args Γ τ (sg_ctx (e :: es))) ->
    let D := cut e j es in
    let s := skipn (entry_size e - j) σ in let t := skipn (entry_size e - j) τ in
    let ones := one_mor d D s in
    derivable Σ (j_args Γ h (mor_ctx (Sg d D) s t ones)) ->
    derivable Σ (j_ty Γ (comp_ty d es e j σ τ h ones)) /\
    derivable Σ (j_tm Γ (one_comp d es e j σ ones) (comp_ty d es e j σ σ ones ones)).

Theorem checked_ordinary_entry_from_cut_components Σ Γ d es e σ τ :
  definitions_ok Σ -> mor_size e <= 2 ->
  any_signature (Sg d (e :: es)) ->
  Forall (derivable Σ) (sg_ok Γ (Sg d (e :: es))) ->
  derivable Σ (j_args Γ σ (sg_ctx (e :: es))) ->
  derivable Σ (j_args Γ τ (sg_ctx (e :: es))) ->
  (forall k, ordinary_cut_component_formation Σ d
    (entries (wk_sg k (Sg d es)))
    (sub_entry (up_sub (total entry_size es) (shift_variables k)) e)) ->
  let P := Sg d (e :: es) in
  let s := skipn (entry_size e) σ in let t := skipn (entry_size e) τ in
  let tail_ones := one_mor d es s in let ones := one_mor d (e :: es) σ in
  derivable Σ (j_ctx (mor_ctx (Sg d es) s t tail_ones ++ Γ)) ->
  derivable Σ (j_args Γ tail_ones (mor_ctx (Sg d es) s s tail_ones)) ->
  derivable Σ (j_ctx (mor_ctx P σ τ ones ++ Γ)) /\
  derivable Σ (j_args Γ ones (mor_ctx P σ σ ones)).
Proof.
  intros checked bound any premises source target components P s t tail_ones ones formed point.
  destruct (any_signature_entries _ any) as [bz placed].
  destruct (CheckedSignaturePrefixes.checked_signature_scopes Σ Γ d _ checked any premises) as [scope display].
  apply (morphism_entry_prefix_formation Σ Γ AnySignature bz d es e σ τ placed scope display source formed point).
  - intros j inside current.
    set (i := total mor_size es + j).
    set (T := morphism_prefix P σ τ ones i).
    set (G := T ++ Γ).
    set (F := shift_variables i).
    set (W := wk_sg i P).
    set (prior := entries (wk_sg i (Sg d es))).
    set (next := sub_entry (up_sub (total entry_size es) F) e).
    set (u := map (wk i) σ). set (v := map (wk i) τ).
    assert (widthT : length T = i) by apply morphism_prefix_length.
    assert (widthσ : length σ = total entry_size (e :: es))
      by (rewrite <- sg_ctx_length; now apply (arguments_length Σ Γ)).
    assert (widthτ : length τ = total entry_size (e :: es))
      by (rewrite <- sg_ctx_length; now apply (arguments_length Σ Γ)).
    assert (within : i <= total mor_size (e :: es)) by (unfold i; cbn [total]; lia).
    assert (shapeW : W = Sg d (next :: prior)).
    {
      unfold W, P, next, prior, F. rewrite !ConeSubstitution.wk_sg_as_sub.
      reflexivity.
    }
    assert (layout : sg_ctx (entries W) = sub_ctx F (sg_ctx (e :: es))).
    {
      unfold W, P, F. rewrite CheckedSignaturePrefixes.weakened_entries_eq.
      exact (placed_signature_context_action _ d AnySignature [] [] bz _ placed [] _ eq_refl).
    }
    assert (width_old : total mor_size prior = total mor_size es).
    { exact (RuleWidths.wk_signature_mor_length i (Sg d es)). }
    assert (width_new : mor_size next = mor_size e) by apply sub_entry_mor_size.
    assert (anyW : any_signature W).
    { unfold W. rewrite ConeSubstitution.wk_sg_as_sub. now apply any_signature_ambient_substitution. }
    assert (premisesW : Forall (derivable Σ) (sg_ok G W)).
    {
      unfold G, W. rewrite <- widthT. exact (checked_signature_premises_weaken Σ Γ T AnySignature bz d _ checked current placed premises).
    }
    assert (srcW : derivable Σ (j_args G u (sg_ctx (entries W)))).
    {
      rewrite layout. pose proof (weaken_relative_arguments Σ Γ T σ _ checked current source) as image.
      now rewrite widthT in image.
    }
    assert (tgtW : derivable Σ (j_args G v (sg_ctx (entries W)))).
    {
      rewrite layout. pose proof (weaken_relative_arguments Σ Γ T τ _ checked current target) as image.
      now rewrite widthT in image.
    }
    pose proof (generic_morphism_prefix_arguments Σ Γ AnySignature bz d (e :: es) σ τ i
      checked placed scope display widthσ widthτ within current) as morphismW.
    cbv zeta in morphismW.
    fold P W T G u v in morphismW.
    rewrite shapeW in anyW, premisesW, srcW, tgtW, morphismW.
    change (derivable Σ (j_args G (vs 0 i)
      (morphism_prefix (Sg d (next :: prior)) u v (one_mor d (next :: prior) u) i))) in morphismW.
    assert (indexW : j < mor_size next) by now rewrite width_new.
    assert (boundW : mor_size next <= 2) by now rewrite width_new.
    pose proof (ordinary_cut_morphism_context d prior next u v (one_mor d (next :: prior) u) j
      boundW indexW) as cutW.
    rewrite width_old in cutW. fold i in cutW.
    rewrite entry_identity_prefix_is_suffix, ordinary_cut_identity in cutW by lia.
    rewrite cutW in morphismW.
    pose proof (Logic.proj1 (components i G u v (vs 0 i) j indexW anyW premisesW srcW tgtW morphismW)) as formedW.
    fold prior next in formedW.
    change (derivable Σ (j_ty G (mor_ty d (entries W) i u v (vs 0 i) (map (wk i) ones)))).
    assert (onesW : one_mor d (entries W) u = map (wk i) ones).
    { exact (weakened_morphism_identity_at_placement (length Γ) d (e :: es) i σ placed scope display widthσ). }
    rewrite <- onesW, shapeW. change (entries (Sg d (next :: prior))) with (next :: prior).
    replace i with (total mor_size prior + j) at 1 by now rewrite width_old.
    rewrite mor_type_at_entry_component, entry_identity_prefix_is_suffix, ordinary_cut_identity by lia.
    exact formedW.
  - intros j inside prefix typed.
    pose proof (ordinary_cut_morphism_context d es e σ σ ones j bound inside) as context.
    unfold ones in context.
    rewrite entry_identity_prefix_is_suffix, ordinary_cut_identity in context by lia.
    rewrite context in typed. unfold prefix in typed |- *.
    rewrite ordinary_cut_identity in typed |- * by lia.
    pose proof (components 0) as component.
    rewrite StructureSourceSubstitution.wk_sg_zero in component.
    change (ordinary_cut_component_formation Σ d es (sub_entry (up_sub (total entry_size es) (shift_variables 0)) e)) in component.
    assert (unchanged : sub_entry (up_sub (total entry_size es) (shift_variables 0)) e = e).
    {
      destruct Substitution.traverse_identity as (_ & _ & _ & _ & ident & _).
      apply ident. intro i.
      change (up_sub (total entry_size es) (fun i => var (0 + i)) i = var i).
      exact (Substitution.up_sub_identity var (fun _ => eq_refl) (total entry_size es) i).
    }
    rewrite unchanged in component.
    exact (Logic.proj2 (component Γ σ σ _ j inside any premises source source typed)).
Qed.
