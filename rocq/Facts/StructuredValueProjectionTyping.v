(* The projection of a structured value is the second generator of its
   checked signature over Core. *)
From Stdlib Require Import List Lia.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import LastCommaCovariance MorphismPrefixFormation PlacesAmbientSyntax
  Presupposition RuleWidths SignatureProjectionTyping SourceSubstitution TypedRenaming
  TypedLastStarCovariance TypedSliceProjectionSources WeakeningReflection.
Import ListNotations.

Local Lemma core_signature_oldest_declarations Z es :
  over_core Z es ->
  exists later e, es = later ++ [e; carrier] /\ entry_size e = 1 /\
    part_ty [carrier] e 0 = maps [var 0] (wk 1 (core Z)).
Proof.
  unfold over_core.
  destruct (rev es) as [|first [|second rest]] eqn:oldest; [contradiction|now destruct first|].
  destruct first; try contradiction.
  assert (shape : es = rev rest ++ [second; carrier]).
  { rewrite <- (rev_involutive es), oldest. cbn [rev]. now rewrite <- app_assoc. }
  destruct second; try contradiction; intro companion. all: eexists; eexists; split; [exact shape|].
  all: split; [reflexivity|cbn [part_ty]; now rewrite companion].
Qed.

Theorem structured_value_projection_typed Σ Γ Z P :
  definitions_ok Σ -> over_core Z (entries P) ->
  derivable Σ (j_tm Γ (val_total (structure Z P)) star) ->
  derivable Σ (j_tm Γ (val_source (structure Z P)) star) /\
  derivable Σ (j_tm Γ (val_map (structure Z P))
    (maps [val_total (structure Z P)] (val_source (structure Z P)))).
Proof.
  intros checked core_shape object.
  rewrite structure_source_is_core by exact core_shape.
  destruct P as [d es].
  destruct (core_signature_oldest_declarations Z es core_shape)
    as (later & companion & -> & entry_width & declaration).
  set (P := Sg d (later ++ [companion; carrier])) in *.
  pose proof (signature_context_suffix later [companion; carrier]) as suffix.
  change (skipn (total entry_size later) (sg_ctx (entries P)) = sg_ctx [companion; carrier]) in suffix.
  assert (tail_context : sg_ctx [companion; carrier] = [maps [var 0] (wk 1 (core Z)); star]).
  { cbn [sg_ctx]. rewrite entry_width. change ([part_ty [carrier] companion 0; star] = [maps [var 0] (wk 1 (core Z)); star]). now rewrite declaration. }
  pose proof (generated_object_signature_premises Σ Γ P 0 star object) as [_ signature].
  pose proof (Forall_inv signature) as formed.
  change (derivable Σ (j_ctx (sg_ctx (entries P) ++ Γ))) in formed.
  split.
  - pose proof (TypedLastStarCovariance.formed_context_skip Σ Γ (sg_ctx (entries P)) (total entry_size later) formed) as tail_formed.
    rewrite suffix, tail_context in tail_formed.
    apply TypedRenaming.context_head in tail_formed.
    pose proof (displayed_map_target_typed Σ (star :: Γ) (maps [var 0] (wk 1 (core Z)))
      (wk 1 (core Z)) ltac:(now exists [var 0]) tail_formed) as core_wk.
    exact (strengthen_weakened_term Σ [star] Γ (core Z) star checked core_wk).
  - change (derivable Σ (j_tm Γ (gen P 1) (maps [gen P 0] (core Z)))).
    assert (width : sg_size P = total entry_size later + 2).
    {
      unfold sg_size, P. cbn [entries]. rewrite total_entry_size_app.
      cbn [total]. rewrite entry_width. reflexivity.
    }
    apply (TypedSliceProjectionSources.typed_generator_from_typed_object Σ Γ P 1);
      [exact object|lia|].
    replace (sg_size P - 1 - 1) with (total entry_size later + 0) by lia.
    rewrite <- nth_skipn, suffix, tail_context.
    change (maps [gen P 0] ((wk 1 (core Z))[! [gen P 0]]) = maps [gen P 0] (core Z)).
    exact (f_equal (maps [gen P 0]) (SourceSubstitution.subst_args_cancel_wk [gen P 0] (core Z))).
Qed.
