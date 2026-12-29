(* Projection typing for cells between families in a last slice. *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Rules.
From CaTTExp.Facts Require Import CarrierProjectionStep MorphismAtomScope PartSourceArity Presupposition RenamingSyntax SignaturePartsSubstitution
  SignatureProjectionTyping SourceMap SourceSubstitution TermFormation TypedRenaming TypedSliceProjectionSources
  WeakeningReflection.
Import ListNotations.

Local Definition map_output A Z : Prop :=
  exists Xs, base_of (view A) = Some (Xs, Z).

Local Lemma formed_map_output Σ Γ A Z :
  map_output A Z -> derivable Σ (j_ty Γ A) -> derivable Σ (j_tm Γ Z star).
Proof.
  intros [Xs based] formed.
  assert (shape : of_maps A /\ base_type A = (Xs, Z)).
  { clear formed. induction A; cbn [view base_of of_maps base_type] in *;
      [discriminate|now injection based as <- <-|now apply IHA]. }
  destruct shape as [maps shape].
  pose proof (displayed_map_objects_typed _ _ _ maps formed) as objects.
  rewrite shape in objects. exact (Forall_inv objects).
Qed.

Local Lemma star_boundary_output T S_ bs Z :
  map_output S_ (wk 1 Z) -> map_output (snd (star_boundary_types T S_ bs)) (wk 1 Z).
Proof.
  revert bs T S_. fix recur 1.
  intros [|a [|b bs]] T S_ Z_scope; [exact Z_scope|exact Z_scope|].
  cbn [star_boundary_types].
  apply recur.
  destruct Z_scope as [Xs based].
  unfold map_output, eq_snd_over, eq_snd.
  rewrite eqT_base, substituted_hom_base.
  cbn [wk_pair pS]. unfold wk_ty.
  rewrite renamed_hom_base, based.
  set (f := at_ [wk 1 (fst b)]).
  cbn [option_map].
  assert (output : sub f (ren (wk_in 1 1) (wk 1 Z)) = wk 1 Z).
  { unfold wk_in. rewrite ren_tm_wk.
    exact (SourceSubstitution.subst_args_cancel_wk [wk 1 (fst b)] (wk 1 Z)). }
  change (exists Ts, Some (map (sub f) (map (ren (wk_in 1 1)) Xs),
    sub f (ren (wk_in 1 1) (wk 1 Z))) = Some (Ts, wk 1 Z)).
  rewrite output. eexists. reflexivity.
Qed.

Local Lemma star_cell_comparison_parts tail k F G r bs :
  part_ty tail (star_cell k F G r bs) 1 = snd (star_types F G bs) /\
  part_ty tail (star_cell k F G r bs) 0 = fst (star_types F G bs).
Proof.
  cbn [part_ty]. destruct (star_types F G bs), (star_ends F G). split; reflexivity.
Qed.

Local Lemma typed_last_cone_apex Σ Γ vis hid Z es k F G r bs :
  definitions_ok Σ ->
  entry_ok LastOnly vis hid (Some Z) es (star_cell k F G r bs) ->
  derivable Σ (j_ctx (sg_ctx (star_cell k F G r bs :: es ++ vis) ++ Γ)) ->
  derivable Σ (j_tm (sg_ctx (es ++ vis) ++ Γ) (val_source F) star).
Proof.
  intros checked placed formed.
  assert (fits : star_term (es ++ vis) hid (Some Z) F /\
    star_term (es ++ vis) hid (Some Z) G /\ val_source F = val_source G)
    by now inversion placed.
  destruct fits as (F_ok & G_ok & shared).
  set (A := fst (star_types F G bs)).
  set (B := snd (star_types F G bs)).
  set (Δ := sg_ctx (es ++ vis) ++ Γ).
  assert (B_formed : derivable Σ (j_ty (A :: Δ) B)).
  { apply TypedRenaming.context_head.
    assert (later : entry_size (star_cell k F G r bs) = 2 \/
      entry_size (star_cell k F G r bs) = 4) by (destruct k, bs; cbn [entry_size]; auto).
    change (derivable Σ (j_ctx
      ((map (part_ty (es ++ vis) (star_cell k F G r bs))
        (rev (seq 0 (entry_size (star_cell k F G r bs)))) ++ sg_ctx (es ++ vis)) ++ Γ))) in formed.
    rewrite <- app_assoc in formed. fold Δ in formed.
    destruct (star_cell_comparison_parts (es ++ vis) k F G r bs) as [second first].
    destruct later as [two|four].
    - rewrite two in formed. cbn [seq rev map app] in formed.
      rewrite second, first in formed. exact formed.
    - rewrite four in formed. cbn [seq rev map app] in formed.
      pose proof (context_suffix Σ [_; _] _ formed) as comparisons.
      cbn [app] in comparisons. rewrite second, first in comparisons. exact comparisons. }
  assert (B_output : map_output B (wk 1 (val_source F))).
  { unfold B, star_types.
    destruct (star_ends F G) as [W V] eqn:ends.
    apply star_boundary_output. unfold map_output. rewrite eqT_base.
    destruct (SignaturePartsSubstitution.star_ends_placed _ _ _ _ _ _ _ F_ok G_ok ends)
      as [W_ok _].
    pose proof (star_term_weakened_projections _ _ _ _ W_ok 1) as (_ & _ & weaken_source).
    assert (source_W : val_source W = val_source F).
    { unfold star_ends in ends. destruct (star_sign F G); inversion ends; subst; auto. }
    eexists. cbn [view base_of]. now rewrite weaken_source, source_W. }
  exact (strengthen_weakened_term Σ [A] Δ (val_source F) star checked
    (formed_map_output Σ (A :: Δ) B (wk 1 (val_source F)) B_output B_formed)).
Qed.

(* A cone only uses its source projection as a side condition. The typed
   over-cell still exposes the apex independently of that projection. *)
Theorem last_cone_has_typed_slice_projection Σ Γ vis hid Z es k F G r bs q :
  let B := core_at (es ++ vis) Z in
  let Δ := sg_ctx (es ++ vis) ++ Γ in
  definitions_ok Σ ->
  entry_ok LastOnly vis hid (Some Z) es (star_cell k F G r bs) ->
  lies_over hid Z (es ++ vis) (val_source F) q ->
  derivable Σ (j_ctx (sg_ctx (star_cell k F G r bs :: es ++ vis) ++ Γ)) ->
  derivable Σ (j_tm Δ B star) ->
  exists p, lies_over hid Z (es ++ vis) (val_source F) p /\
    derivable Σ (j_tm Δ p (maps [val_source F] B)).
Proof.
  intros B Δ checked placed over formed base.
  assert (local_source : from_carrier vis hid (Some Z) es (val_source F)).
  { inversion placed; subst.
    match goal with
    | last : LastOnly = LastOnly -> from_carrier _ _ _ _ _ |- _ => exact (last eq_refl)
    end. }
  exact (from_carrier_has_typed_slice_projection Σ Γ vis hid Z es (val_source F) q
    local_source over (typed_last_cone_apex Σ Γ vis hid Z es k F G r bs checked placed formed) base).
Qed.

(* A carrier's companion also supplies formation of the core in its slice. *)
Theorem sliced_core_typed Σ Γ hid Z vis es i :
  definitions_ok Σ ->
  sliced hid Z vis es ->
  carrier_at es i ->
  derivable Σ (j_ctx (sg_ctx (es ++ vis) ++ Γ)) ->
  derivable Σ (j_tm (sg_ctx (es ++ vis) ++ Γ) (core_at (es ++ vis) Z) star).
Proof.
  intros checked slice carrier formed.
  apply SourceMap.is_carrier_iff in carrier.
  destruct (CarrierProjectionStep.sliced_carrier_declaration hid Z vis es slice i carrier)
    as (j & A & -> & found & declared).
  set (Δ := sg_ctx (es ++ vis) ++ Γ).
  assert (binding : nth_error Δ j = Some A).
  { unfold Δ. rewrite nth_error_app1; [exact found|].
    apply nth_error_Some. now rewrite found. }
  assert (formed_map : derivable Σ (j_ty Δ (maps [var (S j)] (core_at (es ++ vis) Z)))).
  { rewrite <- declared.
    apply (TermFormation.variable_rule_formation Σ Δ j _ [j_ctx Δ]); [exact checked| |].
    - cbn [rule_tm]. now rewrite binding.
    - now constructor. }
  eapply formed_map_output; [|exact formed_map]. now exists [var (S j)].
Qed.

Local Lemma source_has_local_carrier vis hid bz es S_ :
  from_carrier vis hid bz es S_ -> exists i, carrier_at es i.
Proof. destruct 1; now exists i. Qed.

Theorem sliced_last_field_projection Σ Γ vis hid Z es A r q :
  let B := core_at (es ++ vis) Z in
  let Δ := sg_ctx (es ++ vis) ++ Γ in
  definitions_ok Σ ->
  sliced hid Z vis es ->
  entry_ok LastOnly vis hid (Some Z) es (field A r) ->
  list_over hid Z (es ++ vis) (fst (base_type A)) q ->
  derivable Σ (j_ctx (sg_ctx (field A r :: es ++ vis) ++ Γ)) ->
  exists p, list_over hid Z (es ++ vis) (fst (base_type A)) p /\
    derivable Σ (j_tm Δ p (maps (fst (base_type A)) B)).
Proof.
  intros B Δ checked slice placed over formed.
  destruct (last_field_has_carrier_source _ _ _ _ _ _ placed) as (S_ & _ & source).
  destruct (source_has_local_carrier _ _ _ _ _ source) as [i carrier].
  pose proof (context_suffix Σ [A] Δ formed) as prefix_formed.
  exact (last_field_has_typed_slice_projection Σ Γ vis hid Z es A r q checked placed over formed
    (sliced_core_typed Σ Γ hid Z vis es i checked slice carrier prefix_formed)).
Qed.

Theorem sliced_last_cone_projection Σ Γ vis hid Z es k F G r bs q :
  let B := core_at (es ++ vis) Z in
  let Δ := sg_ctx (es ++ vis) ++ Γ in
  definitions_ok Σ ->
  sliced hid Z vis es ->
  entry_ok LastOnly vis hid (Some Z) es (star_cell k F G r bs) ->
  lies_over hid Z (es ++ vis) (val_source F) q ->
  derivable Σ (j_ctx (sg_ctx (star_cell k F G r bs :: es ++ vis) ++ Γ)) ->
  exists p, lies_over hid Z (es ++ vis) (val_source F) p /\
    derivable Σ (j_tm Δ p (maps [val_source F] B)).
Proof.
  intros B Δ checked slice placed over formed.
  assert (local : from_carrier vis hid (Some Z) es (val_source F)).
  { inversion placed; subst.
    match goal with
    | last : LastOnly = LastOnly -> from_carrier _ _ _ _ _ |- _ => exact (last eq_refl)
    end. }
  destruct (source_has_local_carrier _ _ _ _ _ local) as [i carrier].
  set (new_types := map (part_ty (es ++ vis) (star_cell k F G r bs))
    (rev (seq 0 (entry_size (star_cell k F G r bs))))).
  assert (prefix_formed : derivable Σ (j_ctx Δ)).
  { apply (context_suffix Σ new_types). unfold Δ. rewrite app_assoc. exact formed. }
  exact (last_cone_has_typed_slice_projection Σ Γ vis hid Z es k F G r bs q
    checked placed over formed (sliced_core_typed Σ Γ hid Z vis es i checked slice carrier prefix_formed)).
Qed.
