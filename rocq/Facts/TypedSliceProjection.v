(* Typing and relative placement evidence for the actual terms displayed by a
   slice, before and after an ambient substitution. *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import PlacesAmbientConeProjection
  PlacesAmbientFrame PlacesAmbientProjectionLeaves PlacesAmbientSlice PlacesAmbientSourceAlignment
  PlacesAmbientSyntax SignatureProjectionTyping SliceProjectionSteps SourceSubstitution.
Import ListNotations.

Lemma displayed_generator_images Σ Γ Δ f hid vis es A r P i :
  of_maps A ->
  In (gen P i) (snd (base_type A) :: fst (base_type A)) ->
  derivable Σ (j_ctx (sg_ctx (field A r :: es) ++ Γ)) ->
  derivable Σ (j_ctx
    (sg_ctx (field (sub_ty (place_entry_sub f vis hid es) A) r ::
      place_entries f vis hid es) ++ Δ)) ->
  signature_over Σ (sg_ctx es ++ Γ) (dir_of P) (entries P) /\
  let P' := sub_sg (place_entry_sub f vis hid es) P in
  signature_over Σ (sg_ctx (place_entries f vis hid es) ++ Δ) (dir_of P') (entries P').
Proof.
  intros maps member source target.
  split.
  - exact (displayed_generated_signature_over Σ Γ es A r P i maps source member).
  - set (action := place_entry_sub f vis hid es).
    apply (displayed_generated_signature_over Σ Δ (place_entries f vis hid es)
      (sub_ty action A) r (sub_sg action P) i).
    + now apply of_maps_substitution.
    + exact target.
    + rewrite base_type_substitution by exact maps. cbn [fst snd].
      change (In (sub action (gen P i))
        (map (sub action) (snd (base_type A) :: fst (base_type A)))).
      now apply in_map.
Qed.

Local Lemma structure_value_slice es Y Q :
  star_term es [] None (structure Y Q) ->
  placed (match dir_of Q with First => FirstOnly | Last => LastOnly end)
    [] es (Some Y) Q /\ over_core Y (entries Q) /\ sliced es Y [] (entries Q).
Proof. intro value. inversion value; subst. now rewrite app_nil_r in *. Qed.

(* The actual typed image of a cone value supplies its own relative placement
   and slice, in the same hidden frame used by the substitution. *)
Theorem generated_cone_value_slice_image Σ Γ Δ d prefix es k Y Q G r bs i f A B :
  let P := Sg d (prefix ++ star_cell k (structure Y Q) G r bs :: es) in
  derivable Σ (j_tm Γ (gen P i) A) ->
  derivable Σ (j_tm Δ (gen (sub_sg f P) i) B) ->
  let m := match dir_of Q with First => FirstOnly | Last => LastOnly end in
  let action := up_sub (total entry_size es) f in
  let Y' := sub action Y in
  let Q' := sub_sg action Q in
  placed m [] es (Some Y) Q /\ sliced es Y [] (entries Q) /\
  placed m [] (substitute_entries f es) (Some Y') Q' /\
  sliced (substitute_entries f es) Y' [] (entries Q') /\
  substituted_lies_over f es Y [] (gen Q 0) (gen Q 1).
Proof.
  intros P original image m action Y' Q'.
  pose proof (generated_star_values Σ Γ d prefix es k (structure Y Q) G r bs i A original)
    as [old_value _].
  destruct (structure_value_slice _ _ _ old_value) as (old_placed & core & old_slice).
  change (derivable Σ (j_tm Δ (gen
    (Sg d (substitute_entries f (prefix ++ star_cell k (structure Y Q) G r bs :: es))) i) B))
    in image.
  rewrite substitute_entries_app, substitute_entries_cons in image.
  pose proof (generated_star_values Σ Δ d
    (substitute_entries
      (up_sub (total entry_size (star_cell k (structure Y Q) G r bs :: es)) f) prefix)
    (substitute_entries f es) k
    (structure Y' Q') (sub_value action G) r _ i B image) as [new_value _].
  destruct (structure_value_slice _ _ _ new_value) as (new_placed & _ & new_slice).
  assert (direction : dir_of Q' = dir_of Q) by (unfold Q'; now destruct Q).
  rewrite direction in new_placed.
  split; [exact old_placed|]. split; [exact old_slice|].
  split; [exact new_placed|]. split; [exact new_slice|].
  apply lies_structure_substitution_step; [now rewrite wk_zero|exact new_slice].
Qed.

(* The comma's typing supplies the original opposite map to the recursive
   transport proof. *)
Theorem aligned_last_field_sources_from_typed_core_side Σ Γ f hid Z vis es A r Xs T q :
  slice_prefix_after f hid Z vis es ->
  entry_ok LastOnly vis hid (Some Z) es (field A r) -> base_type A = (Xs, T) ->
  list_over hid Z (es ++ vis) Xs q ->
  derivable Σ (j_ctx (sg_ctx (field A r :: es) ++ Γ)) ->
  (forall N n,
    (exists D, length D = 3 /\
      derivable Σ (j_tm (D ++ sg_ctx es ++ Γ) (wk 3 n)
        (maps [wk 3 N] (wk 3 (core_at (es ++ vis) Z))))) ->
    lies_over hid Z (es ++ vis) N n ->
    substituted_lies_over f hid Z (es ++ vis) N n) ->
  substituted_list_over f hid Z (es ++ vis) Xs q.
Proof.
  intros prefix field base sources formed transport.
  assert (maps : of_maps A) by now inversion field.
  pose proof (displayed_field_objects_typed _ _ _ _ _ maps formed) as objects.
  rewrite base in objects. cbn [fst snd] in objects.
  apply (list_over_substitution_from_source f hid Z (es ++ vis) Xs q sources).
  intros S p projected shape.
  assert (input_shape : Xs = [S] \/ exists flip k, Xs = on_disk flip S k).
  { destruct shape as [(same & _)|(flip & k & same & _)].
    - now left.
    - right. now exists flip, k. }
  pose proof (last_field_carrier_input _ _ _ _ _ _ _ _ _ field base input_shape) as carrier.
  assert (typed : derivable Σ (j_tm (sg_ctx es ++ Γ) S star)).
  { rewrite Forall_forall in objects. apply objects. right.
    destruct input_shape as [->|(flip & k & ->)]; [now left|].
    unfold on_disk. now destruct flip; simpl; auto. }
  remember (Some Z) as bz eqn:has_base in carrier.
  destruct carrier as
    [vis hid bz es i found
    |vis hid bz es i N C n x flip g found gap fixed_N fixed_C fixed_n
    |vis hid bz es i N F x M G flip record found same fixed_N family_N family_M];
    subst bz.
  - exact (substituted_local_carrier_projection f hid Z vis es i p prefix found projected).
  - apply (aligned_ordinary_carrier_comma_projection f hid Z vis es flip g i N C n x p
      prefix found projected).
    intros -> opposite.
    apply transport; [|exact opposite].
    destruct (typed_comma_maps _ _ _ _ _ _ _ _ _ _ _ typed) as (D & width & map_n & _).
    exists D. exact (conj width map_n).
  - exact (aligned_star_carrier_comma_projection f hid Z vis es flip i N F x M G record p
      prefix found projected).
Qed.
