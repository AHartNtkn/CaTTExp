(* Typing and relative placement evidence for the actual terms displayed by a
   slice, before and after an ambient substitution. *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import PlacesAmbientFrame PlacesAmbientProjectionLeaves PlacesAmbientSyntax
  SignatureProjectionTyping SliceProjectionSteps SourceSubstitution.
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

Local Lemma structure_value_slice es Y Q {bz} :
  star_term es [] bz (structure Y Q) ->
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
    as [old_bz [old_value _]].
  destruct (structure_value_slice _ _ _ old_value) as (old_placed & core & old_slice).
  change (derivable Σ (j_tm Δ (gen
    (Sg d (substitute_entries f (prefix ++ star_cell k (structure Y Q) G r bs :: es))) i) B))
    in image.
  rewrite substitute_entries_app, substitute_entries_cons in image.
  pose proof (generated_star_values Σ Δ d
    (substitute_entries
      (up_sub (total entry_size (star_cell k (structure Y Q) G r bs :: es)) f) prefix)
    (substitute_entries f es) k
    (structure Y' Q') (sub_value action G) r _ i B image) as [new_bz [new_value _]].
  destruct (structure_value_slice _ _ _ new_value) as (new_placed & _ & new_slice).
  assert (direction : dir_of Q' = dir_of Q) by (unfold Q'; now destruct Q).
  split; [exact old_placed|]. split; [exact old_slice|].
  split; [unfold m; now rewrite <- direction|]. split; [exact new_slice|].
  apply lies_structure_substitution_step; [now rewrite wk_zero|exact new_placed|exact new_slice].
Qed.
