(* Placement of a value in the generic morphism frame. *)
From Stdlib Require Import List Lia.
From CaTTExp.Kernel Require Import Places.
From CaTTExp.Facts Require Import NaturalityAmbient OrdinaryMorphismFormation PlacesAmbientFrame PlacesAmbientSyntax RelativePlaceLookup RelativePlacementFrame
  RecordedSignatureSyntax RelativePlacementTransport RelativePlacementViews RuleWidths SignatureContextSubstitution
  SourceSubstitution StructureSourceSubstitution StructuredValueInputs Substitution.
Import ListNotations.

Theorem star_term_after_detached_prefix pad es w :
  detached_prefix pad -> star_term es [] None w ->
  star_term (pad ++ es) [] None (wk_value (total entry_size pad) w).
Proof.
  intros detached placed.
  assert (frame : placement_replacement [] pad (replace_variables [] pad)
    es [] None (pad ++ es) [] None).
  { exact (replace_visible [] pad [] es [] None _ I
      (fun i => eq_sym (SignatureContextSubstitution.up_sub_zero _ i))). }
  destruct (RelativePlacementTransport.placement_replacement_family [] pad I detached)
    as (_ & _ & _ & _ & _ & _ & _ & _ & star & _).
  pose proof (star es [] None w placed _ _ _ _ frame) as shifted.
  unfold wk_value. rewrite ren_value_as_sub.
  assert (action : sub_value (replace_variables [] pad) w =
    sub_value (fun i => var (total entry_size pad + i)) w).
  {
    apply PlacesAmbientFrame.sub_value_everywhere. intro i.
    exact (replace_variables_at_suffix [] pad i).
  }
  now rewrite action in shifted.
Qed.

Theorem star_term_after_morphism_dummies es w :
  star_term es [] None w ->
  star_term (dummies (total mor_size es) ++ es) [] None (wk_value (total mor_size es) w).
Proof.
  intro placed.
  pose proof (star_term_after_detached_prefix (dummies (total mor_size es)) es w
    (morphism_dummies_detached _) placed) as shifted.
  now rewrite morphism_dummies_width in shifted.
Qed.

Theorem structured_generic_value_placement es w :
  star_term es [] None w ->
  let n := total entry_size es in let m := total mor_size es in
  star_term (dummies m ++ es) [] None
    (sub_value (fun i => if i <? n then var (m + i) else var (i + m)) w).
Proof.
  intros placed n m.
  pose proof (star_term_after_morphism_dummies es w placed) as generic.
  replace (sub_value (fun i => if i <? n then var (m + i) else var (i + m)) w) with (wk_value m w).
  - exact generic.
  - unfold wk_value. rewrite ren_value_as_sub.
    apply PlacesAmbientFrame.sub_value_everywhere. intro i. destruct (i <? n); [reflexivity|].
    now rewrite Nat.add_comm.
Qed.

Theorem fixed_structured_value_placement_in_frame es w :
  detached_prefix es -> star_term [] [] None w ->
  let n := total entry_size es in let m := total mor_size es in
  star_term (dummies m ++ es) [] None (wk_value (n + m) w).
Proof.
  intros detached placed n m.
  assert (frame : detached_prefix (dummies m ++ es)).
  { apply detached_prefix_append; [apply morphism_dummies_detached|exact detached]. }
  pose proof (star_term_after_detached_prefix _ [] w frame placed) as weakened.
  rewrite app_nil_r, total_entry_size_app, morphism_dummies_width in weakened.
  fold n in weakened. now rewrite Nat.add_comm in weakened.
Qed.

Theorem star_term_after_cut_preserving_el later earlier w :
  el_lookup_neutral later ->
  star_term (later ++ earlier) [] None (wk_value (total entry_size later) w) ->
  star_term earlier [] None w.
Proof.
  intros plain placed.
  assert (frame : placement_replacement later [] (replace_variables later [])
    (later ++ earlier) [] None earlier [] None).
  { exact (replace_visible later [] [] earlier [] None _ I
      (fun i => eq_sym (SignatureContextSubstitution.up_sub_zero _ i))). }
  destruct (RelativePlacementTransport.placement_replacement_family later [] plain I)
    as (_ & _ & _ & _ & _ & _ & _ & _ & star & _).
  pose proof (star _ _ _ _ placed _ _ _ _ frame) as image.
  assert (cancel : sub_value (replace_variables later []) (wk_value (total entry_size later) w) = w).
  {
    unfold wk_value. rewrite ren_value_as_sub. transitivity (sub_value var w).
    - apply StructureSourceSubstitution.sub_value_comp. intro i.
      change (replace_variables later [] (total entry_size later + i) = var i).
      exact (replace_variables_at_suffix later [] i).
    - destruct traverse_identity as (_ & _ & _ & _ & _ & identity & _).
      exact (identity w var (fun _ => eq_refl)).
  }
  now rewrite cancel in image.
Qed.

Theorem star_term_after_companion_free_cut later earlier w :
  Forall no_base_entry later ->
  star_term (later ++ earlier) [] None (wk_value (total entry_size later) w) ->
  star_term earlier [] None w.
Proof.
  intros plain placed.
  apply (star_term_after_cut_preserving_el later earlier w); [|exact placed].
  now apply detached_prefix_el_lookup_neutral, no_base_entries_detached.
Qed.

Theorem initial_structured_value_placement_at_record es e Z P r Z0 P0 :
  value_entry e -> entry_ok AnySignature [] [] None es e ->
  part_sources es e 0 = [of_value (structure Z P) (Some r)] ->
  let later := source_later es r in let earlier := source_earlier es r in
  let n := total entry_size earlier in let m := total mor_size earlier in
  Forall no_base_entry later ->
  structure Z P = wk_value (total entry_size later) (structure Z0 P0) ->
  star_term earlier [] None (structure Z0 P0) /\
  star_term (dummies m ++ earlier) [] None
    (sub_value (fun i => if i <? n then var (m + i) else var (i + m)) (structure Z0 P0)).
Proof.
  intros shape placed sources later earlier n m cut lowered.
  destruct (StructuredValueInputs.placed_initial_structured_value None es e Z P r shape placed sources)
    as [value _]. rewrite lowered in value.
  assert (layout : later ++ earlier = es) by apply firstn_skipn.
  rewrite <- layout in value at 1.
  pose proof (star_term_after_companion_free_cut later earlier (structure Z0 P0) cut value) as at_record.
  exact (conj at_record (structured_generic_value_placement earlier _ at_record)).
Qed.
