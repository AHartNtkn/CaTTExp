(* Transport of projection witnesses from the core, a family, or a slice. *)
From CaTTExp.Kernel Require Import Places.
From CaTTExp.Facts Require Import NaturalityAmbient PlacesAmbientFamilies PlacesAmbientFrame PlacesAmbientSyntax
  PasteSubstitution SliceProjectionSteps SourceSubstitution StructureSourceSubstitution.

Local Lemma place_projection_sub_weaken f hid vis t :
  sub (place_visible_sub f vis hid) (wk (total entry_size vis) t) =
  wk (total entry_size vis) (sub (up_sub (total entry_size hid) f) t).
Proof. unfold place_visible_sub. rewrite total_entry_size_app. apply sub_wk_across. Qed.

Theorem lies_core_substitution_step f hid Z vis :
  substituted_lies_over f hid Z vis (core_at vis Z) (id_ob (core_at vis Z)).
Proof.
  unfold substituted_lies_over.
  rewrite subst_identity, SliceProjectionSteps.place_projection_core. apply lies_core.
Qed.

Theorem lies_el_substitution_step f hid Z vis i F q :
  el_of vis i = Some F -> substituted_lies_over f hid Z vis (var i) q ->
  substituted_lies_over f hid Z vis (fam_total F)
    (thenm (fam_total F) (var i) (core_at vis Z) (fam_map F) q).
Proof.
  intros found carrier. unfold substituted_lies_over in *.
  set (local := place_visible_sub f vis hid).
  assert (kept : sub local (var i) = var i /\ sub_fam local F = F).
  { set (under := up_sub (total entry_size vis) (up_sub (total entry_size hid) f)).
    assert (agree : forall j, local j = under j).
    { intro j. unfold local, under, place_visible_sub.
      rewrite total_entry_size_app. symmetry. apply up_sub_nested. }
    destruct (protected_el_substitution (up_sub (total entry_size hid) f) _ _ _ found)
      as [variable family].
    split.
    - now rewrite (SourceSubstitution.sub_agree _ _ _ agree).
    - transitivity (sub_fam under F); [|exact family].
      pose proof (sub_entry_ext (over_value (itself (var 0) F) None) _ _ agree) as same.
      exact (f_equal (fun e => match e with over_value (itself _ G) _ => G | _ => F end) same). }
  destruct kept as [variable family].
  pose proof (el_of_fibration_width _ _ _ found (var i)) as widths.
  pose proof (value_projections_substitution local (itself (var i) F) widths) as [total_eq map_eq].
  change (fam_total (sub_fam local F) = sub local (fam_total F)) in total_eq.
  change (fam_map (sub_fam local F) = sub local (fam_map F)) in map_eq.
  rewrite family in total_eq, map_eq. fold local in carrier. rewrite variable in carrier.
  rewrite subst_thenm, <- total_eq, <- map_eq, variable. unfold local.
  rewrite SliceProjectionSteps.place_projection_core.
  apply lies_el with (i := i); [|exact carrier].
  unfold place_visible. now rewrite el_of_substituted_entries.
Qed.

Lemma fixed_in_substitution f hid vis t :
  fixed_in vis hid t ->
  fixed_in (place_visible f vis hid) (place_hidden f hid) (sub (place_visible_sub f vis hid) t).
Proof.
  unfold fixed_in.
  assert (size : total entry_size (place_visible f vis hid ++ place_hidden f hid) =
    total entry_size (vis ++ hid)).
  {
    rewrite !total_entry_size_app. unfold place_visible, place_hidden.
    now rewrite !substitute_entries_size.
  }
  rewrite size. apply over_ctx_ambient_substitution.
Qed.

Theorem lies_fixed_substitution_step f hid Z vis S_ q :
  over_ctx (total entry_size hid) (core Z) -> fixed_in vis hid S_ -> fixed_in vis hid q ->
  substituted_lies_over f hid Z vis S_ q.
Proof.
  intros core source projection. unfold substituted_lies_over.
  apply lies_fixed; [|now apply fixed_in_substitution|now apply fixed_in_substitution].
  unfold place_hidden. rewrite substitute_entries_size, <- core_ambient_substitution.
  now apply over_ctx_ambient_substitution.
Qed.

Theorem lies_value_substitution_step f hid Z vis E p :
  slice_value_origin (place_hidden f hid) (sub (up_sub (total entry_size hid) f) Z)
    (sub (up_sub (total entry_size hid) f) (core Z))
    (sub (up_sub (total entry_size hid) f) E) (sub (up_sub (total entry_size hid) f) p) ->
  substituted_lies_over f hid Z vis (wk (total entry_size vis) E) (wk (total entry_size vis) p).
Proof.
  intros origin. unfold substituted_lies_over.
  rewrite !place_projection_sub_weaken.
  assert (size : total entry_size (place_visible f vis hid) = total entry_size vis).
  { unfold place_visible. apply substitute_entries_size. }
  rewrite <- size. apply lies_value.
  now rewrite core_ambient_substitution in origin.
Qed.

Lemma slice_origin_el_substitution_step f hid Z i F :
  el_of hid i = Some F ->
  let g := up_sub (total entry_size hid) f in
  slice_value_origin (place_hidden f hid) (sub g Z)
    (sub g (var i)) (sub g (fam_total F)) (sub g (fam_map F)).
Proof.
  intros found g. unfold g.
  destruct (protected_el_substitution f hid i F found) as [variable family].
  pose proof (el_of_fibration_width _ _ _ found (var i)) as widths.
  pose proof (value_projections_substitution (up_sub (total entry_size hid) f)
    (itself (var i) F) widths) as [total_eq map_eq].
  change (fam_total (sub_fam (up_sub (total entry_size hid) f) F) =
    sub (up_sub (total entry_size hid) f) (fam_total F)) in total_eq.
  change (fam_map (sub_fam (up_sub (total entry_size hid) f) F) =
    sub (up_sub (total entry_size hid) f) (fam_map F)) in map_eq.
  rewrite variable, <- total_eq, <- map_eq, family. apply slice_origin_el.
  unfold place_hidden. now rewrite el_of_substituted_entries.
Qed.

Theorem lies_structure_substitution_step f hid Z vis P :
  over_core (wk (total entry_size vis) Z) (entries P) ->
  placed (mode_of (sub_sg (place_visible_sub f vis hid) P))
    (place_visible f vis hid) (place_hidden f hid) (place_base f hid (Some Z))
    (sub_sg (place_visible_sub f vis hid) P) ->
  sliced (place_hidden f hid) (sub (up_sub (total entry_size hid) f) Z) (place_visible f vis hid)
    (entries (sub_sg (place_visible_sub f vis hid) P)) ->
  substituted_lies_over f hid Z vis (gen P 0) (gen P 1).
Proof.
  intros over placement transported. unfold substituted_lies_over.
  change (lies_over (place_hidden f hid) (sub (up_sub (total entry_size hid) f) Z)
    (place_visible f vis hid) (gen (sub_sg (place_visible_sub f vis hid) P) 0)
    (gen (sub_sg (place_visible_sub f vis hid) P) 1)).
  apply lies_structure; [|exact placement|exact transported].
  rewrite substitute_entries_direction.
  replace (total entry_size (place_visible f vis hid)) with (total entry_size vis)
    by (unfold place_visible; now rewrite substitute_entries_size).
  rewrite <- place_projection_sub_weaken. now apply over_core_substituted_entries.
Qed.
