(* Ambient transport of cone projections, using the actual ordinary and
   star comma derivations and the local carrier declaration. *)
From CaTTExp.Kernel Require Import Places.
From CaTTExp.Facts Require Import PlacesAmbientCarrierProjection PlacesAmbientCarrierWitness
  PlacesAmbientFrame PlacesAmbientLiesOverSupport PlacesAmbientOrdinaryComma PlacesAmbientSlice PlacesAmbientStarComma
  PlacesAmbientSyntax SliceProjectionSteps SourceSubstitution.

Lemma substituted_local_carrier_projection f hid Z vis es i p :
  slice_prefix_after f hid Z vis es -> is_carrier es i = true ->
  lies_over hid Z (es ++ vis) (var i) p -> substituted_lies_over f hid Z (es ++ vis) (var i) p.
Proof.
  intros prefix carrier original. unfold substituted_lies_over. rewrite place_visible_app.
  now apply aligned_field_local_carrier_projection.
Qed.

Theorem aligned_ordinary_carrier_comma_projection f hid Z vis es flip g i N C n x q :
  PlacesAmbientSlice.slice_prefix_after f hid Z vis es ->
  is_carrier es i = true ->
  lies_over hid Z (es ++ vis) (gen (comma_ob_sg flip g N (var i) C n x) 0) q ->
  (C = core_at (es ++ vis) Z -> lies_over hid Z (es ++ vis) N n ->
    substituted_lies_over f hid Z (es ++ vis) N n) ->
  substituted_lies_over f hid Z (es ++ vis) (gen (comma_ob_sg flip g N (var i) C n x) 0) q.
Proof.
  intros prefix carrier projection opposite.
  assert (inside : i < total entry_size (es ++ vis)).
  { rewrite total_entry_size_app. pose proof (is_carrier_inside _ _ carrier). lia. }
  pose proof (fun p => substituted_local_carrier_projection f hid Z vis es i p prefix carrier) as local.
  destruct (ordinary_carrier_comma_projection_origin _ _ _ _ _ _ _ _ _ _ _ inside projection)
    as [(p & local_projection & side & ->)|(base & other_projection & local_projection & ->)].
  - exact (lies_comma_substitution_step f hid Z (es ++ vis) flip g N (var i) C n x p
      (local p local_projection) side (fun base _ original => opposite base original)).
  - assert (side : (fixed_in (es ++ vis) hid (var i) /\ fixed_in (es ++ vis) hid C /\
        fixed_in (es ++ vis) hid x) \/
        (C = core_at (es ++ vis) Z /\ n = n /\ lies_over hid Z (es ++ vis) (var i) x)).
    { right. now repeat split. }
    pose proof (lies_comma_substitution_step f hid Z (es ++ vis) (negb flip) g
      (var i) N C x n n (opposite base other_projection) side (fun _ _ => local x)) as projected.
    now rewrite comma_ob_sg_swap in projected.
Qed.

Lemma fixed_map_total_core_projection hid Z vis w :
  star_term [] hid (Some Z) w ->
  wk (total entry_size vis) (val_source w) = core_at vis Z ->
  lies_over hid Z vis (wk (total entry_size vis) (val_total w)) (wk (total entry_size vis) (val_map w)).
Proof.
  intros term source. apply lies_value; [exact term|].
  unfold core_at in source. apply (f_equal (unwk (total entry_size vis))) in source.
  now rewrite !unwk_wk in source.
Qed.

Lemma fixed_map_core_projection_or_ambient hid Z vis N n :
  fixed_map vis hid (Some Z) N (core_at vis Z) n ->
  lies_over hid Z vis N n \/ fixed_in vis hid n.
Proof.
  intro valid. remember (core_at vis Z) as C eqn:base in valid.
  remember (Some Z) as bz eqn:has_base in valid.
  destruct valid as [vis hid bz N C n ambient|vis hid bz w nonempty term]; subst bz.
  - now right.
  - left. now apply fixed_map_total_core_projection.
Qed.

Theorem aligned_star_carrier_comma_projection f hid Z vis es flip i N F x M G r q :
  PlacesAmbientSlice.slice_prefix_after f hid Z vis es ->
  is_carrier es i = true ->
  lies_over hid Z (es ++ vis) (gen (star_comma_sg flip N (var i) F x M G r) 0) q ->
  substituted_lies_over f hid Z (es ++ vis) (gen (star_comma_sg flip N (var i) F x M G r) 0) q.
Proof.
  intros prefix carrier projection.
  assert (inside : i < total entry_size (es ++ vis)).
  { rewrite total_entry_size_app. pose proof (is_carrier_inside _ _ carrier). lia. }
  destruct (star_carrier_comma_projection_origin _ _ _ _ _ _ _ _ _ _ _ _ inside projection)
    as (p & original & fixed & ->).
  pose proof (substituted_local_carrier_projection f hid Z vis es i p prefix carrier original) as local.
  exact (lies_star_comma_substitution_step f hid Z (es ++ vis) flip N (var i) F x M G r p local fixed).
Qed.

Local Lemma cone_entry_from_carrier hid Z vis es k F G r bs :
  entry_ok LastOnly vis hid (Some Z) es (star_cell k F G r bs) ->
  from_carrier vis hid (Some Z) es (val_source F).
Proof.
  intros valid. now inversion valid; subst; auto.
Qed.

Local Lemma substituted_ordinary_cone_fixed_map f hid Z vis es k F G r bs flip g i N n x :
  entry_ok LastOnly vis hid (Some Z) es (star_cell k F G r bs) ->
  PlacesAmbientSlice.slice_entry_after f LastOnly hid Z vis es (star_cell k F G r bs) ->
  is_carrier es i = true ->
  val_source F = gen (comma_ob_sg flip g N (var i) (core_at (es ++ vis) Z) n x) 0 ->
  let l := place_entry_sub f vis hid es in
  let scope := place_entries f vis hid es ++ place_visible f vis hid in
  let hidden := place_hidden f hid in
  let base := PlacesAmbientSlice.slice_base f hid Z in
  fixed_map scope hidden (Some base) (sub l N) (core_at scope base) (sub l n).
Proof.
  intros old new carrier source l scope hidden base.
  pose proof (PlacesAmbientSlice.cone_entry_value _ _ _ _ _ _ _ _ _ _ old) as value.
  change (entry_ok LastOnly (place_visible f vis hid) hidden (Some base) (place_entries f vis hid es)
    (star_cell k (sub_value l F) (sub_value l G) r
      (map (fun b => (sub l (fst b), sub l (snd b))) bs))) in new.
  pose proof (cone_entry_from_carrier _ _ _ _ _ _ _ _ _ new) as valid.
  rewrite (star_term_source_substitution _ _ _ _ value), source, comma_gen_substitution in valid.
  unfold l in valid. rewrite place_entry_sub_var in valid by now apply is_carrier_inside.
  rewrite PlacesAmbientSlice.place_core_at in valid.
  eapply ordinary_from_carrier_fixed_map; [|exact valid].
  unfold place_entries. now rewrite is_carrier_substituted_entries.
Qed.

Definition projection_after f hid Z scope S_ :=
  exists q, lies_over (place_hidden f hid) (PlacesAmbientSlice.slice_base f hid Z)
    (place_visible f scope hid) (sub (place_visible_sub f scope hid) S_) q.

Local Definition ambient_legs_after f scope hid N C n :=
  let s := place_visible_sub f scope hid in
  let vis' := place_visible f scope hid in let hid' := place_hidden f hid in
  fixed_in vis' hid' (sub s N) /\ fixed_in vis' hid' (sub s C) /\ fixed_in vis' hid' (sub s n).

Local Lemma comma_projection_after f hid Z scope flip g N X C n x p :
  substituted_lies_over f hid Z scope X p ->
  (ambient_legs_after f scope hid N C n \/
    (C = core_at scope Z /\ x = p /\ substituted_lies_over f hid Z scope N n)) ->
  projection_after f hid Z scope (gen (comma_ob_sg flip g N X C n x) 0).
Proof.
  intros projected side. unfold projection_after. rewrite comma_gen_substitution.
  eexists. eapply lies_comma; [exact projected|].
  destruct side as [fixed|(base & -> & opposite)].
  - now left.
  - right. rewrite base, SliceProjectionSteps.place_projection_core. now repeat split.
Qed.

Theorem ordinary_carrier_comma_projection_after f hid Z vis es flip g i N C n x q :
  slice_prefix_after f hid Z vis es -> is_carrier es i = true ->
  lies_over hid Z (es ++ vis) (gen (comma_ob_sg flip g N (var i) C n x) 0) q ->
  (C = core_at (es ++ vis) Z ->
    let s := place_entry_sub f vis hid es in
    let scope := place_entries f vis hid es ++ place_visible f vis hid in
    let base := slice_base f hid Z in
    fixed_map scope (place_hidden f hid) (Some base) (sub s N) (core_at scope base) (sub s n)) ->
  projection_after f hid Z (es ++ vis) (gen (comma_ob_sg flip g N (var i) C n x) 0).
Proof.
  intros prefix carrier original substituted_map.
  assert (inside : i < total entry_size (es ++ vis)).
  { rewrite total_entry_size_app. pose proof (is_carrier_inside _ _ carrier). lia. }
  pose proof (fun p => substituted_local_carrier_projection f hid Z vis es i p prefix carrier) as project_local.
  assert (project_opposite : C = core_at (es ++ vis) Z -> lies_over hid Z (es ++ vis) N n ->
    substituted_lies_over f hid Z (es ++ vis) N n \/ ambient_legs_after f (es ++ vis) hid N C n).
  { intros base source. pose proof (substituted_map base) as fixed_map'. subst C.
    destruct (fixed_map_core_projection_or_ambient _ _ _ _ _ fixed_map') as [actual|ambient].
    - left. unfold substituted_lies_over. now rewrite place_visible_app.
    - right. unfold ambient_legs_after. rewrite place_visible_app.
      assert (size : total entry_size ((place_entries f vis hid es ++ place_visible f vis hid) ++ place_hidden f hid) =
        total entry_size ((es ++ vis) ++ hid)).
      { rewrite <- place_visible_app. unfold place_visible, place_hidden.
        rewrite !total_entry_size_app, !substitute_entries_size. now rewrite total_entry_size_app. }
      unfold fixed_in in ambient |- *. rewrite size in ambient |- *.
      pose proof (lies_over_ambient_projection_support f _ _ _ _ _ source ambient) as [object_ok base_ok].
      now repeat split. }
  destruct (ordinary_carrier_comma_projection_origin _ _ _ _ _ _ _ _ _ _ _ inside original)
    as [(p & local & side & _)|(base & opposite & local & _)].
  - apply (comma_projection_after f hid Z (es ++ vis) flip g N (var i) C n x p (project_local p local)).
    destruct side as [(fixed_N & fixed_C & fixed_n)|(base & same & opposite)].
    + left. unfold ambient_legs_after. repeat split; now apply fixed_in_substituted_entries.
    + destruct (project_opposite base opposite) as [projected|ambient].
      * right. now repeat split.
      * now left.
  - destruct (project_opposite base opposite) as [projected|ambient].
    + pose proof (comma_projection_after f hid Z (es ++ vis) (negb flip) g (var i) N C x n n projected
        (or_intror (conj base (conj eq_refl (project_local x local))))) as reversed.
      now rewrite comma_ob_sg_swap in reversed.
    + exact (comma_projection_after f hid Z (es ++ vis) flip g N (var i) C n x x
        (project_local x local) (or_introl ambient)).
Qed.

Theorem aligned_cone_projection_complete : aligned_cone_projection_transport.
Proof.
  intros f m hid Z vis es k F G r bs q -> prefix prefix' entries entries' cone cone' original.
  pose proof (cone_entry_from_carrier _ _ _ _ _ _ _ _ _ cone) as sourced.
  remember (Some Z) as bz eqn:base in sourced.
  remember (val_source F) as apex eqn:displayed in sourced.
  destruct sourced as
    [vis hid bz es i carrier
    |vis hid bz es i N C n x flip g carrier gap fixed_N fixed_C fixed_n
    |vis hid bz es i N H x M J flip record carrier same fixed_N family_N family_M]; subst bz.
  - eapply aligned_cone_carrier_projection; [exact prefix'|exact carrier|now symmetry].
  - pose proof original as comma_projection. rewrite <- displayed in comma_projection.
    assert (projected : projection_after f hid Z (es ++ vis) (val_source F)).
    { rewrite <- displayed. eapply ordinary_carrier_comma_projection_after;
        [exact prefix'|exact carrier|exact comma_projection|].
      intros is_core. subst C.
      exact (substituted_ordinary_cone_fixed_map f hid Z vis es k F G r bs flip g i N n x
        cone cone' carrier (eq_sym displayed)). }
    unfold projection_after in projected. now rewrite place_visible_app in projected.
  - assert (projected : substituted_lies_over f hid Z (es ++ vis) (val_source F) q).
    { rewrite <- displayed in original |- *.
      exact (aligned_star_carrier_comma_projection f hid Z vis es flip i N H x M J record q
        prefix' carrier original). }
    exists (sub (place_entry_sub f vis hid es) q). unfold substituted_lies_over in projected.
    now rewrite place_visible_app in projected.
Qed.
