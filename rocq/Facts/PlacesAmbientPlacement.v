(* Ambient transport of placement and slices by mutual induction. *)
From CaTTExp.Kernel Require Import Places.
From CaTTExp.Facts Require Import NaturalityAmbient PlacesAmbientComma PlacesAmbientFamilies
  CarrierProjectionStep PullConeSubstitution PlacesAmbientFrame PlacesAmbientProjectionLeaves PlacesAmbientSliceSyntax
  PlacesAmbientSyntax SliceProjectionSteps SourceMap SourceSubstitution StructureSourceSubstitution.

Scheme All for Forall.
Scheme All for or.
Scheme All for and.
Scheme ambient_cov_ind := Minimality for cov Sort Prop
  with ambient_fixed_ind := Minimality for fixed Sort Prop
  with ambient_placed_ind := Minimality for placed Sort Prop
  with ambient_entries_ind := Minimality for all_entries Sort Prop
  with ambient_entry_ind := Minimality for entry_ok Sort Prop
  with ambient_between_ind := Minimality for between Sort Prop
  with ambient_carrier_ind := Minimality for from_carrier Sort Prop
  with ambient_map_ind := Minimality for fixed_map Sort Prop
  with ambient_star_ind := Minimality for star_term Sort Prop
  with ambient_family_ind := Minimality for family_ok Sort Prop
  with ambient_lies_ind := Minimality for lies_over Sort Prop
  with ambient_list_ind := Minimality for list_over Sort Prop
  with ambient_slice_ind := Minimality for sliced Sort Prop
  with ambient_origin_ind := Minimality for slice_value_origin Sort Prop.
Combined Scheme ambient_placement_ind from ambient_cov_ind, ambient_fixed_ind, ambient_placed_ind,
  ambient_entries_ind, ambient_entry_ind, ambient_between_ind, ambient_carrier_ind, ambient_map_ind,
  ambient_star_ind, ambient_family_ind, ambient_lies_ind, ambient_list_ind, ambient_slice_ind, ambient_origin_ind.

Definition aligned_slice_ambient_transport : Prop :=
  forall f m hid Z P,
    m = match dir_of P with First => FirstOnly | Last => LastOnly end ->
    placed m [] hid (Some Z) P ->
    over_core Z (entries P) ->
    sliced hid Z [] (entries P) ->
    placed m [] (place_hidden f hid) (Some (sub (up_sub (total entry_size hid) f) Z))
      (sub_sg (up_sub (total entry_size hid) f) P) ->
    sliced (place_hidden f hid) (sub (up_sub (total entry_size hid) f) Z) []
      (entries (sub_sg (up_sub (total entry_size hid) f) P)).

Local Definition cov_after_substitution vis hid bz t := forall f,
  cov (place_visible f vis hid) (place_hidden f hid) (place_base f hid bz)
    (sub (place_visible_sub f vis hid) t).
Local Definition fixed_after_substitution vis hid bz t := forall f,
  fixed (place_visible f vis hid) (place_hidden f hid) (place_base f hid bz)
    (sub (place_visible_sub f vis hid) t).
Local Definition placed_after_substitution m vis hid bz P := forall f,
  placed m (place_visible f vis hid) (place_hidden f hid) (place_base f hid bz)
    (sub_sg (place_visible_sub f vis hid) P).
Local Definition entries_after_substitution m vis hid bz es := forall f,
  all_entries m (place_visible f vis hid) (place_hidden f hid) (place_base f hid bz)
    (place_entries f vis hid es).
Local Definition entry_after_substitution m vis hid bz es e := forall f,
  entry_ok m (place_visible f vis hid) (place_hidden f hid) (place_base f hid bz)
    (place_entries f vis hid es) (sub_entry (place_entry_sub f vis hid es) e).
Local Definition between_after_substitution m vis hid bz es Xs Z := forall f,
  between m (place_visible f vis hid) (place_hidden f hid) (place_base f hid bz)
    (place_entries f vis hid es) (sub_args (place_entry_sub f vis hid es) Xs)
    (sub (place_entry_sub f vis hid es) Z).
Local Definition carrier_source_after_substitution vis hid bz es t := forall f,
  from_carrier (place_visible f vis hid) (place_hidden f hid) (place_base f hid bz)
    (place_entries f vis hid es) (sub (place_entry_sub f vis hid es) t).
Local Definition fixed_map_after_substitution vis hid bz N P n := forall f,
  fixed_map (place_visible f vis hid) (place_hidden f hid) (place_base f hid bz)
    (sub (place_visible_sub f vis hid) N) (sub (place_visible_sub f vis hid) P)
    (sub (place_visible_sub f vis hid) n).
Local Definition star_term_after_substitution vis hid bz w := forall f,
  star_term (place_visible f vis hid) (place_hidden f hid) (place_base f hid bz)
    (sub_value (place_visible_sub f vis hid) w).
Local Definition family_after_substitution vis hid bz N F := forall f,
  family_ok (place_visible f vis hid) (place_hidden f hid) (place_base f hid bz)
    (sub (place_visible_sub f vis hid) N) (sub_fam (place_visible_sub f vis hid) F).

Local Definition visible_slice_after f hid Z vis :=
  sliced (place_hidden f hid) (slice_base f hid Z) [] (place_visible f vis hid).
Local Definition lies_after_substitution hid Z vis S_ q := forall f,
  visible_slice_after f hid Z vis -> substituted_lies_over f hid Z vis S_ q.
Local Definition list_after_substitution hid Z vis Xs q := forall f,
  visible_slice_after f hid Z vis -> substituted_list_over f hid Z vis Xs q.
Local Definition sliced_after_substitution hid Z vis es := forall f,
  visible_slice_after f hid Z vis -> slice_prefix_after f hid Z vis es.
Local Definition origin_after_substitution hid Z N E p := forall f,
  let g := up_sub (total entry_size hid) f in
  slice_value_origin (place_hidden f hid) (sub g Z) (sub g N) (sub g E) (sub g p).

Local Lemma visible_slice_append f hid Z vis es :
  visible_slice_after f hid Z vis -> slice_prefix_after f hid Z vis es ->
  visible_slice_after f hid Z (es ++ vis).
Proof.
  unfold visible_slice_after, slice_prefix_after. rewrite place_visible_app.
  apply sliced_append_visible.
Qed.

Local Lemma slice_base_type_maps hid Z vis A Xs T q :
  base_type A = (Xs, T) -> list_over hid Z vis Xs q -> of_maps A.
Proof.
  intros base sources. induction A as [|Xs' T'|k g A IH t u]; cbn [of_maps] in *.
  - injection base as <- <-. inversion sources; destruct flip; discriminate.
  - exact I.
  - exact (IH base).
Qed.

Local Lemma place_base_present f hid bz : bz <> None -> place_base f hid bz <> None.
Proof. now destruct bz. Qed.

Local Lemma place_forall_map (A : Type) (P Q R : A -> Prop) (g : A -> A) xs (p : Forall P xs) :
  Forall_all A P (fun x _ => Q x) xs p ->
  (forall x, Q x -> R (g x)) ->
  Forall R (map g xs).
Proof.
  intros all each. induction all; cbn [map]; constructor; auto.
Qed.

Local Lemma place_recorded_list f vis hid es Xs rs :
  Forall2 (recorded es) Xs rs ->
  Forall2 (recorded (place_entries f vis hid es)) (sub_args (place_entry_sub f vis hid es) Xs) rs.
Proof.
  induction 1 as [|X r Xs rs head tail IH]; cbn [sub_args map]; constructor.
  - exact (place_recorded f vis hid es X r head).
  - exact IH.
Qed.

(* The target is checked with no hidden entries, so lift the substitution
   over the original hidden entries before using its induction hypothesis. *)
Local Lemma place_star_target f vis hid es bz F G :
  star_term (es ++ vis) hid bz F -> star_term (es ++ vis) hid bz G ->
  cov_after_substitution (es ++ vis) [] bz (val_total (snd (star_ends F G))) ->
  cov (place_entries f vis hid es ++ place_visible f vis hid) [] (place_base f hid bz)
    (val_total (snd (star_ends (sub_value (place_entry_sub f vis hid es) F)
      (sub_value (place_entry_sub f vis hid es) G)))).
Proof.
  intros left right IH.
  set (g := place_entry_sub f vis hid es).
  assert (ends : snd (star_ends (sub_value g F) (sub_value g G)) = sub_value g (snd (star_ends F G))).
  { unfold star_ends, star_sign. rewrite !value_sign_substitution.
    destruct (value_sign F) as [[[] s]|], (value_sign G) as [[[] s']|]; reflexivity. }
  assert (target : star_term (es ++ vis) hid bz (snd (star_ends F G))).
  { unfold star_ends. now destruct (star_sign F G). }
  rewrite <- place_visible_app. fold g. rewrite ends.
  rewrite (Logic.proj1 (star_term_projections_substitution _ _ _ _ target g)).
  set (lifted := up_sub (total entry_size hid) f).
  assert (zero : forall i, up_sub 0 lifted i = lifted i).
  { intro i. change (up_sub 0 lifted (0 + i) = lifted i). now rewrite up_sub_shift, wk_zero. }
  specialize (IH lifted).
  change (cov (substitute_entries (up_sub 0 lifted) (es ++ vis)) []
    (option_map (sub (up_sub 0 lifted)) bz)
    (sub (up_sub (total entry_size ((es ++ vis) ++ [])) lifted) (val_total (snd (star_ends F G))))) in IH.
  assert (base : option_map (sub (up_sub 0 lifted)) bz = place_base f hid bz).
  { destruct bz as [Z|]; [|reflexivity].
    change (Some (sub (up_sub 0 lifted) Z) = Some (sub lifted Z)).
    f_equal. now apply SourceSubstitution.sub_agree. }
  rewrite (substitute_entries_ext _ _ _ zero), base, app_nil_r in IH.
  unfold g, place_entry_sub, place_visible_sub. rewrite total_entry_size_app.
  rewrite <- (SourceSubstitution.sub_agree _ _ _
    (up_sub_nested f (total entry_size (es ++ vis)) (total entry_size hid))).
  exact IH.
Qed.

Theorem placement_and_slices_ambient_transport :
  (forall vis hid bz t, cov vis hid bz t -> cov_after_substitution vis hid bz t) /\
  (forall vis hid bz t, fixed vis hid bz t -> fixed_after_substitution vis hid bz t) /\
  (forall m vis hid bz P, placed m vis hid bz P -> placed_after_substitution m vis hid bz P) /\
  (forall m vis hid bz es, all_entries m vis hid bz es -> entries_after_substitution m vis hid bz es) /\
  (forall m vis hid bz es e, entry_ok m vis hid bz es e -> entry_after_substitution m vis hid bz es e) /\
  (forall m vis hid bz es Xs Z, between m vis hid bz es Xs Z -> between_after_substitution m vis hid bz es Xs Z) /\
  (forall vis hid bz es t, from_carrier vis hid bz es t -> carrier_source_after_substitution vis hid bz es t) /\
  (forall vis hid bz N P n, fixed_map vis hid bz N P n -> fixed_map_after_substitution vis hid bz N P n) /\
  (forall vis hid bz w, star_term vis hid bz w -> star_term_after_substitution vis hid bz w) /\
  (forall vis hid bz N F, family_ok vis hid bz N F -> family_after_substitution vis hid bz N F) /\
  (forall hid Z vis S_ q, lies_over hid Z vis S_ q -> lies_after_substitution hid Z vis S_ q) /\
  (forall hid Z vis Xs q, list_over hid Z vis Xs q -> list_after_substitution hid Z vis Xs q) /\
  (forall hid Z vis es, sliced hid Z vis es -> sliced_after_substitution hid Z vis es) /\
  (forall hid Z N E p, slice_value_origin hid Z N E p -> origin_after_substitution hid Z N E p).
Proof.
  apply (ambient_placement_ind cov_after_substitution fixed_after_substitution placed_after_substitution entries_after_substitution entry_after_substitution between_after_substitution carrier_source_after_substitution fixed_map_after_substitution star_term_after_substitution family_after_substitution
    lies_after_substitution list_after_substitution sliced_after_substitution origin_after_substitution).
  - intros vis hid bz t fixed IH f. apply cov_fixed. exact (IH f).
  - intros vis hid bz i place f.
    assert (inside : i < total entry_size vis).
    {
      destruct (Nat.lt_ge_cases i (total entry_size vis)) as [inside|outside]; [exact inside|].
      exact (False_rect _ (place (comp_index_outside _ _ outside))).
    }
    assert (kept : sub (place_visible_sub f vis hid) (var i) = var i).
    { apply up_sub_keeps. rewrite total_entry_size_app. lia. }
    rewrite kept. apply cov_carrier. unfold is_place in *.
    change (comp_index (entries (sub_sg (up_sub (total entry_size hid) f) (Sg First vis))) i <> None).
    now rewrite comp_index_substituted_signature.
  - intros vis hid bz b P i m carrier index direction based placed IH f.
    change (cov (place_visible f vis hid) (place_hidden f hid) (place_base f hid bz)
      (gen (sub_sg (place_visible_sub f vis hid) P) i)).
    apply cov_form with (m := m) (b := place_base f hid b).
    + rewrite substituted_signature_entry_size, substitute_entries_direction.
      now apply carrier_at_substituted_entries.
    + now rewrite substituted_signature_entry_size.
    + now destruct P.
    + destruct based as [->| ->]; [now left|now right].
    + exact (IH f).
  - intros vis hid bz t fixed f. apply fixed_over. now apply fixed_in_substituted_entries.
  - intros vis hid bz w some term IH f.
    destruct (star_term_projections_substitution _ _ _ _ term
      (up_sub (total entry_size hid) f)) as [total_eq map_eq].
    change (fixed (place_visible f vis hid) (place_hidden f hid) (place_base f hid bz)
      (sub (place_visible_sub f vis hid) (wk (total entry_size vis) (val_total w)))).
    unfold place_visible_sub. rewrite total_entry_size_app, sub_wk_across, <- total_eq.
    rewrite <- (substitute_entries_size (up_sub (total entry_size hid) f) vis).
    apply fixed_total; [now apply place_base_present|exact (IH f)].
  - intros vis hid Z f.
    change (fixed (place_visible f vis hid) (place_hidden f hid) (Some (sub (up_sub (total entry_size hid) f) Z))
      (sub (place_visible_sub f vis hid) (wk (total entry_size vis) (core Z)))).
    unfold place_visible_sub. rewrite total_entry_size_app, sub_wk_across, core_ambient_substitution.
    rewrite <- (substitute_entries_size (up_sub (total entry_size hid) f) vis).
    apply fixed_core.
  - intros m vis hid bz P entries IH full closed f.
    apply placed_sg; rewrite substitute_entries_direction.
    + exact (IH f).
    + now apply full_entries_substitution.
    + now apply closed_substituted_entries.
  - intros m vis hid bz f. apply no_entries.
  - intros m vis hid bz e es all allIH head headIH f.
    change (all_entries m (place_visible f vis hid) (place_hidden f hid) (place_base f hid bz)
      (place_entries f vis hid (e :: es))).
    rewrite place_entry_sub_cons. apply more_entries; [exact (allIH f)|exact (headIH f)].
  - intros m vis hid bz es enclosed f.
    apply ok_carrier. now apply closed_substituted_entries.
  - intros m vis hid bz es B mode fixed_base IH f.
    change (entry_ok m (place_visible f vis hid) (place_hidden f hid) (place_base f hid bz)
      (place_entries f vis hid (carrier :: es)) (proj (sub (place_entry_sub f vis hid (carrier :: es)) B))).
    rewrite place_entry_sub_cons. apply ok_proj; [exact mode|].
    specialize (IH f).
    change (fixed (place_visible f ((carrier :: es) ++ vis) hid) (place_hidden f hid) (place_base f hid bz)
      (sub (place_entry_sub f vis hid (carrier :: es)) B)) in IH.
    now rewrite place_visible_app, place_entry_sub_cons in IH.
  - intros m vis hid bz es v s mode shape f.
    apply ok_el; [exact mode|].
    destruct es as [|e es]; [contradiction|].
    rewrite place_entry_sub_cons. destruct e; try contradiction.
    + exact shape.
    + now apply place_base_present.
  - intros m vis hid bz es A r closed maps records sides IH target f.
    change (entry_ok m (place_visible f vis hid) (place_hidden f hid) (place_base f hid bz)
      (place_entries f vis hid es) (field (sub_ty (place_entry_sub f vis hid es) A) r)).
    apply ok_field.
    + now apply closed_substituted_entries.
    + now apply of_maps_substitution.
    + rewrite base_type_substitution by exact maps. cbn [fst].
      exact (place_recorded_list f vis hid es _ _ records).
    + rewrite base_type_substitution by exact maps. exact (IH f).
    + rewrite place_el_target, star_type_substitution, base_type_substitution by exact maps.
      cbn [fst]. unfold sub_args. now rewrite length_map.
  - intros m vis hid bz es A r w mode projection earlier f.
    change (entry_ok m (place_visible f vis hid) (place_hidden f hid) (place_base f hid bz)
      (place_entries f vis hid (field A r :: es)) (over (sub (place_entry_sub f vis hid (field A r :: es)) w))).
    pose proof (place_over_last f vis hid (field A r :: es) 1 w) as given.
    rewrite place_entry_sub_cons. apply ok_over; [exact mode|now rewrite place_projection_target|].
    apply given; [|exact earlier]. cbn [total entry_size]. apply le_n_S, Nat.le_0_l.
  - intros m vis hid bz es w r X v s G mode earlier unprojected declaration term IH sign record f.
    change (entry_ok m (place_visible f vis hid) (place_hidden f hid) (place_base f hid bz)
      (place_entries f vis hid es) (over_value (sub_value (place_entry_sub f vis hid es) w) r)).
    apply ok_over_value with (X := X) (v := v) (s := s) (G := G).
    + exact mode.
    + apply place_value_over_declaration; [|exact earlier].
      destruct (declared es) as [[A records] o]. now destruct declaration as [-> _].
    + now apply place_unprojected.
    + exact (place_value_declaration _ _ _ _ _ _ _ _ _ _ term declaration).
    + specialize (IH f). now rewrite place_visible_app in IH.
    + now rewrite value_sign_substitution.
    + rewrite (Logic.proj1 (star_term_projections_substitution _ _ _ _ term _)).
      now apply place_recorded.
  - intros m vis hid bz es w c i r k g A t u v s G mode earlier unprojected declaration family gap inverse records f.
    change (entry_ok m (place_visible f vis hid) (place_hidden f hid) (place_base f hid bz)
      (place_entries f vis hid es)
      (over_cell (sub (place_entry_sub f vis hid es) w) (sub (place_entry_sub f vis hid es) c)
        (sub_args (place_entry_sub f vis hid es) i) r)).
    eapply ok_over_cell with (k := k) (g := g) (A := sub_ty (place_entry_sub f vis hid es) A)
      (t := sub (place_entry_sub f vis hid es) t) (u := sub (place_entry_sub f vis hid es) u)
      (v := v) (s := s) (G := G).
    + exact mode.
    + change (Forall (over_ctx (from_declaration (place_entries f vis hid es)))
        (sub_args (place_entry_sub f vis hid es) (w :: c :: i))).
      unfold sub_args. rewrite Forall_map. eapply Forall_impl; [|exact earlier].
      intros a. apply place_over_declaration. now rewrite declaration.
    + now apply place_unprojected.
    + now apply place_cell_declaration.
    + now rewrite place_el_target.
    + exact gap.
    + unfold sub_args. rewrite length_map. now destruct k, A.
    + exact (place_cell_records f vis hid es k g A t u v s G r declaration family records).
  - intros m vis hid bz es k F G r bs mode closed Fterm FIH Gterm GIH source signs
      last lastIH other otherIH target targetIH boundaries record f.
    change (entry_ok m (place_visible f vis hid) (place_hidden f hid) (place_base f hid bz)
      (place_entries f vis hid es)
      (star_cell k (sub_value (place_entry_sub f vis hid es) F)
        (sub_value (place_entry_sub f vis hid es) G) r
        (map (fun b => (sub (place_entry_sub f vis hid es) (fst b), sub (place_entry_sub f vis hid es) (snd b))) bs))).
    apply ok_star_cell.
    + exact mode.
    + now apply closed_substituted_entries.
    + specialize (FIH f). now rewrite place_visible_app in FIH.
    + specialize (GIH f). now rewrite place_visible_app in GIH.
    + now rewrite (star_term_source_substitution _ _ _ _ Fterm), (star_term_source_substitution _ _ _ _ Gterm), source.
    + now rewrite !value_sign_substitution.
    + intros is_last. rewrite (star_term_source_substitution _ _ _ _ Fterm).
      exact (lastIH is_last f).
    + intros not_last. rewrite (star_term_source_substitution _ _ _ _ Fterm).
      specialize (otherIH not_last f). now rewrite place_visible_app in otherIH.
    + exact (place_star_target f vis hid es bz F G Fterm Gterm targetIH).
    + rewrite length_map. intros mapped. apply boundaries. now intros ->.
    + exact (place_star_record _ _ _ _ _ _ _ _ Fterm Gterm record).
  - intros vis hid bz es w r X v s G earlier unprojected declaration term IH sign record f.
    change (entry_ok AnySignature (place_visible f vis hid) (place_hidden f hid) (place_base f hid bz)
      (place_entries f vis hid es) (over_value_first (sub_value (place_entry_sub f vis hid es) w) r)).
    apply ok_over_value_first with (X := X) (v := v) (s := s) (G := G).
    + apply place_value_over_declaration; [|exact earlier].
      destruct (declared es) as [[A records] o]. now destruct declaration as [-> _].
    + now apply place_unprojected.
    + exact (place_value_declaration _ _ _ _ _ _ _ _ _ _ term declaration).
    + specialize (IH f). now rewrite place_visible_app in IH.
    + now rewrite value_sign_substitution.
    + rewrite (Logic.proj1 (star_term_projections_substitution _ _ _ _ term _)).
      now apply place_recorded.
  - intros vis hid bz es w r k g A t u v s G earlier unprojected declaration family gap records f.
    change (entry_ok AnySignature (place_visible f vis hid) (place_hidden f hid) (place_base f hid bz)
      (place_entries f vis hid es) (over_cell_first (sub (place_entry_sub f vis hid es) w) r)).
    eapply ok_over_cell_first with (k := k) (g := g) (A := sub_ty (place_entry_sub f vis hid es) A)
      (t := sub (place_entry_sub f vis hid es) t) (u := sub (place_entry_sub f vis hid es) u)
      (v := v) (s := s) (G := G).
    + apply place_over_declaration; [now rewrite declaration|exact earlier].
    + now apply place_unprojected.
    + now apply place_cell_declaration.
    + now rewrite place_el_target.
    + exact gap.
    + exact (place_cell_records f vis hid es k g A t u v s G r declaration family records).
  - intros vis hid bz es F G r bs closed Fterm FIH Gterm GIH source signs cov IH target targetIH record f.
    change (entry_ok AnySignature (place_visible f vis hid) (place_hidden f hid) (place_base f hid bz)
      (place_entries f vis hid es)
      (star_cell_first (sub_value (place_entry_sub f vis hid es) F)
        (sub_value (place_entry_sub f vis hid es) G) r
        (map (fun b => (sub (place_entry_sub f vis hid es) (fst b), sub (place_entry_sub f vis hid es) (snd b))) bs))).
    apply ok_star_cell_first.
    + now apply closed_substituted_entries.
    + specialize (FIH f). now rewrite place_visible_app in FIH.
    + specialize (GIH f). now rewrite place_visible_app in GIH.
    + now rewrite (star_term_source_substitution _ _ _ _ Fterm), (star_term_source_substitution _ _ _ _ Gterm), source.
    + now rewrite !value_sign_substitution.
    + rewrite (star_term_source_substitution _ _ _ _ Fterm).
      specialize (IH f). now rewrite place_visible_app in IH.
    + exact (place_star_target f vis hid es bz F G Fterm Gterm targetIH).
    + exact (place_star_record _ _ _ _ _ _ _ _ Fterm Gterm record).
  - intros m vis hid bz es Xs Z mode sources sourceIH target targetIH pure f.
    apply between_any; [exact mode| | |].
    + unfold sub_args. eapply place_forall_map; [exact sourceIH|].
      intros X IH. specialize (IH f). now rewrite place_visible_app in IH.
    + specialize (targetIH f). now rewrite place_visible_app in targetIH.
    + now apply place_not_total.
  - intros m vis hid bz es Xs i mode sources sourceIH carrier f.
    change (between m (place_visible f vis hid) (place_hidden f hid) (place_base f hid bz)
      (place_entries f vis hid es) (sub_args (place_entry_sub f vis hid es) Xs)
      (sub (place_entry_sub f vis hid es) (var i))).
    rewrite place_entry_sub_var by (now apply carrier_at_inside).
    apply between_first; [exact mode| |].
    + unfold sub_args. eapply place_forall_map; [exact sourceIH|].
      intros X IH. specialize (IH f). now rewrite place_visible_app in IH.
    + unfold place_entries. now apply carrier_at_substituted_entries.
  - intros m vis hid bz es Ks X Ks' Z mode before beforeIH source sourceIH after afterIH
      target targetIH pure f.
    change (between m (place_visible f vis hid) (place_hidden f hid) (place_base f hid bz)
      (place_entries f vis hid es) (sub_args (place_entry_sub f vis hid es) (Ks ++ X :: Ks'))
      (sub (place_entry_sub f vis hid es) Z)).
    unfold sub_args. rewrite map_app. cbn [map].
    apply between_last; [exact mode| |exact (sourceIH f)| | |].
    + eapply place_forall_map; [exact beforeIH|].
      intros Y IH. specialize (IH f). now rewrite place_visible_app in IH.
    + eapply place_forall_map; [exact afterIH|].
      intros Y IH. specialize (IH f). now rewrite place_visible_app in IH.
    + specialize (targetIH f). now rewrite place_visible_app in targetIH.
    + now apply place_not_total.
  - intros vis hid bz es i carrier f.
    change (from_carrier (place_visible f vis hid) (place_hidden f hid) (place_base f hid bz)
      (place_entries f vis hid es) (sub (place_entry_sub f vis hid es) (var i))).
    rewrite place_entry_sub_var by now apply carrier_at_inside.
    apply from_X. unfold place_entries. now apply carrier_at_substituted_entries.
  - intros vis hid bz es i N P n x flip g carrier gap fixedN NIH fixedP PIH fixedn nIH f.
    change (from_carrier (place_visible f vis hid) (place_hidden f hid) (place_base f hid bz)
      (place_entries f vis hid es) (gen (sub_sg (place_entry_sub f vis hid es)
        (comma_ob_sg flip g N (var i) P n x)) 0)).
    rewrite comma_ob_sg_ambient_substitution, place_entry_sub_var by now apply carrier_at_inside.
    apply from_XN; [|exact gap| | |].
    + unfold place_entries. now apply carrier_at_substituted_entries.
    + specialize (NIH f). now rewrite place_visible_app in NIH.
    + specialize (PIH f). now rewrite place_visible_app in PIH.
    + specialize (nIH f). now rewrite place_visible_app in nIH.
  - intros vis hid bz es i N F x M G flip r carrier absent fixedN NIH familyF FIH familyG GIH f.
    change (from_carrier (place_visible f vis hid) (place_hidden f hid) (place_base f hid bz)
      (place_entries f vis hid es) (gen (sub_sg (place_entry_sub f vis hid es)
        (star_comma_sg flip N (var i) F x M G r)) 0)).
    rewrite star_comma_sg_ambient_substitution, place_entry_sub_var by now apply carrier_at_inside.
    apply from_XN_star.
    + unfold place_entries. now apply carrier_at_substituted_entries.
    + destruct x as [x|]; [discriminate|]. intros _.
      rewrite (absent eq_refl). now apply place_entry_sub_var, carrier_at_inside.
    + specialize (NIH f). now rewrite place_visible_app in NIH.
    + specialize (FIH f). now rewrite place_visible_app in FIH.
    + specialize (GIH f). now rewrite place_visible_app in GIH.
  - intros vis hid bz N P n fixed f. apply fixed_map_over. now apply fixed_in_substituted_entries.
  - intros vis hid bz w some term IH k f.
    pose proof (star_term_source_substitution _ _ _ _ term (up_sub (total entry_size hid) f)) as source.
    destruct (star_term_projections_substitution _ _ _ _ term (up_sub (total entry_size hid) f)) as [total_eq map_eq].
    unfold fixed_map_after_substitution, place_visible_sub, k. rewrite total_entry_size_app, !sub_wk_across.
    rewrite <- total_eq, <- source, <- map_eq.
    rewrite <- (substitute_entries_size (up_sub (total entry_size hid) f) vis).
    apply fixed_map_total; [now apply place_base_present|exact (IH f)].
  - intros vis hid bz S t N F family IH f. apply pulled_ok. exact (IH f).
  - intros vis hid bz N F family IH f. apply itself_ok. exact (IH f).
  - intros vis hid bz Z P m mode base baseIH placement IH over slice sliceIH f.
    set (delta := place_visible_sub f vis hid).
    specialize (IH f).
    change (placed m [] (place_hidden f (vis ++ hid)) (Some (sub delta Z)) (sub_sg delta P)) in IH.
    pose proof (sliceIH f (sliced_nil _ _ _)) as sliced'.
    change (sliced (place_hidden f (vis ++ hid)) (sub delta Z) []
      (substitute_entries delta (entries P))) in sliced'.
    rewrite <- substitute_entries_direction in sliced'.
    assert (hidden_concat : place_hidden f (vis ++ hid) = place_visible f vis hid ++ place_hidden f hid).
    { apply substitute_entries_app. }
    change (star_term (place_visible f vis hid) (place_hidden f hid) (place_base f hid bz)
      (structure (sub delta Z) (sub_sg delta P))).
    apply structure_ok with (m := m).
    + now destruct P.
    + destruct baseIH as [cov covIH | base_eq ignored].
      * left. exact (covIH f).
      * right. destruct bz as [B|]; [|discriminate].
        cbn [option_map] in base_eq. injection base_eq as <-.
        unfold place_base, place_visible, delta, place_visible_sub.
        rewrite substitute_entries_size, total_entry_size_app, sub_wk_across. reflexivity.
    + now rewrite <- hidden_concat.
    + rewrite substitute_entries_direction. now apply over_core_substituted_entries.
    + now rewrite <- hidden_concat.
  - intros vis hid bz N v s G fixed parts size f.
    apply family_over.
    + now apply fixed_in_substituted_entries.
    + change (Forall (over_ctx (total entry_size (place_visible f vis hid ++ place_hidden f hid)))
        (sub_args (place_visible_sub f vis hid) G)).
      unfold place_visible, place_hidden. rewrite <- substitute_entries_app, substitute_entries_size.
      unfold sub_args. rewrite Forall_map. eapply Forall_impl; [|exact parts].
      intros t. apply over_ctx_ambient_substitution.
    + change (length (sub_args (place_visible_sub f vis hid) G) = fib_size).
      unfold sub_args. now rewrite length_map.
  - intros vis hid bz i F found f.
    destruct (protected_el_substitution f _ _ _ found) as [kept family].
    unfold family_after_substitution, place_visible_sub. rewrite kept, family. apply family_el.
    unfold place_visible, place_hidden. now rewrite <- substitute_entries_app, el_of_substituted_entries.
  - intros vis hid bz w some term IH k f.
    pose proof (star_term_source_substitution _ _ _ _ term (up_sub (total entry_size hid) f)) as source.
    unfold family_after_substitution, place_visible_sub, k. rewrite total_entry_size_app, sub_wk_across, <- source.
    change (family_ok (place_visible f vis hid) (place_hidden f hid) (place_base f hid bz)
      (wk (total entry_size vis) (val_source (sub_value (up_sub (total entry_size hid) f) w)))
      (Val (sub_value (up_sub (total entry_size vis + total entry_size hid) f) (wkv (total entry_size vis) w)))).
    rewrite sub_weakened_value.
    rewrite <- (substitute_entries_size (up_sub (total entry_size hid) f) vis).
    apply family_value; [now apply place_base_present|exact (IH f)].
  - intros hid Z vis f _. apply lies_core_substitution_step.
  - intros hid Z vis S_ q core source projection f _. now apply lies_fixed_substitution_step.
  - intros hid Z vis i A carrier _ _ f frame.
    now apply lies_carrier_substitution_step.
  - intros hid Z vis i F q found source sourceIH f frame.
    exact (lies_el_substitution_step f hid Z vis i F q found (sourceIH f frame)).
  - intros hid Z vis E p origin originIH k f _.
    exact (lies_value_substitution_step f hid Z vis E p (originIH f)).
  - intros hid Z vis flip S_ k q source sourceIH f frame.
    exact (lies_disk_substitution_step f hid Z vis flip S_ k q (sourceIH f frame)).
  - intros hid Z vis P over placement placementIH slice sliceIH f frame.
    apply lies_structure_substitution_step; [exact over| |].
    + destruct P. exact (placementIH f).
    + rewrite substitute_entries_direction. exact (sliceIH f frame).
  - intros hid Z vis flip g N X P n x q source sourceIH data dataIH S_ f frame.
    unfold S_. apply lies_comma_substitution_from_fibre; [exact (sourceIH f frame)|].
    destruct dataIH as [fixed fixed_unit|fibre_data fibre]; [now left|].
    destruct fibre as [base base_unit rest tail]. destruct tail as [same same_unit original fibreIH].
    right. repeat split; [exact base|exact same|exact (fibreIH f frame)].
  - intros hid Z vis flip N X F x M G r q source sourceIH fixed S_ f frame.
    exact (lies_star_comma_substitution_step f hid Z vis flip N X F x M G r q (sourceIH f frame) fixed).
  - intros hid Z vis S_ q source sourceIH f frame.
    exact (over_one_substitution_step f hid Z vis S_ q (sourceIH f frame)).
  - intros hid Z vis flip S_ k q source sourceIH f frame.
    exact (over_disk_substitution_step f hid Z vis flip S_ k q (sourceIH f frame)).
  - intros hid Z vis f _. apply sliced_nil.
  - intros hid Z vis es p tail tailIH C projection f frame.
    exact (slice_carrier_after _ _ _ _ _ _ (tailIH f frame) projection).
  - intros hid Z vis es e shape tail tailIH f frame.
    exact (slice_star_after _ _ _ _ _ _ (tailIH f frame) shape).
  - intros hid Z vis es A r Xs i q q' w tail tailIH base carrier sources sourcesIH target targetIH right f frame.
    pose proof (tailIH f frame) as tail'.
    pose proof (visible_slice_append _ _ _ _ _ frame tail') as extended.
    pose proof (sourcesIH f extended) as sources'.
    pose proof (targetIH f extended) as target'.
    unfold substituted_list_over in sources'. unfold substituted_lies_over in target'.
    rewrite place_visible_app in sources', target'.
    eapply slice_first_after; [exact tail'| |exact base|exact carrier|exact sources'|exact target'|exact right].
    exact (slice_base_type_maps _ _ _ _ _ _ _ base sources).
  - intros hid Z vis es A r Xs T q tail tailIH base fixed sources sourcesIH f frame.
    pose proof (tailIH f frame) as tail'.
    pose proof (sourcesIH f (visible_slice_append _ _ _ _ _ frame tail')) as sources'.
    unfold substituted_list_over in sources'. rewrite place_visible_app in sources'.
    eapply slice_fixed_after; [exact tail'| |exact base|exact fixed|exact sources'].
    exact (slice_base_type_maps _ _ _ _ _ _ _ base sources).
  - intros hid Z vis es A r r' Xs T q q' w tail tailIH base sources sourcesIH target targetIH C right c f frame.
    pose proof (tailIH f frame) as tail'.
    pose proof (visible_slice_append _ _ _ _ _ frame tail') as extended.
    pose proof (sourcesIH f extended) as sources'.
    pose proof (targetIH f extended) as target'.
    unfold substituted_list_over in sources'. unfold substituted_lies_over in target'.
    rewrite place_visible_app in sources', target'.
    eapply slice_last_after; [exact tail'| |exact base|exact sources'|exact target'|exact right].
    exact (slice_base_type_maps _ _ _ _ _ _ _ base sources).
  - intros hid Z vis es k F G r bs q tail tailIH value valueIH source sourceIH f frame.
    pose proof (tailIH f frame) as tail'.
    pose proof (sourceIH f (visible_slice_append _ _ _ _ _ frame tail')) as source'.
    pose proof (valueIH f) as value'.
    unfold substituted_lies_over in source'. rewrite place_visible_app in source', value'.
    eapply slice_cone_after; [exact tail'|exact value|exact value'|exact source'].
  - intros hid Z i F found f. now apply slice_origin_el_substitution_step.
  - intros hid Z B P term IH f g.
    assert (over : over_core B (entries P)) by now inversion term.
    rewrite <- (structure_source_substitution g B P over).
    change (slice_value_origin (place_hidden f hid) (sub g Z)
      (val_source (structure (sub g B) (sub_sg g P))) (gen (sub_sg g P) 0) (gen (sub_sg g P) 1)).
    apply slice_origin_structure. exact (IH f).
  - intros hid Z S_ t N E p source sourceIH f g.
    unfold pull. change (slice_value_origin (place_hidden f hid) (sub g Z) (sub g S_)
      (gen (sub_sg g (pull_sg E S_ N p t)) 0) (gen (sub_sg g (pull_sg E S_ N p t)) 2)).
    rewrite subst_pull_sg. apply slice_origin_pull.
    destruct sourceIH as [original IH | original _].
    + left. exact (IH f).
    + right. destruct original as (base & total & map).
      unfold place_hidden. rewrite substitute_entries_size.
      repeat split; now apply over_ctx_ambient_substitution.
Qed.

Theorem aligned_slice_ambient_transport_holds : aligned_slice_ambient_transport.
Proof.
  intros f m hid Z P _ _ _ slice _.
  destruct placement_and_slices_ambient_transport as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & transport & _).
  specialize (transport hid Z [] _ slice f (sliced_nil _ _ _)).
  rewrite substitute_entries_direction. exact transport.
Qed.

Theorem placement_ambient_transport :
  (forall vis hid bz t, cov vis hid bz t -> cov_after_substitution vis hid bz t) /\
  (forall vis hid bz t, fixed vis hid bz t -> fixed_after_substitution vis hid bz t) /\
  (forall m vis hid bz P, placed m vis hid bz P -> placed_after_substitution m vis hid bz P) /\
  (forall m vis hid bz es, all_entries m vis hid bz es -> entries_after_substitution m vis hid bz es) /\
  (forall m vis hid bz es e, entry_ok m vis hid bz es e -> entry_after_substitution m vis hid bz es e) /\
  (forall m vis hid bz es Xs Z, between m vis hid bz es Xs Z -> between_after_substitution m vis hid bz es Xs Z) /\
  (forall vis hid bz es t, from_carrier vis hid bz es t -> carrier_source_after_substitution vis hid bz es t) /\
  (forall vis hid bz N P n, fixed_map vis hid bz N P n -> fixed_map_after_substitution vis hid bz N P n) /\
  (forall vis hid bz w, star_term vis hid bz w -> star_term_after_substitution vis hid bz w) /\
  (forall vis hid bz N F, family_ok vis hid bz N F -> family_after_substitution vis hid bz N F).
Proof.
  destruct placement_and_slices_ambient_transport as (covariance & fixedness & placement & entries & entry & boundaries & carrier & maps & values & families & _).
  repeat first [assumption | split].
Qed.

Local Lemma substitute_entries_zero_lift f es :
  substitute_entries (up_sub 0 f) es = substitute_entries f es.
Proof.
  apply substitute_entries_ext. intro i.
  change (up_sub 0 f (0 + i) = f i). now rewrite up_sub_shift, wk_zero.
Qed.

Theorem covariance_and_star_terms_ambient :
  (forall f es t, cov es [] None t ->
    cov (substitute_entries f es) [] None (sub (up_sub (total entry_size es) f) t)) /\
  (forall f es w, star_term es [] None w ->
    star_term (substitute_entries f es) [] None (sub_value (up_sub (total entry_size es) f) w)).
Proof.
  destruct placement_ambient_transport as (covariance & _ & _ & _ & _ & _ & _ & _ & values & _).
  split.
  - intros f es t valid. pose proof (covariance _ _ _ _ valid f) as result.
    change (cov (substitute_entries (up_sub 0 f) es) [] None
      (sub (up_sub (total entry_size (es ++ [])) f) t)) in result.
    now rewrite app_nil_r, substitute_entries_zero_lift in result.
  - intros f es w valid. pose proof (values _ _ _ _ valid f) as result.
    change (star_term (substitute_entries (up_sub 0 f) es) [] None
      (sub_value (up_sub (total entry_size (es ++ [])) f) w)) in result.
    now rewrite app_nil_r, substitute_entries_zero_lift in result.
Qed.

Theorem first_or_last_ambient_substitution f P :
  first_or_last P -> first_or_last (sub_sg f P).
Proof.
  destruct placement_ambient_transport as (_ & _ & placement & _).
  assert (unlift : forall i, up_sub 0 f i = f i).
  { intro i. change (up_sub 0 f (0 + i) = f i). now rewrite up_sub_shift, wk_zero. }
  assert (image : sub_sg (up_sub 0 f) P = sub_sg f P).
  { pose proof (RenamingSyntax.sub_ty_ext (maps [] (gen P 0)) _ _ unlift) as same.
    now injection same. }
  assert (base_image : forall Z, sub (up_sub 0 f) Z = sub f Z).
  { intro Z. pose proof (RenamingSyntax.sub_ty_ext (maps [] Z) _ _ unlift) as same.
    now injection same. }
  assert (image_mode : mode_of (sub_sg f P) = mode_of P) by (now destruct P).
  intros [ordinary|Z placed_slice over_Z slice].
  - apply ordinary_signature. rewrite image_mode, <- image.
    exact (placement _ _ _ _ _ ordinary f).
  - pose proof (placement _ _ _ _ _ placed_slice f) as placed_image.
    pose proof (aligned_slice_ambient_transport_holds f _ [] Z P eq_refl
      placed_slice over_Z slice placed_image) as slice_image.
    change (placed (mode_of P) [] [] (Some (sub (up_sub 0 f) Z)) (sub_sg (up_sub 0 f) P))
      in placed_image.
    change (sliced [] (sub (up_sub 0 f) Z) [] (entries (sub_sg (up_sub 0 f) P)))
      in slice_image.
    rewrite image, base_image in placed_image, slice_image.
    apply (core_slice_signature _ (sub f Z)).
    + now rewrite image_mode.
    + rewrite substitute_entries_direction. now apply over_core_substituted_entries.
    + exact slice_image.
Qed.

Theorem any_signature_ambient_substitution f P :
  any_signature P -> any_signature (sub_sg f P).
Proof.
  destruct placement_ambient_transport as (_ & _ & _ & all & _).
  intros [entries_ok tail_full]. unfold any_signature.
  rewrite substitute_entries_direction. split.
  - destruct entries_ok as [entries_ok | [Z [entries_ok over_Z]]].
    + left. pose proof (all _ _ _ _ _ entries_ok f) as result.
      change (all_entries AnySignature [] [] None (substitute_entries (up_sub 0 f) (entries P))) in result.
      now rewrite substitute_entries_zero_lift in result.
    + right. exists (sub f Z). split; [|now apply over_core_substituted_entries].
      pose proof (all _ _ _ _ _ entries_ok f) as result.
      change (all_entries AnySignature [] [] (Some (sub (up_sub 0 f) Z))
        (substitute_entries (up_sub 0 f) (entries P))) in result.
      assert (unlift : forall i, up_sub 0 f i = f i).
      { intro i. change (up_sub 0 f (0 + i) = f i). now rewrite up_sub_shift, wk_zero. }
      pose proof (RenamingSyntax.sub_ty_ext (maps [] Z) _ _ unlift) as same.
      injection same as base_image.
      change (sub (up_sub 0 f) Z = sub f Z) in base_image.
      now rewrite base_image, substitute_entries_zero_lift in result.
  - destruct (entries P) as [|e es]; [exact I|].
    rewrite substitute_entries_cons. now apply full_entries_substitution.
Qed.
