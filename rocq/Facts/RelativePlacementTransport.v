(* Transport actual placement through replacement at a declaration boundary. *)
From Stdlib Require Import List Lia.
From CaTTExp.Kernel Require Import Places.
From CaTTExp.Facts Require Import CarrierProjectionStep DiskProjectionSubstitution NaturalityAmbient
  OrdinaryMorphismFormation PasteSubstitution PlacesAmbientComma PlacesAmbientFamilies PlacesAmbientFrame
  PlacesAmbientPlacement PlacesAmbientSliceSyntax PlacesAmbientSyntax PlacesAmbientTransportInputs
  PostcompositionSubstitution PullConeSubstitution RelativeElFamily RelativePlaceLookup RelativePlacementFrame RelativePlacementViews
  RenamingSyntax SliceProjectionSteps SourceMap SourceSubstitution StructureSourceSubstitution Substitution.
Import ListNotations.

Section Transport.
Context (removed pad : list entry).
Hypothesis removed_safe : el_lookup_neutral removed.
Hypothesis pad_safe : detached_prefix pad.

Local Abbreviation lift es f := (up_sub (total entry_size es) f).
Local Abbreviation Es := substitute_entries.
Local Abbreviation ins := (placement_replacement removed pad).
Local Definition cov_image vis hid bz t :=
  forall f vis' hid' bz', ins f vis hid bz vis' hid' bz' -> cov vis' hid' bz' (sub f t).
Local Definition fixed_image vis hid bz t :=
  forall f vis' hid' bz', ins f vis hid bz vis' hid' bz' -> fixed vis' hid' bz' (sub f t).
Local Definition placed_image m vis hid bz P :=
  forall f vis' hid' bz', ins f vis hid bz vis' hid' bz' -> placed m vis' hid' bz' (sub_sg f P).
Local Definition entries_image m vis hid bz es :=
  forall f vis' hid' bz', ins f vis hid bz vis' hid' bz' -> all_entries m vis' hid' bz' (Es f es).
Local Definition entry_image m vis hid bz es e :=
  detached_prefix es ->
  forall f vis' hid' bz', ins f vis hid bz vis' hid' bz' ->
    entry_ok m vis' hid' bz' (Es f es) (sub_entry (lift es f) e).
Local Definition between_image m vis hid bz es Xs Z :=
  detached_prefix es ->
  forall f vis' hid' bz', ins f vis hid bz vis' hid' bz' ->
    between m vis' hid' bz' (Es f es) (sub_args (lift es f) Xs) (sub (lift es f) Z).
Local Definition carrier_image vis hid bz es t :=
  detached_prefix es ->
  forall f vis' hid' bz', ins f vis hid bz vis' hid' bz' ->
    from_carrier vis' hid' bz' (Es f es) (sub (lift es f) t).
Local Definition fixed_map_image vis hid bz N P n :=
  forall f vis' hid' bz', ins f vis hid bz vis' hid' bz' ->
    fixed_map vis' hid' bz' (sub f N) (sub f P) (sub f n).
Local Definition star_image vis hid bz w :=
  forall f vis' hid' bz', ins f vis hid bz vis' hid' bz' -> star_term vis' hid' bz' (sub_value f w).
Local Definition family_image vis hid bz N F :=
  forall f vis' hid' bz', ins f vis hid bz vis' hid' bz' -> family_ok vis' hid' bz' (sub f N) (sub_fam f F).

Local Definition slice_frame hid Z vis f vis' hid' Z' :=
  (exists g, (forall i, f i = lift vis g i) /\ Z' = sub g Z /\ Es g vis = vis') /\
  ins f vis hid (Some Z) vis' hid' (Some Z') /\
  detached_prefix vis /\ sliced hid' Z' [] vis'.
Local Definition lies_image hid Z vis S_ q :=
  forall f vis' hid' Z', slice_frame hid Z vis f vis' hid' Z' ->
    lies_over hid' Z' vis' (sub f S_) (sub f q).
Local Definition list_image hid Z vis Xs q :=
  forall f vis' hid' Z', slice_frame hid Z vis f vis' hid' Z' ->
    list_over hid' Z' vis' (sub_args f Xs) (sub f q).
Local Definition slice_image hid Z vis es :=
  detached_prefix es ->
  forall f vis' hid' Z', slice_frame hid Z vis f vis' hid' Z' ->
    sliced hid' Z' vis' (Es f es).
Local Definition origin_image hid Z N E p :=
  forall f hid' Z', ins f [] hid (Some Z) [] hid' (Some Z') ->
    slice_value_origin hid' Z' (sub f N) (sub f E) (sub f p) \/
    (exists i, N = var i /\
      over_ctx (total entry_size hid') (sub f N) /\
      over_ctx (total entry_size hid') (sub f E) /\
      over_ctx (total entry_size hid') (sub f p)).

Local Lemma replacement_star_below f vis hid bz vis' hid' bz' w :
  ins f vis hid bz vis' hid' bz' ->
  star_term [] hid bz w -> star_image [] hid bz w ->
  exists g, star_term [] hid' bz' (sub_value g w) /\
    bz' = option_map (sub g) bz /\
    (forall i, f (total entry_size vis + i) = wk (total entry_size vis') (g i)).
Proof.
  intros frame original IH.
  destruct (placement_replacement_under_visible _ _ _ _ _ _ _ _ _ frame)
    as (g & [(-> & -> & same)|hidden] & base & shift).
  - exists g. repeat split; try assumption.
    pose proof traverse_identity as (_ & _ & _ & _ & entry_identity & _).
    pose proof (entry_identity (over_value w None) g same) as value_identity.
    change (over_value (sub_value g w) None = over_value w None) in value_identity.
    now injection value_identity as ->.
  - exists g. repeat split; try assumption. now apply IH.
Qed.

Local Lemma placement_forall_image (P Q R : tm -> Prop) f xs (origin : Forall P xs) :
  Forall_all tm P (fun x _ => Q x) xs origin ->
  (forall x, Q x -> R (sub f x)) -> Forall R (sub_args f xs).
Proof. intros all each. induction all; cbn [sub_args map]; constructor; auto. Qed.

Local Lemma placement_recorded_list f es Xs rs :
  Forall2 (recorded es) Xs rs ->
  Forall2 (recorded (Es f es)) (sub_args (lift es f) Xs) rs.
Proof.
  induction 1; cbn [sub_args map]; constructor; auto using recorded_substituted_entries.
Qed.

Local Lemma from_declaration_substitution f es :
  from_declaration (Es f es) = from_declaration es.
Proof.
  unfold from_declaration. rewrite declared_substituted_entries.
  now destruct (declared es) as [[A rs] o].
Qed.

Local Lemma over_ctx_declaration f es t :
  fst (fst (declared es)) <> star ->
  over_ctx (from_declaration es) t ->
  over_ctx (from_declaration (Es f es)) (sub (lift es f) t).
Proof.
  intros proper [u <-]. pose proof (declaration_inside _ proper) as inside.
  rewrite from_declaration_substitution.
  replace (total entry_size es) with
    (from_declaration es + (total entry_size es - from_declaration es)) by lia.
  rewrite sub_wk_across. now eexists.
Qed.

Local Lemma value_over_ctx_declaration f es w :
  fst (fst (declared es)) <> star ->
  value_over_ctx (from_declaration es) w ->
  value_over_ctx (from_declaration (Es f es)) (sub_value (lift es f) w).
Proof.
  intros proper [u <-]. pose proof (declaration_inside _ proper) as inside.
  rewrite from_declaration_substitution.
  replace (total entry_size es) with
    (from_declaration es + (total entry_size es - from_declaration es)) by lia.
  rewrite sub_weakened_value. now eexists.
Qed.

Local Lemma unprojected_substitution f es :
  (match es with field A _ :: rest => proj_of rest (target_of A) = None | _ => True end) ->
  match Es f es with field A _ :: rest => proj_of rest (target_of A) = None | _ => True end.
Proof.
  destruct es as [|e es]; [intro; exact I|].
  rewrite substitute_entries_cons. destruct e; try exact id.
  apply target_projection_of_substituted_entries.
Qed.

Local Lemma cell_declaration_substitution f es k g A t u :
  fst (fst (declared es)) = cell k g A t u ->
  fst (fst (declared (Es f es))) = cell k g (sub_ty (lift es f) A)
    (sub (lift es f) t) (sub (lift es f) u).
Proof.
  rewrite declared_substituted_entries. destruct (declared es) as [[B rs] o].
  cbn [fst]. now intros ->.
Qed.

Local Lemma star_value_declaration_substitution f es vis hid bz w X v s G :
  star_term (es ++ vis) hid bz w ->
  (let '(A, _, _) := declared es in A = maps [val_source w] (var X) /\ el_of es X = Some (Fam v s G)) ->
  let '(A, _, _) := declared (Es f es) in
  A = maps [val_source (sub_value (lift es f) w)] (var X) /\ el_of (Es f es) X = Some (Fam v s G).
Proof.
  intros term declaration. rewrite declared_substituted_entries.
  destruct (declared es) as [[A rs] o]. destruct declaration as [-> found].
  split; [|now rewrite el_of_substituted_entries].
  rewrite (star_term_source_substitution _ _ _ _ term).
  change (maps [sub (lift es f) (val_source w)] (lift es f X) =
    maps [sub (lift es f) (val_source w)] (var X)).
  destruct (protected_el_substitution f es X (Fam v s G) found) as [kept _].
  exact (f_equal (maps [sub (lift es f) (val_source w)]) kept).
Qed.

Local Lemma star_target_substitution f F G vis hid bz :
  star_term vis hid bz F -> star_term vis hid bz G ->
  val_total (snd (star_ends (sub_value f F) (sub_value f G))) =
    sub f (val_total (snd (star_ends F G))).
Proof.
  intros left right.
  assert (ends : snd (star_ends (sub_value f F) (sub_value f G)) = sub_value f (snd (star_ends F G))).
  { unfold star_ends, star_sign. rewrite !value_sign_substitution.
    destruct (value_sign F) as [[[] s]|], (value_sign G) as [[[] s']|]; reflexivity. }
  assert (term : star_term vis hid bz (snd (star_ends F G))).
  { unfold star_ends. now destruct (star_sign F G). }
  rewrite ends. exact (Logic.proj1 (star_term_projections_substitution _ _ _ _ term f)).
Qed.

Local Lemma star_record_substitution f es vis hid bz F G r :
  star_term (es ++ vis) hid bz F -> star_term (es ++ vis) hid bz G ->
  recorded es (val_total (fst (star_ends F G))) r ->
  recorded (Es f es) (val_total (fst (star_ends (sub_value (lift es f) F) (sub_value (lift es f) G)))) r.
Proof.
  intros left right record. rewrite place_star_ends.
  assert (term : star_term (es ++ vis) hid bz (fst (star_ends F G))).
  { unfold star_ends. now destruct (star_sign F G). }
  rewrite (Logic.proj1 (star_term_projections_substitution _ _ _ _ term _)).
  now apply recorded_substituted_entries.
Qed.

Local Lemma slice_frame_extend hid Z vis f vis' hid' Z' es :
  slice_frame hid Z vis f vis' hid' Z' -> detached_prefix es ->
  sliced hid' Z' vis' (Es f es) ->
  slice_frame hid Z (es ++ vis) (lift es f) (Es f es ++ vis') hid' Z'.
Proof.
  intros ((g & agree & -> & <-) & frame & safe_vis & visible) safe_es prefix.
  split.
  - exists g. split.
    + intro i. rewrite total_entry_size_app, <- up_sub_nested.
      unfold up_sub. now rewrite agree.
    + split; [reflexivity|]. rewrite substitute_entries_app.
      now rewrite (substitute_entries_ext _ _ es agree).
  - split; [now apply placement_replacement_under|].
    split; [now apply detached_prefix_append|now apply sliced_append_visible].
Qed.

Local Lemma slice_frame_core hid Z vis f vis' hid' Z' :
  slice_frame hid Z vis f vis' hid' Z' ->
  sub f (core_at vis Z) = core_at vis' Z'.
Proof.
  intros ((g & agree & -> & <-) & _).
  rewrite (SourceSubstitution.sub_agree _ _ _ agree).
  apply core_at_substituted_entries.
Qed.

Local Lemma slice_frame_keeps hid Z vis f vis' hid' Z' i :
  slice_frame hid Z vis f vis' hid' Z' ->
  i < total entry_size vis -> f i = var i.
Proof.
  intros ((g & agree & _) & _) inside. rewrite agree.
  now apply up_sub_keeps.
Qed.

Local Lemma cons_detached_tail e es :
  detached_prefix (e :: es) -> detached_prefix es.
Proof.
  destruct es as [|a es]; [intros; exact I|].
  exact (Logic.proj1 (detached_prefix_nonempty_suffix [e] (a :: es) ltac:(discriminate))).
Qed.

Local Lemma slice_core_at_local f es vis Z g :
  (forall i, f i = lift vis g i) ->
  sub (lift es f) (core_at (es ++ vis) Z) = core_at (Es f es ++ Es g vis) (sub g Z).
Proof.
  intros agree.
  rewrite (substitute_entries_ext _ _ es agree), <- substitute_entries_app.
  rewrite <- core_at_substituted_entries.
  apply SourceSubstitution.sub_agree. intro i.
  rewrite total_entry_size_app, <- up_sub_nested. unfold up_sub. now rewrite agree.
Qed.

Local Lemma placement_replacement_family :
  (forall vis hid bz t, cov vis hid bz t -> cov_image vis hid bz t) /\
  (forall vis hid bz t, fixed vis hid bz t -> fixed_image vis hid bz t) /\
  (forall m vis hid bz P, placed m vis hid bz P -> placed_image m vis hid bz P) /\
  (forall m vis hid bz es, all_entries m vis hid bz es -> entries_image m vis hid bz es) /\
  (forall m vis hid bz es e, entry_ok m vis hid bz es e -> entry_image m vis hid bz es e) /\
  (forall m vis hid bz es Xs Z, between m vis hid bz es Xs Z -> between_image m vis hid bz es Xs Z) /\
  (forall vis hid bz es t, from_carrier vis hid bz es t -> carrier_image vis hid bz es t) /\
  (forall vis hid bz N P n, fixed_map vis hid bz N P n -> fixed_map_image vis hid bz N P n) /\
  (forall vis hid bz w, star_term vis hid bz w -> star_image vis hid bz w) /\
  (forall vis hid bz N F, family_ok vis hid bz N F -> family_image vis hid bz N F) /\
  (forall hid Z vis S_ q, lies_over hid Z vis S_ q -> lies_image hid Z vis S_ q) /\
  (forall hid Z vis Xs q, list_over hid Z vis Xs q -> list_image hid Z vis Xs q) /\
  (forall hid Z vis es, sliced hid Z vis es -> slice_image hid Z vis es) /\
  (forall hid Z N E p, slice_value_origin hid Z N E p -> origin_image hid Z N E p).
Proof.
  apply (ambient_placement_ind cov_image fixed_image placed_image entries_image entry_image
    between_image carrier_image fixed_map_image star_image family_image lies_image list_image slice_image origin_image).
  - intros vis hid bz t fixed IH f vis' hid' bz' frame. now apply cov_fixed, IH.
  - intros vis hid bz i place f vis' hid' bz' frame.
    change (cov vis' hid' bz' (f i)).
    destruct (placement_replacement_place _ _ _ _ _ _ _ _ _ _ frame place) as [(j & moved & selected) | erased].
    + rewrite moved. now apply cov_carrier.
    + rewrite erased. apply cov_fixed, fixed_over. exists top. reflexivity.
  - intros vis hid bz P i m carrier index direction placed IH f vis' hid' bz' frame.
    change (cov vis' hid' bz' (gen (sub_sg f P) i)).
    apply cov_form with (m := m).
    + rewrite substituted_signature_entry_size, substitute_entries_direction.
      now apply carrier_at_substituted_entries.
    + now rewrite substituted_signature_entry_size.
    + now destruct P.
    + now apply IH.
  - intros vis hid bz t fixed f vis' hid' bz' frame.
    apply fixed_over. eapply placement_replacement_over_ctx; eassumption.
  - intros vis hid bz w some term IH f vis' hid' bz' frame.
    destruct (replacement_star_below _ _ _ _ _ _ _ _ frame term IH)
      as (g & star & base & shift).
    change (fixed vis' hid' bz' (sub f (wk (total entry_size vis) (val_total w)))).
    rewrite (weaken_through_replacement _ _ _ _ _ shift).
    rewrite <- (Logic.proj1 (star_term_projections_substitution _ _ _ _ term g)).
    apply fixed_total; [eapply placement_replacement_base_present; eassumption|exact star].
  - intros vis hid Z f vis' hid' bz' frame.
    destruct (placement_replacement_under_visible _ _ _ _ _ _ _ _ _ frame)
      as (g & _ & base & shift).
    cbn [option_map] in base. rewrite base.
    change (fixed vis' hid' (Some (sub g Z)) (sub f (wk (total entry_size vis) (core Z)))).
    rewrite (weaken_through_replacement _ _ _ _ _ shift), core_ambient_substitution.
    apply fixed_core.
  - intros m vis hid bz P entries IH full closed f vis' hid' bz' frame.
    apply placed_sg; rewrite substitute_entries_direction.
    + now apply IH.
    + now apply full_entries_substitution.
    + now apply closed_substituted_entries.
  - intros m vis hid bz f vis' hid' bz' frame. apply no_entries.
  - intros m vis hid bz e es all allIH head headIH f vis' hid' bz' frame.
    change (all_entries m vis' hid' bz' (Es f (e :: es))). rewrite substitute_entries_cons.
    apply more_entries; [now apply allIH|].
    apply headIH; [eapply placed_entries_detached; exact all|exact frame].
  - intros m vis hid bz es closed safe f vis' hid' bz' frame. apply ok_carrier. now apply closed_substituted_entries.
  - intros m vis hid bz es B mode fixed IH safe f vis' hid' bz' frame.
    rewrite substitute_entries_cons. apply ok_proj; [exact mode|].
    apply IH.
    change (ins (lift (carrier :: es) f) ((carrier :: es) ++ vis) hid bz
      (Es f (carrier :: es) ++ vis') hid' bz').
    now apply placement_replacement_under.
  - intros m vis hid bz es v s mode shape safe f vis' hid' bz' frame.
    apply ok_el; [exact mode|].
    destruct es as [|e es]; [contradiction|].
    rewrite substitute_entries_cons. destruct e; try contradiction.
    + exact shape.
    + eapply placement_replacement_base_present; eassumption.
  - intros m vis hid bz es A r closed maps records sides IH target safe f vis' hid' bz' frame.
    change (entry_ok m vis' hid' bz' (Es f es) (field (sub_ty (lift es f) A) r)).
    apply ok_field.
    + now apply closed_substituted_entries.
    + now apply of_maps_substitution.
    + rewrite base_type_substitution by exact maps. now apply placement_recorded_list.
    + rewrite base_type_substitution by exact maps. now apply IH.
    + rewrite target_el_of_substituted_entries, star_type_substitution, base_type_substitution by exact maps.
      cbn [fst]. unfold sub_args. now rewrite length_map.
  - intros m vis hid bz es A r w mode projection earlier safe f vis' hid' bz' frame.
    rewrite substitute_entries_cons.
    apply ok_over; [exact mode|now rewrite target_projection_of_substituted_entries|].
    change (over_ctx 1 (sub (lift (field A r :: es) f) w)).
    cbn [total entry_size].
    rewrite (SourceSubstitution.sub_agree _ _ _ (fun j => eq_sym (up_sub_nested f 1 (total entry_size es) j))).
    now apply over_ctx_ambient_substitution.
  - intros m vis hid bz es w r X v s G mode earlier unprojected declaration term IH sign record
      safe f vis' hid' bz' frame.
    change (entry_ok m vis' hid' bz' (Es f es) (over_value (sub_value (lift es f) w) r)).
    apply ok_over_value with (X := X) (v := v) (s := s) (G := G).
    + exact mode.
    + apply value_over_ctx_declaration; [|exact earlier].
      destruct (declared es) as [[D records] o]. now destruct declaration as [-> _].
    + now apply unprojected_substitution.
    + exact (star_value_declaration_substitution _ _ _ _ _ _ _ _ _ _ term declaration).
    + apply IH. now apply placement_replacement_under.
    + now rewrite value_sign_substitution.
    + rewrite (Logic.proj1 (star_term_projections_substitution _ _ _ _ term _)).
      now apply recorded_substituted_entries.
  - intros m vis hid bz es w c i r k g A t u v s G mode earlier unprojected declaration family gap inverse records
      safe f vis' hid' bz' frame.
    change (entry_ok m vis' hid' bz' (Es f es)
      (over_cell (sub (lift es f) w) (sub (lift es f) c) (sub_args (lift es f) i) r)).
    eapply ok_over_cell with (k := k) (g := g) (A := sub_ty (lift es f) A)
      (t := sub (lift es f) t) (u := sub (lift es f) u) (v := v) (s := s) (G := G).
    + exact mode.
    + change (Forall (over_ctx (from_declaration (Es f es))) (sub_args (lift es f) (w :: c :: i))).
      unfold sub_args. rewrite Forall_map. eapply Forall_impl; [|exact earlier].
      intros a. apply over_ctx_declaration. now rewrite declaration.
    + now apply unprojected_substitution.
    + now apply cell_declaration_substitution.
    + now rewrite target_el_of_substituted_entries.
    + exact gap.
    + unfold sub_args. rewrite length_map. now destruct k, A.
    + destruct (declared es) as [[B rs] o] eqn:decl.
      exact (recorded_cell_transport_inputs_substitution _ _ B rs o k g A t u v s G r decl declaration family records).
  - intros m vis hid bz es k F G r bs mode closed Fterm FIH Gterm GIH source signs
      last lastIH other otherIH target targetIH boundaries record safe f vis' hid' bz' frame.
    change (entry_ok m vis' hid' bz' (Es f es)
      (star_cell k (sub_value (lift es f) F) (sub_value (lift es f) G) r
        (map (fun b => (sub (lift es f) (fst b), sub (lift es f) (snd b))) bs))).
    pose proof (placement_replacement_under _ _ _ _ _ _ _ _ _ _ frame safe) as local_frame.
    apply ok_star_cell.
    + exact mode.
    + now apply closed_substituted_entries.
    + now apply FIH.
    + now apply GIH.
    + now rewrite (star_term_source_substitution _ _ _ _ Fterm), (star_term_source_substitution _ _ _ _ Gterm), source.
    + now rewrite !value_sign_substitution.
    + intros last_mode. rewrite (star_term_source_substitution _ _ _ _ Fterm).
      exact (lastIH last_mode safe f vis' hid' bz' frame).
    + intros not_last. rewrite (star_term_source_substitution _ _ _ _ Fterm).
      now apply (otherIH not_last).
    + rewrite (star_target_substitution _ _ _ _ _ _ Fterm Gterm).
      exact (placement_replacement_star_cov_frame _ _ _ _ _ _ _ _ _ _ local_frame targetIH target).
    + rewrite length_map. intros nonempty. apply boundaries. now intros ->.
    + exact (star_record_substitution _ _ _ _ _ _ _ _ Fterm Gterm record).
  - intros vis hid bz es w r X v s G earlier unprojected declaration term IH sign record
      safe f vis' hid' bz' frame.
    change (entry_ok AnySignature vis' hid' bz' (Es f es) (over_value_first (sub_value (lift es f) w) r)).
    apply ok_over_value_first with (X := X) (v := v) (s := s) (G := G).
    + apply value_over_ctx_declaration; [|exact earlier].
      destruct (declared es) as [[D records] o]. now destruct declaration as [-> _].
    + now apply unprojected_substitution.
    + exact (star_value_declaration_substitution _ _ _ _ _ _ _ _ _ _ term declaration).
    + apply IH. now apply placement_replacement_under.
    + now rewrite value_sign_substitution.
    + rewrite (Logic.proj1 (star_term_projections_substitution _ _ _ _ term _)).
      now apply recorded_substituted_entries.
  - intros vis hid bz es w r k g A t u v s G earlier unprojected declaration family gap records
      safe f vis' hid' bz' frame.
    change (entry_ok AnySignature vis' hid' bz' (Es f es) (over_cell_first (sub (lift es f) w) r)).
    eapply ok_over_cell_first with (k := k) (g := g) (A := sub_ty (lift es f) A)
      (t := sub (lift es f) t) (u := sub (lift es f) u) (v := v) (s := s) (G := G).
    + apply over_ctx_declaration; [now rewrite declaration|exact earlier].
    + now apply unprojected_substitution.
    + now apply cell_declaration_substitution.
    + now rewrite target_el_of_substituted_entries.
    + exact gap.
    + destruct (declared es) as [[B rs] o] eqn:decl.
      exact (recorded_cell_transport_inputs_substitution _ _ B rs o k g A t u v s G r decl declaration family records).
  - intros vis hid bz es F G r bs closed Fterm FIH Gterm GIH source signs cov IH target targetIH record
      safe f vis' hid' bz' frame.
    change (entry_ok AnySignature vis' hid' bz' (Es f es)
      (star_cell_first (sub_value (lift es f) F) (sub_value (lift es f) G) r
        (map (fun b => (sub (lift es f) (fst b), sub (lift es f) (snd b))) bs))).
    pose proof (placement_replacement_under _ _ _ _ _ _ _ _ _ _ frame safe) as local_frame.
    apply ok_star_cell_first.
    + now apply closed_substituted_entries.
    + now apply FIH.
    + now apply GIH.
    + now rewrite (star_term_source_substitution _ _ _ _ Fterm), (star_term_source_substitution _ _ _ _ Gterm), source.
    + now rewrite !value_sign_substitution.
    + rewrite (star_term_source_substitution _ _ _ _ Fterm). now apply IH.
    + rewrite (star_target_substitution _ _ _ _ _ _ Fterm Gterm).
      exact (placement_replacement_star_cov_frame _ _ _ _ _ _ _ _ _ _ local_frame targetIH target).
    + exact (star_record_substitution _ _ _ _ _ _ _ _ Fterm Gterm record).
  - intros m vis hid bz es Xs Z mode sources sourceIH target targetIH pure safe f vis' hid' bz' frame.
    pose proof (placement_replacement_under _ _ _ _ _ _ _ _ _ _ frame safe) as local_frame.
    apply between_any; [exact mode| | |now apply not_total_ambient_substitution].
    + eapply placement_forall_image; [exact sourceIH|].
      intros X IH. now apply IH.
    + now apply targetIH.
  - intros m vis hid bz es Xs i mode sources sourceIH carrier safe f vis' hid' bz' frame.
    change (between m vis' hid' bz' (Es f es) (sub_args (lift es f) Xs) (lift es f i)).
    rewrite up_sub_keeps by now apply carrier_at_inside.
    apply between_first; [exact mode| |now apply carrier_at_substituted_entries].
    eapply placement_forall_image; [exact sourceIH|].
    intros X IH. apply IH. now apply placement_replacement_under.
  - intros m vis hid bz es Ks X Ks' Z mode before beforeIH source sourceIH after afterIH
      target targetIH pure safe f vis' hid' bz' frame.
    pose proof (placement_replacement_under _ _ _ _ _ _ _ _ _ _ frame safe) as local_frame.
    change (between m vis' hid' bz' (Es f es) (sub_args (lift es f) (Ks ++ X :: Ks'))
      (sub (lift es f) Z)).
    unfold sub_args. rewrite map_app. cbn [map].
    apply between_last; [exact mode| |now apply sourceIH| | |now apply not_total_ambient_substitution].
    + eapply placement_forall_image; [exact beforeIH|].
      intros Y IH. now apply IH.
    + eapply placement_forall_image; [exact afterIH|].
      intros Y IH. now apply IH.
    + now apply targetIH.
  - intros vis hid bz es i carrier safe f vis' hid' bz' frame.
    change (from_carrier vis' hid' bz' (Es f es) (lift es f i)).
    rewrite up_sub_keeps by now apply carrier_at_inside.
    apply from_X. now apply carrier_at_substituted_entries.
  - intros vis hid bz es i N P n x flip g carrier gap fixedN NIH fixedP PIH fixedn nIH
      safe f vis' hid' bz' frame.
    pose proof (placement_replacement_under _ _ _ _ _ _ _ _ _ _ frame safe) as local_frame.
    change (from_carrier vis' hid' bz' (Es f es)
      (sub (lift es f) (gen (comma_ob_sg flip g N (var i) P n x) 0))).
    rewrite comma_gen_substitution.
    change (from_carrier vis' hid' bz' (Es f es)
      (gen (comma_ob_sg flip g (sub (lift es f) N) (lift es f i)
        (sub (lift es f) P) (sub (lift es f) n) (sub (lift es f) x)) 0)).
    rewrite up_sub_keeps by now apply carrier_at_inside.
    apply from_XN; [now apply carrier_at_substituted_entries|exact gap|now apply NIH|now apply PIH|now apply nIH].
  - intros vis hid bz es i N F x M G flip r carrier absent fixedN NIH familyF FIH familyG GIH
      safe f vis' hid' bz' frame.
    pose proof (placement_replacement_under _ _ _ _ _ _ _ _ _ _ frame safe) as local_frame.
    change (from_carrier vis' hid' bz' (Es f es)
      (sub (lift es f) (gen (star_comma_sg flip N (var i) F x M G r) 0))).
    rewrite star_comma_gen_substitution.
    assert (kept : sub (lift es f) (var i) = var i) by (apply up_sub_keeps; now apply carrier_at_inside).
    rewrite kept. apply from_XN_star.
    + now apply carrier_at_substituted_entries.
    + destruct x; [discriminate|]. intros _. now rewrite (absent eq_refl), kept.
    + now apply NIH.
    + now apply FIH.
    + now apply GIH.
  - intros vis hid bz N P n fixed f vis' hid' bz' frame.
    apply fixed_map_over. eapply placement_replacement_over_ctx; eassumption.
  - intros vis hid bz w some term IH k f vis' hid' bz' frame.
    destruct (replacement_star_below _ _ _ _ _ _ _ _ frame term IH)
      as (g & star & base & shift).
    unfold fixed_map_image, k. rewrite !(weaken_through_replacement _ _ _ _ _ shift).
    destruct (star_term_projections_substitution _ _ _ _ term g) as [total_eq map_eq].
    rewrite <- total_eq, <- map_eq, <- (star_term_source_substitution _ _ _ _ term g).
    apply fixed_map_total; [eapply placement_replacement_base_present; eassumption|exact star].
  - intros vis hid bz S t N F family IH f vis' hid' bz' frame. now apply pulled_ok, IH.
  - intros vis hid bz N F family IH f vis' hid' bz' frame. now apply itself_ok, IH.
  - intros vis hid bz Z P m mode base baseIH placement IH over slice sliceIH
      f vis' hid' bz' frame.
    pose proof (placement_replacement_hidden _ _ _ _ _ _ _ _ _ Z frame) as hidden.
    change (star_term vis' hid' bz' (structure (sub f Z) (sub_sg f P))).
    apply structure_ok with (m := m).
    + now destruct P.
    + destruct baseIH as [cov covIH | base_eq ignored].
      * left. now apply covIH.
      * right. destruct bz as [B|]; [|discriminate].
        cbn [option_map] in base_eq. injection base_eq as <-.
        destruct (placement_replacement_under_visible _ _ _ _ _ _ _ _ _ frame) as (g & _ & base & shift).
        rewrite base, (weaken_through_replacement _ _ _ _ _ shift). reflexivity.
    + now apply IH.
    + rewrite substitute_entries_direction. now apply over_core_substituted_entries.
    + rewrite substitute_entries_direction.
      apply sliceIH.
      * inversion placement. eapply placed_entries_detached; eassumption.
      * repeat split; [exists f; repeat split; try reflexivity; intros j; symmetry; apply SignatureContextSubstitution.up_sub_zero|exact hidden|constructor].
  - intros vis hid bz N v s G fixed parts size f vis' hid' bz' frame.
    apply family_over.
    + eapply placement_replacement_over_ctx; eassumption.
    + change (Forall (over_ctx (total entry_size (vis' ++ hid'))) (sub_args f G)).
      unfold sub_args. rewrite Forall_map. eapply Forall_impl; [|exact parts].
      intros t given. eapply placement_replacement_over_ctx; eassumption.
    + change (length (sub_args f G) = fib_size).
      unfold sub_args. now rewrite length_map.
  - intros vis hid bz i F found f vis' hid' bz' frame.
    change (family_ok vis' hid' bz' (f i) (sub_fam f F)).
    exact (placement_replacement_family_el _ _ _ _ _ _ _ _ _ _ _
      removed_safe pad_safe frame found).
  - intros vis hid bz w some term IH k f vis' hid' bz' frame.
    destruct (replacement_star_below _ _ _ _ _ _ _ _ frame term IH)
      as (g & star & base & shift).
    change (family_ok vis' hid' bz' (sub f (wk (total entry_size vis) (val_source w)))
      (Val (sub_value f (wk_value (total entry_size vis) w)))).
    rewrite (weaken_through_replacement _ _ _ _ _ shift), (weaken_value_through_replacement _ _ _ _ _ shift).
    rewrite <- (star_term_source_substitution _ _ _ _ term g).
    apply family_value; [eapply placement_replacement_base_present; eassumption|exact star].
  - intros hid Z vis f vis' hid' Z' frame.
    unfold lies_image. rewrite subst_identity, (slice_frame_core _ _ _ _ _ _ _ frame).
    apply lies_core.
  - intros hid Z vis S_ q core source projection f vis' hid' Z' frame.
    destruct frame as (_ & insertion & _). unfold lies_image.
    apply lies_fixed.
    + destruct (placement_replacement_under_visible _ _ _ _ _ _ _ _ _ insertion)
        as (g & [(-> & same & identity)|hidden] & base & shift).
      * injection same as same_base. now subst Z'.
      * cbn [option_map] in base. injection base as new_base. subst Z'.
        rewrite <- core_ambient_substitution.
        exact (placement_replacement_over_ctx _ _ _ [] _ _ [] _ _ _ hidden core).
    + exact (placement_replacement_over_ctx _ _ _ _ _ _ _ _ _ _ insertion source).
    + exact (placement_replacement_over_ctx _ _ _ _ _ _ _ _ _ _ insertion projection).
  - intros hid Z vis i A carrier lookup shape f vis' hid' Z' frame.
    pose proof (carrier_at_inside _ _ carrier) as inside.
    assert (selected : carrier_at vis' (S i)).
    { destruct frame as ((g & _ & _ & <-) & _). now apply carrier_at_substituted_entries. }
    pose proof frame as geometry. destruct geometry as (_ & _ & _ & visible).
    destruct (sliced_carrier_declaration _ _ _ _ visible _ (Logic.proj2 (is_carrier_iff _ _) selected))
      as (j & B & same & lookup' & equation').
    injection same as <-. rewrite app_nil_r in lookup', equation'.
    change (lies_over hid' Z' vis' (f (S i)) (f i)).
    rewrite !(slice_frame_keeps _ _ _ _ _ _ _ _ frame) by lia.
    exact (lies_carrier _ _ _ _ _ selected lookup' equation').
  - intros hid Z vis i F q found source IH f vis' hid' Z' frame.
    destruct frame as ((g & agree & base & entries) & insertion & safe & visible).
    destruct (protected_el_substitution g vis i F found) as [kept family].
    assert (frame : slice_frame hid Z vis f vis' hid' Z')
      by (split; [exists g; now repeat split|now repeat split]).
    pose proof (IH f _ _ _ frame) as source'.
    assert (variable : sub f (var i) = var i).
    { change (f i = var i). now rewrite agree. }
    assert (fixed_fam : sub_fam f F = F).
    { rewrite (RelativePlacementViews.sub_fam_agree _ _ _ agree). exact family. }
    pose proof (el_of_fibration_width _ _ _ found (var i)) as widths.
    destruct (value_projections_substitution f (itself (var i) F) widths) as [total_eq map_eq].
    change (fam_total (sub_fam f F) = sub f (fam_total F)) in total_eq.
    change (fam_map (sub_fam f F) = sub f (fam_map F)) in map_eq.
    rewrite fixed_fam in total_eq, map_eq.
    change (lies_over hid' Z' vis' (sub f (fam_total F))
      (sub f (thenm (fam_total F) (var i) (core_at vis Z) (fam_map F) q))).
    rewrite subst_thenm, <- total_eq, <- map_eq, variable, (slice_frame_core _ _ _ _ _ _ _ frame).
    rewrite variable in source'.
    apply lies_el with (i := i); [now rewrite <- entries, el_of_substituted_entries|exact source'].
  - intros hid Z vis E p origin IH k f vis' hid' Z' frame.
    destruct frame as (_ & insertion & _).
    destruct (placement_replacement_under_visible _ _ _ _ _ _ _ _ _ insertion)
      as (g & [(-> & same & identity)|hidden] & base & shift).
    + injection same as same_base. subst Z'. unfold lies_image, k.
      rewrite !(weaken_through_replacement _ _ _ _ _ shift).
      rewrite !(sub_tm_identity _ g identity). exact (lies_value _ _ _ _ _ origin).
    + unfold lies_image, k. rewrite !(weaken_through_replacement _ _ _ _ _ shift).
      apply lies_value.
      cbn [option_map] in base. injection base as new_base. subst Z'.
      rewrite <- core_ambient_substitution.
      destruct (IH g _ _ hidden) as [origin' | (i & impossible & _)].
      * exact origin'.
      * discriminate impossible.
  - intros hid Z vis flip S_ k q source IH f vis' hid' Z' frame.
    unfold lies_image.
    rewrite with_disk_substitution, disk_proj_substitution, (slice_frame_core _ _ _ _ _ _ _ frame).
    now apply lies_disk, IH.
  - intros hid Z vis P over placement IH slice sliceIH f vis' hid' Z' frame.
    change (lies_over hid' Z' vis' (gen (sub_sg f P) 0) (gen (sub_sg f P) 1)).
    assert (safe : detached_prefix (entries P))
      by (inversion placement; eapply placed_entries_detached; eassumption).
    destruct frame as (base & insertion & safe_vis & visible).
    apply lies_structure.
    + rewrite substitute_entries_direction. apply (over_core_substituted_entries f) in over.
      destruct (placement_replacement_under_visible _ _ _ _ _ _ _ _ _ insertion) as (g & _ & eq & shift).
      cbn [option_map] in eq. injection eq as eq.
      now rewrite (weaken_through_replacement _ _ _ _ _ shift), <- eq in over.
    + destruct P. exact (IH f vis' hid' (Some Z') insertion).
    + rewrite substitute_entries_direction. apply sliceIH; [exact safe|now repeat split].
  - intros hid Z vis flip g N X P n x q source IH data dataIH S_ f vis' hid' Z' frame.
    unfold lies_image, S_.
    rewrite subst_thenm, !comma_gen_substitution, (slice_frame_core _ _ _ _ _ _ _ frame).
    apply lies_comma; [now apply IH|].
    destruct dataIH as [fixed fixed_unit|fibre_data fibre].
    + left. destruct frame as (_ & insertion & _). destruct fixed as (fixedN & fixedP & fixedn).
      repeat split; eapply placement_replacement_over_ctx; eassumption.
    + destruct fibre as [base base_unit rest tail]. destruct tail as [same same_unit original fibreIH].
      right. rewrite base, same, (slice_frame_core _ _ _ _ _ _ _ frame).
      repeat split; now apply fibreIH.
  - intros hid Z vis flip N X F x M G r q source IH fixed S_ f vis' hid' Z' frame.
    unfold lies_image, S_.
    rewrite subst_thenm, !star_comma_gen_substitution, (slice_frame_core _ _ _ _ _ _ _ frame).
    apply lies_star_comma; [now apply IH|].
    destruct frame as (_ & insertion & _). eapply placement_replacement_over_ctx; eassumption.
  - intros hid Z vis S_ q source IH f vis' hid' Z' frame.
    change (list_over hid' Z' vis' [sub f S_] (sub f q)). now apply over_one, IH.
  - intros hid Z vis flip S_ k q source IH f vis' hid' Z' frame.
    unfold list_image.
    rewrite on_disk_substitution, list_proj_substitution, (slice_frame_core _ _ _ _ _ _ _ frame).
    now apply over_disk, IH.
  - intros hid Z vis safe f vis' hid' Z' frame. apply sliced_nil.
  - intros hid Z vis es p tail tailIH C projection safe f vis' hid' Z' frame.
    assert (safe_es : detached_prefix es) by (apply cons_detached_tail in safe; now apply cons_detached_tail in safe).
    change (sliced hid' Z' vis' (Es f (p :: carrier :: es))).
    rewrite !substitute_entries_cons.
    change (sliced hid' Z' vis' (sub_entry (lift (carrier :: es) f) p :: carrier :: Es f es)).
    apply sliced_carrier; [now apply tailIH|].
    destruct frame as ((g & agree & -> & <-) & _).
    unfold C in projection. destruct projection as [->|[r ->]].
    + left.
      change (proj (sub (lift (carrier :: es) f) (core_at ((carrier :: es) ++ vis) Z)) =
        proj (core_at (carrier :: Es f es ++ Es g vis) (sub g Z))).
      rewrite (slice_core_at_local _ _ _ _ _ agree), substitute_entries_cons. reflexivity.
    + right. exists r.
      change (field (maps [lift (carrier :: es) f 0]
          (sub (lift (carrier :: es) f) (core_at ((carrier :: es) ++ vis) Z))) r =
        field (maps [var 0] (core_at (carrier :: Es f es ++ Es g vis) (sub g Z))) r).
      rewrite (slice_core_at_local _ _ _ _ _ agree), substitute_entries_cons.
      rewrite up_sub_keeps; [reflexivity|cbn [total entry_size]; lia].
  - intros hid Z vis es e shape tail tailIH safe f vis' hid' Z' frame.
    change (sliced hid' Z' vis' (Es f (e :: es))). rewrite substitute_entries_cons.
    apply sliced_star; [now destruct e|].
    apply tailIH; [now apply cons_detached_tail in safe|exact frame].
  - intros hid Z vis es A r Xs i q q' w tail tailIH base carrier sources sourcesIH target targetIH right
      safe f vis' hid' Z' frame.
    apply cons_detached_tail in safe. apply cons_detached_tail in safe.
    pose proof (tailIH safe f _ _ _ frame) as tail'.
    pose proof (slice_frame_extend _ _ _ _ _ _ _ _ frame safe tail') as extended.
    pose proof (sourcesIH (lift es f) _ _ _ extended) as sources'.
    pose proof (targetIH (lift es f) _ _ _ extended) as target'.
    assert (kept : sub (lift es f) (var i) = var i) by (apply up_sub_keeps; now apply carrier_at_inside).
    rewrite kept in target'.
    pose proof (PlacesAmbientPlacement.slice_base_type_maps _ _ _ _ _ _ _ base sources) as maps.
    change (sliced hid' Z' vis' (Es f (over w :: field A r :: es))).
    rewrite !substitute_entries_cons.
    change (sliced hid' Z' vis' (over (sub (up_sub (1 + total entry_size es) f) w) ::
      field (sub_ty (lift es f) A) r :: Es f es)).
    rewrite (SourceSubstitution.sub_agree _ _ _ (fun j => eq_sym (up_sub_nested f 1 (total entry_size es) j))).
    eapply sliced_first with (i := i); [exact tail'| |now apply carrier_at_substituted_entries|exact sources'|exact target'|].
    + rewrite base_type_substitution, base by exact maps. cbn [fst snd]. now rewrite kept.
    + rewrite <- (slice_frame_core _ _ _ _ _ _ _ extended).
      now apply right_base_ambient_substitution.
  - intros hid Z vis es A r Xs T q tail tailIH base fixed sources sourcesIH safe f vis' hid' Z' frame.
    apply cons_detached_tail in safe.
    pose proof (tailIH safe f _ _ _ frame) as tail'.
    pose proof (slice_frame_extend _ _ _ _ _ _ _ _ frame safe tail') as extended.
    pose proof (sourcesIH (lift es f) _ _ _ extended) as sources'.
    pose proof (PlacesAmbientPlacement.slice_base_type_maps _ _ _ _ _ _ _ base sources) as maps.
    change (sliced hid' Z' vis' (Es f (field A r :: es))).
    rewrite substitute_entries_cons.
    eapply sliced_fixed; [exact tail'| | |exact sources'].
    + rewrite base_type_substitution, base by exact maps. reflexivity.
    + destruct extended as (_ & insertion & _). eapply placement_replacement_over_ctx; eassumption.
  - intros hid Z vis es A r r' Xs T q q' w tail tailIH base sources sourcesIH target targetIH C right c
      safe f vis' hid' Z' frame.
    apply cons_detached_tail in safe. apply cons_detached_tail in safe.
    pose proof (tailIH safe f _ _ _ frame) as tail'.
    pose proof (slice_frame_extend _ _ _ _ _ _ _ _ frame safe tail') as extended.
    pose proof (sourcesIH (lift es f) _ _ _ extended) as sources'.
    pose proof (targetIH (lift es f) _ _ _ extended) as target'.
    pose proof (PlacesAmbientPlacement.slice_base_type_maps _ _ _ _ _ _ _ base sources) as maps.
    change (sliced hid' Z' vis' (Es f (field (eqT (ty_of (hom_of c)) (term c) w) r' :: field A r :: es))).
    rewrite !substitute_entries_cons.
    change (sliced hid' Z' vis'
      (field (sub_ty (up_sub (1 + total entry_size es) f) (eqT (ty_of (hom_of c)) (term c) w)) r' ::
       field (sub_ty (lift es f) A) r :: Es f es)).
    rewrite (sub_ty_ext _ _ _ (fun j => eq_sym (up_sub_nested f 1 (total entry_size es) j))).
    unfold c, C.
    rewrite PlacesAmbientSliceSyntax.slice_last_annotation_substitution by exact maps.
    rewrite (slice_frame_core _ _ _ _ _ _ _ extended).
    eapply sliced_last; [exact tail'| |exact sources'|exact target'|].
    + rewrite base_type_substitution, base by exact maps. reflexivity.
    + rewrite <- (slice_frame_core _ _ _ _ _ _ _ extended).
      now apply right_base_ambient_substitution.
  - intros hid Z vis es k F G r bs q tail tailIH term valueIH source sourceIH safe f vis' hid' Z' frame.
    apply cons_detached_tail in safe.
    pose proof (tailIH safe f _ _ _ frame) as tail'.
    pose proof (slice_frame_extend _ _ _ _ _ _ _ _ frame safe tail') as extended.
    pose proof (sourceIH (lift es f) _ _ _ extended) as source'.
    change (sliced hid' Z' vis' (Es f (star_cell k F G r bs :: es))).
    rewrite substitute_entries_cons.
    eapply sliced_cone; [exact tail'| |].
    + destruct extended as (_ & insertion & _). now apply valueIH.
    + rewrite (star_term_source_substitution _ _ _ _ term). exact source'.
  - intros hid Z i F found f hid' Z' frame.
    destruct (placement_replacement_el_origin _ _ _ [] _ _ [] _ _ _ _
      removed_safe pad_safe frame found) as [(j & location & family) | ambient].
    + left. pose proof (el_of_fibration_width _ _ _ found (var i)) as widths.
      destruct (value_projections_substitution f (itself (var i) F) widths) as [total map].
      change (fam_total (sub_fam f F) = sub f (fam_total F)) in total.
      change (fam_map (sub_fam f F) = sub f (fam_map F)) in map.
      change (slice_value_origin hid' Z' (f i) (sub f (fam_total F)) (sub f (fam_map F))).
      rewrite location, <- total, <- map. now apply slice_origin_el.
    + right. exists i. split; [reflexivity|exact ambient].
  - intros hid Z B P term IH f hid' Z' frame.
    left. assert (over : over_core B (entries P)) by now inversion term.
    rewrite <- (structure_source_substitution f B P over).
    change (slice_value_origin hid' Z' (val_source (structure (sub f B) (sub_sg f P)))
      (gen (sub_sg f P) 0) (gen (sub_sg f P) 1)).
    apply slice_origin_structure. now apply IH.
  - intros hid Z S_ t N E p source sourceIH f hid' Z' frame.
    left. unfold pull. change (slice_value_origin hid' Z' (sub f S_)
      (gen (sub_sg f (pull_sg E S_ N p t)) 0) (gen (sub_sg f (pull_sg E S_ N p t)) 2)).
    rewrite subst_pull_sg. apply slice_origin_pull.
    destruct sourceIH as [original IH | original _].
    + destruct (IH f _ _ frame) as [origin' | (i & variable & ambient)].
      * now left.
      * now right.
    + right. destruct original as (base & total_eq & map_eq).
      split.
      * exact (placement_replacement_over_ctx _ _ _ [] _ _ [] _ _ _ frame base).
      * split.
        -- exact (placement_replacement_over_ctx _ _ _ [] _ _ [] _ _ _ frame total_eq).
        -- exact (placement_replacement_over_ctx _ _ _ [] _ _ [] _ _ _ frame map_eq).
Qed.

Theorem covariance_after_entry_replacement f vis hid bz vis' hid' bz' Z :
  placement_replacement removed pad f vis hid bz vis' hid' bz' ->
  cov vis hid bz Z -> cov vis' hid' bz' (sub f Z).
Proof.
  intros frame covariance.
  exact (Logic.proj1 placement_replacement_family _ _ _ _ covariance _ _ _ _ frame).
Qed.
End Transport.

Theorem covariance_after_replacing_prefix_preserving_el removed pad es Z :
  el_lookup_neutral removed -> detached_prefix pad ->
  cov (removed ++ es) [] None (wk (total entry_size removed) Z) ->
  cov (pad ++ es) [] None (wk (total entry_size pad) Z).
Proof.
  intros plain safe covariance.
  assert (frame : placement_replacement removed pad (replace_variables removed pad)
    (removed ++ es) [] None (pad ++ es) [] None).
  { exact (replace_visible removed pad [] es [] None _ I
      (fun i => eq_sym (SignatureContextSubstitution.up_sub_zero _ i))). }
  pose proof (covariance_after_entry_replacement _ _ plain safe _ _ _ _ _ _ _ _ frame covariance)
    as relocated.
  rewrite !wk_as_sub in relocated |- *.
  rewrite (sub_tm_comp Z (fun i => var (total entry_size removed + i))
    (replace_variables removed pad) (fun i => var (total entry_size pad + i))
    (replace_variables_at_suffix removed pad)) in relocated.
  exact relocated.
Qed.

Theorem covariance_after_replacing_detached_prefix removed pad es Z :
  detached_prefix removed -> detached_prefix pad ->
  cov (removed ++ es) [] None (wk (total entry_size removed) Z) ->
  cov (pad ++ es) [] None (wk (total entry_size pad) Z).
Proof.
  intros detached. apply covariance_after_replacing_prefix_preserving_el.
  now apply detached_prefix_el_lookup_neutral.
Qed.

Theorem covariance_after_replacing_prefix removed pad es Z :
  Forall no_base_entry removed -> detached_prefix pad ->
  cov (removed ++ es) [] None (wk (total entry_size removed) Z) ->
  cov (pad ++ es) [] None (wk (total entry_size pad) Z).
Proof.
  intros plain safe covariance.
  exact (covariance_after_replacing_detached_prefix removed pad es Z
    (no_base_entries_detached removed plain) safe covariance).
Qed.

Theorem covariance_after_detached_prefix pad es Z :
  detached_prefix pad ->
  cov es [] None Z ->
  cov (pad ++ es) [] None (wk (total entry_size pad) Z).
Proof.
  intros safe covariance.
  apply (covariance_after_replacing_prefix [] pad); [constructor|exact safe|].
  cbn [app total]. now rewrite wk_zero.
Qed.

Lemma morphism_dummies_detached m : detached_prefix (dummies m).
Proof. unfold detached_prefix, dummies. now rewrite rev_repeat; destruct m. Qed.

Theorem covariance_after_morphism_dummies es Z :
  cov es [] None Z ->
  cov (dummies (total mor_size es) ++ es) [] None (wk (total mor_size es) Z).
Proof.
  intro covariance.
  replace (wk (total mor_size es) Z)
    with (wk (total entry_size (dummies (total mor_size es))) Z)
    by now rewrite morphism_dummies_width.
  now apply covariance_after_detached_prefix; [apply morphism_dummies_detached|].
Qed.

Theorem covariance_after_cut_preserving_el later earlier S :
  el_lookup_neutral later ->
  cov (later ++ earlier) [] None (wk (total entry_size later) S) ->
  cov earlier [] None S.
Proof.
  intros neutral covariance.
  pose proof (covariance_after_replacing_prefix_preserving_el later [] earlier S neutral I covariance) as cut.
  cbn [app total] in cut. now rewrite wk_zero in cut.
Qed.

Theorem covariance_after_detached_cut later earlier S :
  detached_prefix later ->
  cov (later ++ earlier) [] None (wk (total entry_size later) S) ->
  cov earlier [] None S.
Proof.
  intro detached. apply covariance_after_cut_preserving_el.
  now apply detached_prefix_el_lookup_neutral.
Qed.

Theorem covariance_after_companion_free_cut later earlier S :
  Forall no_base_entry later ->
  cov (later ++ earlier) [] None (wk (total entry_size later) S) ->
  cov earlier [] None S.
Proof.
  intros plain covariance. apply (covariance_after_detached_cut later).
  - now apply no_base_entries_detached.
  - exact covariance.
Qed.
