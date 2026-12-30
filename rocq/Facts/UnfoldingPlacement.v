(* All placement modes and their relative slices under opaque unfolding. *)
From Stdlib Require Import List Lia.
From CaTTExp.Kernel Require Import Rules Unfolding.
From CaTTExp.Facts Require Import PlacesAmbientPlacement UnfoldingBuilders
  UnfoldingHom UnfoldingPlaceLookups UnfoldingPlacementData UnfoldingPlaceTerms
  UnfoldingCell UnfoldingRules UnfoldingSubstitution UnfoldingTraversal UnfoldingValues UnfoldingWhisk.
Import ListNotations.

Section Placement.
Context (h : nat) (b : tm).
Hypothesis body_nonvariable : not_var b.
Hypothesis primitives : 1 <= h.
Local Abbreviation U := (unfold_tm h b).
Local Abbreviation T := (unfold_ty h b).
Local Abbreviation V := (unfold_value h b).
Local Abbreviation Sg' := (unfold_sg h b).
Local Abbreviation E := (unfold_entry h b).
Local Abbreviation Es := (unfold_entries h b).
Local Abbreviation Args := (unfold_args h b).
Local Abbreviation Pairs := (map (fun p : tm * tm => (U (fst p), U (snd p)))).
Local Abbreviation F' := (unfold_fam h b).
Local Abbreviation B' := (option_map U).
Local Abbreviation vis_width := (total entry_size).
Local Abbreviation H' := (unfold_hom h b).

Local Lemma unfold_base_some bz : bz <> None -> B' bz <> None.
Proof. now destruct bz. Qed.

Local Lemma unfold_fixed_in vis hid t : fixed_in vis hid t -> fixed_in (Es vis) (Es hid) (U t).
Proof.
  unfold fixed_in. rewrite <- unfold_places_app, unfold_entry_width.
  apply unfold_over_ctx.
Qed.

Local Lemma unfold_not_total es Z : not_total es Z -> not_total (Es es) (U Z).
Proof.
  intro pure.
  destruct (U Z) eqn:image; try exact I.
  apply (Logic.proj1 (unfold_var_iff h b _ _ body_nonvariable)) in image. subst Z.
  cbn [not_total] in pure |- *. unfold is_place. rewrite unfold_comp_index.
  intro place. now apply unfold_carrier_at, pure.
Qed.

Local Lemma unfold_recorded_list es Xs r :
  Forall2 (recorded es) Xs r -> Forall2 (recorded (Es es)) (Args Xs) r.
Proof.
  induction 1; [constructor|]. constructor; [now apply unfold_recorded|assumption].
Qed.

Local Lemma unfold_forall_all (P Q R : tm -> Prop) xs (given : Forall P xs) :
  Forall_all tm P (fun x _ => Q x) xs given ->
  (forall x, Q x -> R (U x)) -> Forall R (Args xs).
Proof. intros all each. induction all; constructor; auto. Qed.

Local Lemma unfold_over_core Z es : over_core Z es -> over_core (U Z) (Es es).
Proof.
  unfold over_core, unfold_entries. rewrite <- map_rev.
  intro shape. destruct (rev es) as [|e [|f rest]]; [contradiction|destruct e; contradiction|].
  destruct e; try exact (False_rect _ shape).
  destruct f; try exact (False_rect _ shape); cbn [map unfold_entry].
  - change (B = wk 1 (core Z)) in shape. rewrite shape. fold (unfold_tm h b). now rewrite unfold_wk, unfold_core.
  - change (A = maps [var 0] (wk 1 (core Z))) in shape. rewrite shape. fold (unfold_ty h b).
    change (maps [var 0] (U (wk 1 (core Z))) = maps [var 0] (wk 1 (core (U Z)))).
    now rewrite unfold_wk, unfold_core.
Qed.

Local Lemma unfold_core_at_carrier es vis Z :
  U (core_at (carrier :: es ++ vis) Z) = core_at (carrier :: Es es ++ Es vis) (U Z).
Proof.
  rewrite unfold_core_at by exact primitives.
  change (core_at (carrier :: Es (es ++ vis)) (U Z) = core_at (carrier :: Es es ++ Es vis) (U Z)).
  now rewrite unfold_places_app.
Qed.

Local Lemma unfold_followed A C q :
  unfold_cel h b (followed A C q) = followed (T A) (U C) (U q).
Proof.
  unfold followed. rewrite unfold_postc. unfold unfold_cel. cbn [hom_of term].
  now rewrite unfold_view, unfold_wk_ty, !unfold_wk.
Qed.

Local Lemma unfold_right_base A C q' q w :
  right_base A C q' q w -> right_base (T A) (U C) (U q') (U q) (U w).
Proof.
  destruct A as [|Xs Z|k g A t u]; cbn [right_base unfold_ty].
  - intros (w' & o & ->). exists (U w'), (U o).
    rewrite unfold_based, !unfold_wk. f_equal.
    exact (f_equal hom_of (unfold_followed star C q')).
  - intros ->. apply unfold_wk.
  - intros (w' & o & ->). exists (U w'), (U o).
    rewrite unfold_based, !unfold_wk. f_equal.
    exact (f_equal hom_of (unfold_followed (cell k g A t u) C q')).
Qed.

Local Definition cov_image vis hid bz t := cov (Es vis) (Es hid) (B' bz) (U t).
Local Definition fixed_image vis hid bz t := fixed (Es vis) (Es hid) (B' bz) (U t).
Local Definition placed_image m vis hid bz P := placed m (Es vis) (Es hid) (B' bz) (Sg' P).
Local Definition entries_image m vis hid bz es := all_entries m (Es vis) (Es hid) (B' bz) (Es es).
Local Definition entry_image m vis hid bz es e := entry_ok m (Es vis) (Es hid) (B' bz) (Es es) (E e).
Local Definition between_image m vis hid bz es Xs Z := between m (Es vis) (Es hid) (B' bz) (Es es) (Args Xs) (U Z).
Local Definition carrier_image vis hid bz es t := from_carrier (Es vis) (Es hid) (B' bz) (Es es) (U t).
Local Definition fixed_map_image vis hid bz N P n := fixed_map (Es vis) (Es hid) (B' bz) (U N) (U P) (U n).
Local Definition star_image vis hid bz w := star_term (Es vis) (Es hid) (B' bz) (V w).
Local Definition family_image vis hid bz N F := family_ok (Es vis) (Es hid) (B' bz) (U N) (F' F).
Local Definition lies_image hid Z vis S_ q := lies_over (Es hid) (U Z) (Es vis) (U S_) (U q).
Local Definition list_image hid Z vis Xs q := list_over (Es hid) (U Z) (Es vis) (Args Xs) (U q).
Local Definition slice_image hid Z vis es := sliced (Es hid) (U Z) (Es vis) (Es es).
Local Definition origin_image hid Z N E p := slice_value_origin (Es hid) (U Z) (U N) (U E) (U p).

Local Lemma unfold_placement_family :
  (forall vis hid bz t, cov vis hid bz t -> cov_image vis hid bz t) /\
  (forall vis hid bz t, fixed vis hid bz t -> fixed_image vis hid bz t) /\
  (forall m vis hid bz P, placed m vis hid bz P -> placed_image m vis hid bz P) /\
  (forall m vis hid bz es, all_entries m vis hid bz es -> entries_image m vis hid bz es) /\
  (forall m vis hid bz es e, entry_ok m vis hid bz es e -> entry_image m vis hid bz es e) /\
  (forall m vis hid bz es Xs Z, between m vis hid bz es Xs Z -> between_image m vis hid bz es Xs Z) /\
  (forall vis hid bz es X, from_carrier vis hid bz es X -> carrier_image vis hid bz es X) /\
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
  - intros vis hid bz t fixed IH. now apply cov_fixed.
  - intros vis hid bz i place. apply cov_carrier. unfold is_place. now rewrite unfold_comp_index.
  - intros vis hid bz base' P i m carrier index direction based placed IH.
    change (cov (Es vis) (Es hid) (B' bz) (gen (Sg' P) i)).
    apply cov_form with (m := m) (b := B' base').
    + rewrite unfold_sg_size. destruct P. now apply unfold_carrier_at.
    + now rewrite unfold_sg_size.
    + now destruct P.
    + destruct based as [->| ->]; [now left|now right].
    + exact IH.
  - intros vis hid bz t given. apply fixed_over. now apply unfold_fixed_in.
  - intros vis hid bz w some star IH. unfold fixed_image.
    rewrite unfold_wk, unfold_val_total, <- (unfold_entry_width h b vis).
    apply fixed_total; [now apply unfold_base_some|exact IH].
  - intros vis hid Z. unfold fixed_image. rewrite unfold_wk, unfold_core by exact primitives.
    rewrite <- (unfold_entry_width h b vis). apply fixed_core.
  - intros m vis hid bz [d es] all IH full close. apply placed_sg.
    + exact IH.
    + change (Forall full_entry (Es es)).
      unfold unfold_entries. rewrite Forall_map. eapply Forall_impl; [|exact full].
      intros e. apply unfold_full_entry.
    + now apply unfold_closed.
  - intros. apply no_entries.
  - intros. now apply more_entries.
  - intros. apply ok_carrier. now apply unfold_closed.
  - intros m vis hid bz es B mode given IH. apply ok_proj; [exact mode|].
    change (fixed (carrier :: Es (es ++ vis)) (Es hid) (B' bz) (U B)) in IH.
    now rewrite unfold_places_app in IH.
  - intros m vis hid bz es v s mode shape. apply ok_el; [exact mode|].
    destruct es as [|e es]; [contradiction|]. destruct e; try contradiction; [exact I|].
    now apply unfold_base_some.
  - intros m vis hid bz es A r close maps records sides IH star.
    change (entry_ok m (Es vis) (Es hid) (B' bz) (Es es) (field (T A) r)).
    apply ok_field.
    + now apply unfold_closed.
    + now apply unfold_maps.
    + rewrite unfold_base_type. now apply unfold_recorded_list.
    + now rewrite unfold_base_type.
    + rewrite unfold_el_of, unfold_target_of by exact body_nonvariable.
      rewrite unfold_base_type. cbn [fst]. unfold unfold_args. rewrite length_map.
      intros found. destruct star as [shape width]; [now destruct (el_of es (target_of A))|].
      split; [now apply unfold_star_type|exact width].
  - intros m vis hid bz es A r w mode projection earlier. apply ok_over; [exact mode| |].
    + change (proj_of (Es es) (target_of (T A)) <> None).
      rewrite unfold_target_of, unfold_proj_of by exact body_nonvariable.
      now destruct (proj_of es (target_of A)).
    + now apply unfold_over_ctx.
  - intros m vis hid bz es w r X v s G mode earlier unprojected declaration term IH sign record.
    change (entry_ok m (Es vis) (Es hid) (B' bz) (Es es) (over_value (V w) r)).
    eapply ok_over_value with (X := X) (v := v) (s := s) (G := Args G).
    + exact mode.
    + rewrite unfold_from_declaration. now apply unfold_value_over_ctx.
    + now apply unfold_field_unprojected.
    + exact (unfold_declared_value h b es w X v s G declaration).
    + unfold star_image in IH. now rewrite unfold_places_app in IH.
    + now rewrite unfold_value_sign.
    + rewrite <- unfold_val_total. now apply unfold_recorded.
  - intros m vis hid bz es w c i r k g A t u v s G mode earlier unprojected
      declaration family gap inverse records.
    change (entry_ok m (Es vis) (Es hid) (B' bz) (Es es) (over_cell (U w) (U c) (Args i) r)).
    eapply ok_over_cell with (k := k) (g := g) (A := T A) (t := U t) (u := U u) (v := v) (s := s) (G := Args G).
    + exact mode.
    + rewrite unfold_from_declaration.
      change (Forall (over_ctx (from_declaration es)) (Args (w :: c :: i))).
      unfold unfold_args. rewrite Forall_map. eapply Forall_impl; [|exact earlier].
      intros X. apply unfold_over_ctx.
    + now apply unfold_field_unprojected.
    + rewrite unfold_declared. destruct (declared es) as [[D rs] o].
      cbn [fst] in *. now rewrite declaration.
    + now rewrite unfold_target_family_lookup, family.
    + exact gap.
    + unfold unfold_args. rewrite length_map. now destruct k, A.
    + now apply unfold_cell_transport_records.
  - intros m vis hid bz es k F G r bs mode closed Fterm FIH Gterm GIH source signs
      last lastIH other otherIH target targetIH boundaries record.
    change (entry_ok m (Es vis) (Es hid) (B' bz) (Es es) (star_cell k (V F) (V G) r (Pairs bs))).
    apply ok_star_cell.
    + exact mode.
    + now apply unfold_closed.
    + unfold star_image in FIH. now rewrite unfold_places_app in FIH.
    + unfold star_image in GIH. now rewrite unfold_places_app in GIH.
    + now rewrite <- !unfold_val_source, source.
    + now rewrite !unfold_value_sign.
    + rewrite <- unfold_val_source. exact lastIH.
    + rewrite <- unfold_val_source. unfold cov_image in otherIH. now rewrite unfold_places_app in otherIH.
    + rewrite unfold_star_target. unfold cov_image in targetIH. now rewrite unfold_places_app in targetIH.
    + rewrite length_map. intros image. apply boundaries. now intros ->.
    + rewrite unfold_star_source. now apply unfold_recorded.
  - intros vis hid bz es w r X v s G earlier unprojected declaration term IH sign record.
    change (entry_ok AnySignature (Es vis) (Es hid) (B' bz) (Es es) (over_value_first (V w) r)).
    eapply ok_over_value_first with (X := X) (v := v) (s := s) (G := Args G).
    + rewrite unfold_from_declaration. now apply unfold_value_over_ctx.
    + now apply unfold_field_unprojected.
    + exact (unfold_declared_value h b es w X v s G declaration).
    + unfold star_image in IH. now rewrite unfold_places_app in IH.
    + now rewrite unfold_value_sign.
    + rewrite <- unfold_val_total. now apply unfold_recorded.
  - intros vis hid bz es w r k g A t u v s G earlier unprojected declaration family gap records.
    eapply ok_over_cell_first with (k := k) (g := g) (A := T A) (t := U t) (u := U u) (v := v) (s := s) (G := Args G).
    + rewrite unfold_from_declaration. now apply unfold_over_ctx.
    + now apply unfold_field_unprojected.
    + rewrite unfold_declared. destruct (declared es) as [[D rs] o].
      cbn [fst] in *. now rewrite declaration.
    + now rewrite unfold_target_family_lookup, family.
    + exact gap.
    + now apply unfold_cell_transport_records.
  - intros vis hid bz es F G r bs closed Fterm FIH Gterm GIH source signs cov IH target targetIH record.
    change (entry_ok AnySignature (Es vis) (Es hid) (B' bz) (Es es) (star_cell_first (V F) (V G) r (Pairs bs))).
    apply ok_star_cell_first.
    + now apply unfold_closed.
    + unfold star_image in FIH. now rewrite unfold_places_app in FIH.
    + unfold star_image in GIH. now rewrite unfold_places_app in GIH.
    + now rewrite <- !unfold_val_source, source.
    + now rewrite !unfold_value_sign.
    + rewrite <- unfold_val_source. unfold cov_image in IH. now rewrite unfold_places_app in IH.
    + rewrite unfold_star_target. unfold cov_image in targetIH. now rewrite unfold_places_app in targetIH.
    + rewrite unfold_star_source. now apply unfold_recorded.
  - intros m vis hid bz es Xs Z mode sources sourceIH target targetIH pure.
    apply between_any; [exact mode| | |now apply unfold_not_total].
    + eapply unfold_forall_all; [exact sourceIH|]. intros X IH.
      unfold cov_image in IH. now rewrite unfold_places_app in IH.
    + unfold cov_image in targetIH. now rewrite unfold_places_app in targetIH.
  - intros m vis hid bz es Xs i mode sources sourceIH carrier.
    apply between_first; [exact mode| |now apply unfold_carrier_at].
    eapply unfold_forall_all; [exact sourceIH|]. intros X IH.
    unfold cov_image in IH. now rewrite unfold_places_app in IH.
  - intros m vis hid bz es Ks X Ks' Z mode before beforeIH source sourceIH after afterIH target targetIH pure.
    unfold between_image, unfold_args. rewrite map_app. cbn [map].
    apply between_last; [exact mode| |exact sourceIH| | |now apply unfold_not_total].
    + eapply unfold_forall_all; [exact beforeIH|]. intros Y IH.
      unfold fixed_image in IH. now rewrite unfold_places_app in IH.
    + eapply unfold_forall_all; [exact afterIH|]. intros Y IH.
      unfold fixed_image in IH. now rewrite unfold_places_app in IH.
    + unfold cov_image in targetIH. now rewrite unfold_places_app in targetIH.
  - intros. apply from_X. now apply unfold_carrier_at.
  - intros vis hid bz es i N P n x flip g carrier gap fixedN NIH fixedP PIH fixedn nIH.
    unfold carrier_image. cbn [unfold_tm]. fold (unfold_sg h b). rewrite unfold_comma_ob_sg.
    apply from_XN; [now apply unfold_carrier_at|exact gap| | |].
    + unfold fixed_image in NIH. now rewrite unfold_places_app in NIH.
    + unfold fixed_image in PIH. now rewrite unfold_places_app in PIH.
    + unfold fixed_map_image in nIH. now rewrite unfold_places_app in nIH.
  - intros vis hid bz es i N F x M G flip r carrier absent fixedN NIH familyF FIH familyG GIH.
    unfold carrier_image. cbn [unfold_tm]. fold (unfold_sg h b). rewrite unfold_star_comma_sg.
    apply from_XN_star.
    + now apply unfold_carrier_at.
    + destruct x; [discriminate|]. intros _. now rewrite (absent eq_refl).
    + unfold fixed_image in NIH. now rewrite unfold_places_app in NIH.
    + unfold family_image in FIH. now rewrite unfold_places_app in FIH.
    + unfold family_image in GIH. now rewrite unfold_places_app in GIH.
  - intros. apply fixed_map_over. now apply unfold_fixed_in.
  - intros vis hid bz w some star IH. unfold fixed_map_image.
    rewrite !unfold_wk, unfold_val_total, unfold_val_source, unfold_val_map, <- (unfold_entry_width h b vis).
    apply fixed_map_total; [now apply unfold_base_some|exact IH].
  - intros. now apply pulled_ok.
  - intros. now apply itself_ok.
  - intros vis hid bz Z P m mode base baseIH placement IH over slice sliceIH.
    apply structure_ok with (m := m); [now destruct P| | | |].
    + destruct baseIH as [cov covIH|eq ignored]; [now left|right].
      destruct bz as [B|]; [|discriminate]. cbn [option_map] in eq.
      injection eq as <-.
      change (Some (wk (vis_width (Es vis)) (U B)) = Some (U (wk (vis_width vis) B))).
      now rewrite unfold_entry_width, unfold_wk.
    + unfold placed_image in IH. now rewrite unfold_places_app in IH.
    + destruct P. now apply unfold_over_core.
    + destruct P. unfold slice_image in sliceIH. now rewrite unfold_places_app in sliceIH.
  - intros vis hid bz N v s G fixed parts size. apply family_over.
    + now apply unfold_fixed_in.
    + unfold unfold_args. rewrite Forall_map, <- unfold_places_app, unfold_entry_width.
      eapply Forall_impl; [|exact parts]. intros X. apply unfold_over_ctx.
    + unfold unfold_args. now rewrite length_map.
  - intros vis hid bz i F found. apply family_el. now rewrite <- unfold_places_app, unfold_el_of, found.
  - intros vis hid bz w some term IH. unfold family_image.
    change (family_ok (Es vis) (Es hid) (B' bz) (U (wk (vis_width vis) (val_source w))) (Val (V (wk_value (vis_width vis) w)))).
    rewrite unfold_wk, unfold_val_source, unfold_wk_value, <- (unfold_entry_width h b vis).
    apply family_value; [now apply unfold_base_some|exact IH].
  - intros. unfold lies_image. rewrite unfold_id_ob, unfold_core_at by exact primitives.
    apply lies_core.
  - intros hid Z vis S_ q core source projection. unfold lies_image.
    apply lies_fixed; [|now apply unfold_fixed_in|now apply unfold_fixed_in].
    rewrite unfold_entry_width, <- unfold_core by exact primitives. now apply unfold_over_ctx.
  - intros hid Z vis i A carrier lookup shape.
    eapply lies_carrier with (A := T A).
    + now apply unfold_carrier_at.
    + eapply unfold_carrier_map_lookup; eassumption.
    + rewrite <- unfold_wk_ty, shape. cbn [unfold_ty map]. fold (unfold_tm h b). now rewrite unfold_core_at.
  - intros hid Z vis i F q found source IH. unfold lies_image.
    rewrite unfold_thenm, unfold_family_total, unfold_family_map, unfold_core_at by exact primitives.
    apply lies_el.
    + now rewrite unfold_el_of, found.
    + exact IH.
  - intros hid Z vis E0 p origin IH. unfold lies_image, origin_image in *.
    rewrite !unfold_wk, <- (unfold_entry_width h b vis).
    apply lies_value. rewrite unfold_core in IH by exact primitives. exact IH.
  - intros. unfold lies_image. rewrite unfold_disk_proj, unfold_with_disk, unfold_core_at by exact primitives.
    now apply lies_disk.
  - intros hid Z vis P over placement IH slice sliceIH. unfold lies_image.
    cbn [unfold_tm]. apply lies_structure.
    + rewrite unfold_entry_width, <- unfold_wk. destruct P. now apply unfold_over_core.
    + destruct P. exact IH.
    + destruct P. exact sliceIH.
  - intros hid Z vis flip g N X P n x q source IH data dataIH S_.
    unfold lies_image, S_. rewrite unfold_thenm, unfold_core_at by exact primitives.
    cbn [unfold_tm]. fold (unfold_sg h b). rewrite unfold_comma_ob_sg.
    apply lies_comma; [exact IH|].
    destruct dataIH as [fixed ignored|fibre_data fibre].
    + destruct fixed as (fixN & fixP & fixn). left. repeat split; now apply unfold_fixed_in.
    + destruct fibre as [base ignored same rest]. destruct rest as [leg ignored' original incl].
      right. repeat split; [rewrite base; now apply unfold_core_at|now rewrite leg|exact incl].
  - intros hid Z vis flip N X F x M G r q source IH fixed S_.
    unfold lies_image, S_. rewrite unfold_thenm, unfold_core_at by exact primitives.
    cbn [unfold_tm]. fold (unfold_sg h b). rewrite unfold_star_comma_sg. apply lies_star_comma; [exact IH|].
    now apply unfold_fixed_in.
  - intros. apply over_one. assumption.
  - intros. unfold list_image. rewrite unfold_on_disk, unfold_disk_list_proj, unfold_core_at by exact primitives.
    now apply over_disk.
  - intros. apply sliced_nil.
  - intros hid Z vis es p tail IH C projection. apply sliced_carrier; [exact IH|].
    unfold C in projection. destruct projection as [->|[r ->]].
    + left. cbn [unfold_entry]. fold (unfold_tm h b). now rewrite unfold_core_at_carrier.
    + right. exists r. cbn [unfold_entry unfold_ty map]. fold (unfold_tm h b). now rewrite unfold_core_at_carrier.
  - intros hid Z vis es e shape tail IH. apply sliced_star; [now destruct e|exact IH].
  - intros hid Z vis es A r Xs i q q' w tail IH shape carrier sources sIH target tIH base.
    change (sliced (Es hid) (U Z) (Es vis) (over (U w) :: field (T A) r :: Es es)).
    eapply sliced_first with (Xs := Args Xs) (q := U q) (q' := U q').
    + exact IH.
    + now rewrite unfold_base_type, shape.
    + now apply unfold_carrier_at.
    + unfold list_image in sIH. now rewrite unfold_places_app in sIH.
    + unfold lies_image in tIH. now rewrite unfold_places_app in tIH.
    + rewrite <- unfold_places_app, <- unfold_core_at by exact primitives.
      now apply unfold_right_base.
  - intros hid Z vis es A r Xs W q tail IH shape fixed sources sIH.
    change (sliced (Es hid) (U Z) (Es vis) (field (T A) r :: Es es)).
    eapply sliced_fixed with (Xs := Args Xs) (T := U W) (q := U q).
    + exact IH.
    + now rewrite unfold_base_type, shape.
    + rewrite <- unfold_places_app. now apply unfold_fixed_in.
    + unfold list_image in sIH. now rewrite unfold_places_app in sIH.
  - intros hid Z vis es A r r' Xs W q q' w tail IH shape sources sIH target tIH C base c.
    unfold slice_image. cbn [unfold_entries map unfold_entry].
    fold (unfold_ty h b).
    rewrite unfold_eqT, unfold_ty_of.
    change (sliced (Es hid) (U Z) (Es vis)
      (field (eqT (ty_of (hom_of (unfold_cel h b c))) (term (unfold_cel h b c)) (U w)) r'
        :: field (T A) r :: Es es)).
    unfold c, C. rewrite unfold_followed, unfold_core_at, unfold_places_app by exact primitives.
    eapply sliced_last with (Xs := Args Xs) (T := U W) (q := U q).
    + exact IH.
    + now rewrite unfold_base_type, shape.
    + unfold list_image in sIH. now rewrite unfold_places_app in sIH.
    + unfold lies_image in tIH. now rewrite unfold_places_app in tIH.
    + rewrite <- unfold_places_app, <- unfold_core_at by exact primitives.
      now apply unfold_right_base.
  - intros hid Z vis es k F G r bs q tail IH term tIH source sIH.
    change (sliced (Es hid) (U Z) (Es vis) (star_cell k (V F) (V G) r (Pairs bs) :: Es es)).
    eapply sliced_cone with (q := U q); [exact IH| |].
    + unfold star_image in tIH. now rewrite unfold_places_app in tIH.
    + rewrite <- unfold_val_source. unfold lies_image in sIH. now rewrite unfold_places_app in sIH.
  - intros hid Z i F found. unfold origin_image.
    rewrite unfold_family_total, unfold_family_map.
    apply slice_origin_el. now rewrite unfold_el_of, found.
  - intros hid Z B P term IH. unfold origin_image, star_image in *.
    rewrite unfold_val_source. cbn [unfold_value unfold_tm].
    apply slice_origin_structure. exact IH.
  - intros hid Z S_ t N E0 p source sourceIH. unfold origin_image.
    rewrite unfold_pull, unfold_pull_part. apply slice_origin_pull.
    destruct sourceIH as [original IH | original _].
    + now left.
    + right. destruct original as (base & total & map0). rewrite unfold_entry_width.
      repeat split; now apply unfold_over_ctx.
Qed.

Lemma unfold_cov vis hid bz t :
  cov vis hid bz t -> cov (Es vis) (Es hid) (B' bz) (U t).
Proof. exact (Logic.proj1 unfold_placement_family vis hid bz t). Qed.

Lemma unfold_star_term vis hid bz w :
  star_term vis hid bz w -> star_term (Es vis) (Es hid) (B' bz) (V w).
Proof. destruct unfold_placement_family as (_ & _ & _ & _ & _ & _ & _ & _ & star & _). exact (star vis hid bz w). Qed.

Lemma unfold_first_or_last P : first_or_last P -> first_or_last (Sg' P).
Proof.
  destruct unfold_placement_family as (_ & _ & placed & _ & _ & _ & _ & _ & _ & _ & _ & _ & sliced & _).
  intros [plain|Z placement over slice].
  - apply ordinary_signature. destruct P. exact (placed _ _ _ _ _ plain).
  - apply core_slice_signature with (Z := U Z).
    + destruct P. exact (placed _ _ _ _ _ placement).
    + destruct P. now apply unfold_over_core.
    + destruct P. exact (sliced _ _ _ _ slice).
Qed.

Lemma unfold_any_signature P : any_signature P -> any_signature (Sg' P).
Proof.
  destruct unfold_placement_family as (_ & _ & _ & all & _).
  destruct P as [d es]. intros [placement full]. split.
  - destruct placement as [plain|[Z [slice over]]].
    + left. exact (all _ _ _ _ _ plain).
    + right. exists (U Z). split; [exact (all _ _ _ _ _ slice)|now apply unfold_over_core].
  - destruct es as [|e es]; [exact I|]. change (Forall full_entry (Es es)).
    unfold unfold_entries. rewrite Forall_map. eapply Forall_impl; [|exact full].
    intros later_entry. apply unfold_full_entry.
Qed.
End Placement.
