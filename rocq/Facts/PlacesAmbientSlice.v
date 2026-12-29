(* Reconstruct a slice once its original source and target projections have
   been transported in the matching ordinary placement context. *)
From CaTTExp.Kernel Require Import Places.
From CaTTExp.Facts Require Import ConeSubstitution PlacesAmbientFrame PlacesAmbientPlacement
  PlacesAmbientSyntax PostcompositionSubstitution RenamingSyntax SourceSubstitution
  StructureSourceSubstitution.

Definition slice_base f hid Z := sub (up_sub (total entry_size hid) f) Z.

Definition slice_prefix_after f hid Z vis es :=
  sliced (place_hidden f hid) (slice_base f hid Z) (place_visible f vis hid)
    (place_entries f vis hid es).

Definition slice_entries_after f m hid Z vis es :=
  all_entries m (place_visible f vis hid) (place_hidden f hid) (Some (slice_base f hid Z))
    (place_entries f vis hid es).

Definition slice_entry_after f m hid Z vis es e :=
  entry_ok m (place_visible f vis hid) (place_hidden f hid) (Some (slice_base f hid Z))
    (place_entries f vis hid es) (sub_entry (place_entry_sub f vis hid es) e).

(* Exact source projections are needed only when an annotation records them. *)
Definition slice_comparison es A C T q' w e : Prop :=
  or (exists i, and (T = var i) (and (is_carrier es i = true) (e = over w)))
     (exists r', e = field (eqT (ty_of (hom_of (followed A C q'))) (term (followed A C q')) w) r').

Definition aligned_displayed_field_sources_transport : Prop :=
  forall f m hid Z vis es A r Xs T q q' w annotation,
    m <> AnySignature ->
    sliced hid Z vis es -> slice_prefix_after f hid Z vis es ->
    all_entries m vis hid (Some Z) es -> slice_entries_after f m hid Z vis es ->
    entry_ok m vis hid (Some Z) es (field A r) ->
    slice_entry_after f m hid Z vis es (field A r) ->
    base_type A = (Xs, T) ->
    list_over hid Z (es ++ vis) Xs q -> lies_over hid Z (es ++ vis) T q' ->
    right_base A (core_at (es ++ vis) Z) q' q w ->
    slice_comparison es A (core_at (es ++ vis) Z) T q' w annotation ->
    entry_ok m vis hid (Some Z) (field A r :: es) annotation ->
    slice_entry_after f m hid Z vis (field A r :: es) annotation ->
    list_over (place_hidden f hid) (slice_base f hid Z)
      (place_entries f vis hid es ++ place_visible f vis hid)
      (sub_args (place_entry_sub f vis hid es) Xs) (sub (place_entry_sub f vis hid es) q).

(* The fixed-target constructor can choose any projection of its sources. *)
Definition aligned_fixed_field_sources_transport : Prop :=
  forall f m hid Z vis es A r Xs T q,
    m <> AnySignature ->
    sliced hid Z vis es -> slice_prefix_after f hid Z vis es ->
    all_entries m vis hid (Some Z) es -> slice_entries_after f m hid Z vis es ->
    entry_ok m vis hid (Some Z) es (field A r) ->
    slice_entry_after f m hid Z vis es (field A r) ->
    base_type A = (Xs, T) -> fixed_in (es ++ vis) hid T ->
    list_over hid Z (es ++ vis) Xs q ->
    exists projection,
      list_over (place_hidden f hid) (slice_base f hid Z)
        (place_entries f vis hid es ++ place_visible f vis hid)
        (sub_args (place_entry_sub f vis hid es) Xs) projection.

Definition aligned_carrier_field_targets_transport : Prop :=
  forall f hid Z vis es i q,
    slice_prefix_after f hid Z vis es -> is_carrier es i = true ->
    lies_over hid Z (es ++ vis) (var i) q ->
    lies_over (place_hidden f hid) (slice_base f hid Z)
      (place_entries f vis hid es ++ place_visible f vis hid)
      (sub (place_entry_sub f vis hid es) (var i)) (sub (place_entry_sub f vis hid es) q).

(* An equality annotation records the target projection in its own type. *)
Definition aligned_equality_field_targets_transport : Prop :=
  forall f m hid Z vis es A r Xs T q q' w r',
    let C := core_at (es ++ vis) Z in
    let c := followed A C q' in
    let annotation := field (eqT (ty_of (hom_of c)) (term c) w) r' in
    m <> AnySignature ->
    sliced hid Z vis es -> slice_prefix_after f hid Z vis es ->
    all_entries m vis hid (Some Z) es -> slice_entries_after f m hid Z vis es ->
    entry_ok m vis hid (Some Z) es (field A r) ->
    slice_entry_after f m hid Z vis es (field A r) ->
    base_type A = (Xs, T) ->
    list_over hid Z (es ++ vis) Xs q -> lies_over hid Z (es ++ vis) T q' ->
    right_base A C q' q w ->
    entry_ok m vis hid (Some Z) (field A r :: es) annotation ->
    slice_entry_after f m hid Z vis (field A r :: es) annotation ->
    lies_over (place_hidden f hid) (slice_base f hid Z)
      (place_entries f vis hid es ++ place_visible f vis hid)
      (sub (place_entry_sub f vis hid es) T) (sub (place_entry_sub f vis hid es) q').

Definition aligned_field_projections_transport : Prop :=
  aligned_displayed_field_sources_transport /\ aligned_fixed_field_sources_transport /\
    aligned_equality_field_targets_transport.

Definition aligned_cone_projection_transport : Prop :=
  forall f m hid Z vis es k F G r bs q,
    m = LastOnly ->
    sliced hid Z vis es -> slice_prefix_after f hid Z vis es ->
    all_entries m vis hid (Some Z) es -> slice_entries_after f m hid Z vis es ->
    entry_ok m vis hid (Some Z) es (star_cell k F G r bs) ->
    slice_entry_after f m hid Z vis es (star_cell k F G r bs) ->
    lies_over hid Z (es ++ vis) (val_source F) q ->
    exists projection,
      lies_over (place_hidden f hid) (slice_base f hid Z)
        (place_entries f vis hid es ++ place_visible f vis hid)
        (sub (place_entry_sub f vis hid es) (val_source F)) projection.

Local Lemma entries_cons_inv m vis hid bz e es :
  all_entries m vis hid bz (e :: es) ->
  and (all_entries m vis hid bz es) (entry_ok m vis hid bz es e).
Proof. intros all. now inversion all. Qed.

Local Lemma field_entry_maps m vis hid bz es A r :
  entry_ok m vis hid bz es (field A r) -> of_maps A.
Proof. intros valid. now inversion valid. Qed.

Lemma cone_entry_value m vis hid bz es k F G r bs :
  entry_ok m vis hid bz es (star_cell k F G r bs) -> star_term (es ++ vis) hid bz F.
Proof. intros valid. now inversion valid. Qed.

Local Lemma place_entry_sub_next f vis hid e es i :
  place_entry_sub f vis hid (e :: es) i =
  up_sub (entry_size e) (place_entry_sub f vis hid es) i.
Proof.
  unfold place_entry_sub, place_visible_sub. cbn [app total].
  symmetry. apply up_sub_nested.
Qed.

Lemma place_core_at f hid Z vis es :
  sub (place_entry_sub f vis hid es) (core_at (es ++ vis) Z) =
  core_at (place_entries f vis hid es ++ place_visible f vis hid) (slice_base f hid Z).
Proof.
  rewrite <- place_visible_app. unfold place_visible, place_entry_sub, place_visible_sub, slice_base.
  rewrite total_entry_size_app, <- core_at_substituted_entries.
  apply SourceSubstitution.sub_agree. intro i. symmetry. apply up_sub_nested.
Qed.

Local Lemma slice_last_annotation_substitution f A C q' w :
  of_maps A ->
  let c := followed A C q' in
  let c' := followed (sub_ty f A) (sub f C) (sub f q') in
  sub_ty (up_sub 1 f) (eqT (ty_of (hom_of c)) (term c) w) =
  eqT (ty_of (hom_of c')) (term c') (sub (up_sub 1 f) w).
Proof.
  intros maps c c'.
  pose proof (followed_ambient_substitution f A C q' maps) as same.
  fold c c' in same.
  pose proof (f_equal hom_of same) as hom_eq.
  pose proof (f_equal term same) as term_eq.
  change (sub_hom (up_sub 1 f) (hom_of c) = hom_of c') in hom_eq.
  change (sub (up_sub 1 f) (term c) = term c') in term_eq.
  now rewrite subst_eqT, <- ty_of_substitution, hom_eq, term_eq.
Qed.

Theorem aligned_sliced_ambient_from_projections
    (field_projections : aligned_field_projections_transport)
    (carrier_targets : aligned_carrier_field_targets_transport)
    (cone_projection : aligned_cone_projection_transport)
    f m hid Z vis es :
  m <> AnySignature ->
  sliced hid Z vis es ->
  all_entries m vis hid (Some Z) es ->
  all_entries m (place_visible f vis hid) (place_hidden f hid) (Some (slice_base f hid Z))
    (place_entries f vis hid es) ->
  slice_prefix_after f hid Z vis es.
Proof.
  destruct field_projections as (map_displayed_sources & map_fixed_sources & map_equality_target).
  intros directional sliced_prefix.
  induction sliced_prefix as
    [hid Z vis
    |hid Z vis es p prefix IH C projection
    |hid Z vis es e shape prefix IH
    |hid Z vis es A r Xs i q q' w prefix IH base carrier sources target right
    |hid Z vis es A r Xs T q prefix IH base fixed sources
    |hid Z vis es A r r' Xs T q q' w prefix IH base sources target C right comparison
    |hid Z vis es k F G r bs q prefix IH projects];
    intros old_place new_place.
  - apply sliced_nil.
  - destruct (entries_cons_inv _ _ _ _ _ _ old_place) as [old_place' _].
    destruct (entries_cons_inv _ _ _ _ _ _ old_place') as [old_tail _].
    rewrite !place_entry_sub_cons in new_place. cbn [sub_entry tr_entry] in new_place.
    destruct (entries_cons_inv _ _ _ _ _ _ new_place) as [new_place' _].
    destruct (entries_cons_inv _ _ _ _ _ _ new_place') as [new_tail _].
    unfold slice_prefix_after. rewrite !place_entry_sub_cons.
    apply sliced_carrier; [exact (IH old_tail new_tail)|].
    unfold C in projection. destruct projection as [->|[r ->]].
    + left.
      change (proj (sub (place_entry_sub f vis hid (carrier :: es)) (core_at ((carrier :: es) ++ vis) Z)) =
        proj (core_at (carrier :: place_entries f vis hid es ++ place_visible f vis hid) (slice_base f hid Z))).
      rewrite place_core_at, place_entry_sub_cons. reflexivity.
    + right. exists r.
      change (field (maps [sub (place_entry_sub f vis hid (carrier :: es)) (var 0)]
        (sub (place_entry_sub f vis hid (carrier :: es)) (core_at ((carrier :: es) ++ vis) Z))) r =
        field (maps [var 0]
          (core_at (carrier :: place_entries f vis hid es ++ place_visible f vis hid) (slice_base f hid Z))) r).
      rewrite place_core_at, place_entry_sub_cons.
      rewrite place_entry_sub_var; [reflexivity|cbn [total entry_size]; lia].
  - destruct (entries_cons_inv _ _ _ _ _ _ old_place) as [old_tail _].
    rewrite place_entry_sub_cons in new_place.
    destruct (entries_cons_inv _ _ _ _ _ _ new_place) as [new_tail _].
    unfold slice_prefix_after. rewrite place_entry_sub_cons. apply sliced_star.
    + now destruct e.
    + exact (IH old_tail new_tail).
  - destruct (entries_cons_inv _ _ _ _ _ _ old_place) as [old_field_prefix old_annotation].
    destruct (entries_cons_inv _ _ _ _ _ _ old_field_prefix) as [old_tail old_field].
    rewrite !place_entry_sub_cons in new_place.
    destruct (entries_cons_inv _ _ _ _ _ _ new_place) as [new_field_prefix new_annotation].
    destruct (entries_cons_inv _ _ _ _ _ _ new_field_prefix) as [new_tail new_field].
    pose proof (IH old_tail new_tail) as tail'.
    assert (annotation : slice_comparison es A (core_at (es ++ vis) Z) (var i) q' w (over w)).
    { left. exists i. repeat split; assumption. }
    assert (new_over : slice_entry_after f m hid Z vis (field A r :: es) (over w)).
    { unfold slice_entry_after. now rewrite place_entry_sub_cons. }
    pose proof (map_displayed_sources f m hid Z vis es A r Xs (var i) q q' w (over w)
      directional prefix tail' old_tail new_tail old_field new_field base sources target right
      annotation old_annotation new_over) as sources'.
    pose proof (carrier_targets f hid Z vis es i q' tail' carrier target) as target'.
    assert (kept : sub (place_entry_sub f vis hid es) (var i) = var i)
      by now apply place_entry_sub_var, is_carrier_inside.
    rewrite kept in target'. unfold slice_prefix_after. rewrite !place_entry_sub_cons.
    change (sliced (place_hidden f hid) (slice_base f hid Z) (place_visible f vis hid)
      (over (sub (place_entry_sub f vis hid (field A r :: es)) w) ::
       field (sub_ty (place_entry_sub f vis hid es) A) r :: place_entries f vis hid es)).
    rewrite (SourceSubstitution.sub_agree w _ _ (place_entry_sub_next f vis hid (field A r) es)).
    eapply sliced_first; [exact tail'| | |exact sources'|exact target'|].
    + rewrite base_type_substitution, base; [cbn [fst snd]; now rewrite kept|exact (field_entry_maps _ _ _ _ _ _ _ old_field)].
    + unfold place_entries. now rewrite is_carrier_substituted_entries.
    + rewrite <- place_core_at. apply right_base_ambient_substitution; [exact (field_entry_maps _ _ _ _ _ _ _ old_field)|exact right].
  - destruct (entries_cons_inv _ _ _ _ _ _ old_place) as [old_tail old_field].
    rewrite place_entry_sub_cons in new_place.
    destruct (entries_cons_inv _ _ _ _ _ _ new_place) as [new_tail new_field].
    pose proof (IH old_tail new_tail) as tail'.
    destruct (map_fixed_sources f m hid Z vis es A r Xs T q
      directional prefix tail' old_tail new_tail old_field new_field base fixed sources) as [projection sources'].
    unfold slice_prefix_after. rewrite place_entry_sub_cons.
    eapply sliced_fixed; [exact tail'| | |exact sources'].
    + rewrite base_type_substitution, base; [reflexivity|exact (field_entry_maps _ _ _ _ _ _ _ old_field)].
    + rewrite <- place_visible_app. apply fixed_in_substituted_entries. exact fixed.
  - destruct (entries_cons_inv _ _ _ _ _ _ old_place) as [old_field_prefix old_annotation].
    destruct (entries_cons_inv _ _ _ _ _ _ old_field_prefix) as [old_tail old_field].
    rewrite !place_entry_sub_cons in new_place.
    destruct (entries_cons_inv _ _ _ _ _ _ new_place) as [new_field_prefix new_annotation].
    destruct (entries_cons_inv _ _ _ _ _ _ new_field_prefix) as [new_tail new_field].
    pose proof (IH old_tail new_tail) as tail'.
    set (annotation := field (eqT (ty_of (hom_of comparison)) (term comparison) w) r').
    assert (written : slice_comparison es A (core_at (es ++ vis) Z) T q' w annotation).
    { right. now exists r'. }
    assert (new_comparison : slice_entry_after f m hid Z vis (field A r :: es) annotation).
    { unfold slice_entry_after. now rewrite place_entry_sub_cons. }
    pose proof (map_displayed_sources f m hid Z vis es A r Xs T q q' w annotation
      directional prefix tail' old_tail new_tail old_field new_field base sources target right
      written old_annotation new_comparison) as sources'.
    pose proof (map_equality_target f m hid Z vis es A r Xs T q q' w r'
      directional prefix tail' old_tail new_tail old_field new_field base sources target right
      old_annotation new_comparison) as target'.
    unfold slice_prefix_after. rewrite !place_entry_sub_cons.
    change (sliced (place_hidden f hid) (slice_base f hid Z) (place_visible f vis hid)
      (field (sub_ty (place_entry_sub f vis hid (field A r :: es))
          (eqT (ty_of (hom_of (followed A (core_at (es ++ vis) Z) q')))
            (term (followed A (core_at (es ++ vis) Z) q')) w)) r' ::
       field (sub_ty (place_entry_sub f vis hid es) A) r :: place_entries f vis hid es)).
    rewrite (sub_ty_ext _ _ _ (place_entry_sub_next f vis hid (field A r) es)).
    rewrite slice_last_annotation_substitution by exact (field_entry_maps _ _ _ _ _ _ _ old_field).
    rewrite place_core_at.
    eapply sliced_last; [exact tail'| |exact sources'|exact target'|].
    + rewrite base_type_substitution, base; [reflexivity|exact (field_entry_maps _ _ _ _ _ _ _ old_field)].
    + rewrite <- place_core_at. apply right_base_ambient_substitution; [exact (field_entry_maps _ _ _ _ _ _ _ old_field)|exact right].
  - destruct (entries_cons_inv _ _ _ _ _ _ old_place) as [old_tail old_cone].
    rewrite place_entry_sub_cons in new_place.
    destruct (entries_cons_inv _ _ _ _ _ _ new_place) as [new_tail new_cone].
    pose proof (IH old_tail new_tail) as tail'.
    assert (last : m = LastOnly).
    {
      assert (not_first : m <> FirstOnly) by (inversion old_cone; assumption).
      destruct m; [contradiction|reflexivity|contradiction].
    }
    destruct (cone_projection f m hid Z vis es k F G r bs q last
      prefix tail' old_tail new_tail old_cone new_cone projects) as [projection project'].
    unfold slice_prefix_after. rewrite place_entry_sub_cons.
    eapply sliced_cone with (q := projection); [exact tail'|].
    change (lies_over (place_hidden f hid) (slice_base f hid Z)
      (place_entries f vis hid es ++ place_visible f vis hid)
      (val_source (sub_value (place_entry_sub f vis hid es) F)) projection).
    rewrite (star_term_source_substitution _ _ _ _ (cone_entry_value _ _ _ _ _ _ _ _ _ _ old_cone)).
    exact project'.
Qed.

Theorem aligned_slice_ambient_transport_from_projections :
  aligned_field_projections_transport -> aligned_carrier_field_targets_transport ->
  aligned_cone_projection_transport -> aligned_slice_ambient_transport.
Proof.
  intros fields carrier_targets cones f m hid Z P direction old_placed over old_slice new_placed.
  assert (directional : m <> AnySignature) by (rewrite direction; now destruct (dir_of P)).
  clear direction.
  inversion old_placed as [m0 vis hid0 bz P0 old_all full enclosed]; subst.
  inversion new_placed as [m0 vis hid0 bz P0 new_all full' enclosed']; subst.
  rewrite substitute_entries_direction in new_all |- *.
  exact (aligned_sliced_ambient_from_projections fields carrier_targets cones f m hid Z [] _ directional old_slice old_all new_all).
Qed.
