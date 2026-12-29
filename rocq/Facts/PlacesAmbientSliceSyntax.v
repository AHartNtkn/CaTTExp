(* Transport of individual slice declarations once their projections have been transported. *)
From CaTTExp.Kernel Require Import Places.
From CaTTExp.Facts Require Import ConeSubstitution PlacesAmbientFrame PlacesAmbientSyntax
  PostcompositionSubstitution RenamingSyntax SourceSubstitution StructureSourceSubstitution.

Definition slice_base f hid Z := sub (up_sub (total entry_size hid) f) Z.

Definition slice_prefix_after f hid Z vis es :=
  sliced (place_hidden f hid) (slice_base f hid Z) (place_visible f vis hid)
    (place_entries f vis hid es).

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

Lemma slice_carrier_after f hid Z vis es p :
  slice_prefix_after f hid Z vis es ->
  let C := core_at (carrier :: es ++ vis) Z in
  p = proj C \/ (exists r, p = field (maps [var 0] C) r) ->
  slice_prefix_after f hid Z vis (p :: carrier :: es).
Proof.
  intros tail C projection. unfold C in projection.
  unfold slice_prefix_after. rewrite !place_entry_sub_cons.
  apply sliced_carrier; [exact tail|].
  destruct projection as [->|[r ->]].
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
Qed.

Lemma slice_star_after f hid Z vis es e :
  slice_prefix_after f hid Z vis es ->
  (match e with el _ _ | over_value _ _ | over_cell _ _ _ _ => True | _ => False end) ->
  slice_prefix_after f hid Z vis (e :: es).
Proof.
  intros tail shape. unfold slice_prefix_after. rewrite place_entry_sub_cons.
  apply sliced_star; [now destruct e|exact tail].
Qed.

Lemma slice_first_after f hid Z vis es A r Xs i q q' w :
  slice_prefix_after f hid Z vis es -> of_maps A ->
  base_type A = (Xs, var i) -> is_carrier es i = true ->
  list_over (place_hidden f hid) (slice_base f hid Z) (place_entries f vis hid es ++ place_visible f vis hid)
  (sub_args (place_entry_sub f vis hid es) Xs) (sub (place_entry_sub f vis hid es) q) ->
  lies_over (place_hidden f hid) (slice_base f hid Z) (place_entries f vis hid es ++ place_visible f vis hid)
  (sub (place_entry_sub f vis hid es) (var i)) (sub (place_entry_sub f vis hid es) q') ->
  right_base A (core_at (es ++ vis) Z) q' q w ->
  slice_prefix_after f hid Z vis (over w :: field A r :: es).
Proof.
  intros tail' maps base carrier sources' target' right.
  assert (kept : sub (place_entry_sub f vis hid es) (var i) = var i)
    by now apply place_entry_sub_var, is_carrier_inside.
  rewrite kept in target'. unfold slice_prefix_after. rewrite !place_entry_sub_cons.
  change (sliced (place_hidden f hid) (slice_base f hid Z) (place_visible f vis hid)
    (over (sub (place_entry_sub f vis hid (field A r :: es)) w) ::
     field (sub_ty (place_entry_sub f vis hid es) A) r :: place_entries f vis hid es)).
  rewrite (SourceSubstitution.sub_agree w _ _ (place_entry_sub_next f vis hid (field A r) es)).
  eapply sliced_first; [exact tail'| | |exact sources'|exact target'|].
  + rewrite base_type_substitution, base; [cbn [fst snd]; now rewrite kept|exact maps].
  + unfold place_entries. now rewrite is_carrier_substituted_entries.
  + rewrite <- place_core_at. apply right_base_ambient_substitution; [exact maps|exact right].
Qed.

Lemma slice_fixed_after f hid Z vis es A r Xs T q :
  slice_prefix_after f hid Z vis es -> of_maps A ->
  base_type A = (Xs, T) -> fixed_in (es ++ vis) hid T ->
  list_over (place_hidden f hid) (slice_base f hid Z) (place_entries f vis hid es ++ place_visible f vis hid)
    (sub_args (place_entry_sub f vis hid es) Xs) q ->
  slice_prefix_after f hid Z vis (field A r :: es).
Proof.
  intros tail' maps base fixed sources'.
  unfold slice_prefix_after. rewrite place_entry_sub_cons.
  eapply sliced_fixed; [exact tail'| | |exact sources'].
  - rewrite base_type_substitution, base; [reflexivity|exact maps].
  - rewrite <- place_visible_app. apply fixed_in_substituted_entries. exact fixed.
Qed.

Lemma slice_last_after f hid Z vis es A r r' Xs T q q' w :
  slice_prefix_after f hid Z vis es -> of_maps A ->
  base_type A = (Xs, T) ->
  list_over (place_hidden f hid) (slice_base f hid Z) (place_entries f vis hid es ++ place_visible f vis hid)
  (sub_args (place_entry_sub f vis hid es) Xs) (sub (place_entry_sub f vis hid es) q) ->
  lies_over (place_hidden f hid) (slice_base f hid Z) (place_entries f vis hid es ++ place_visible f vis hid)
  (sub (place_entry_sub f vis hid es) T) (sub (place_entry_sub f vis hid es) q') ->
  let C := core_at (es ++ vis) Z in right_base A C q' q w ->
  let c := followed A C q' in
  slice_prefix_after f hid Z vis (field (eqT (ty_of (hom_of c)) (term c) w) r' :: field A r :: es).
Proof.
  intros tail' maps base sources' target' C right c. unfold c, C in *.
  unfold slice_prefix_after. rewrite !place_entry_sub_cons.
  change (sliced (place_hidden f hid) (slice_base f hid Z) (place_visible f vis hid)
    (field (sub_ty (place_entry_sub f vis hid (field A r :: es))
        (eqT (ty_of (hom_of (followed A (core_at (es ++ vis) Z) q')))
          (term (followed A (core_at (es ++ vis) Z) q')) w)) r' ::
     field (sub_ty (place_entry_sub f vis hid es) A) r :: place_entries f vis hid es)).
  rewrite (sub_ty_ext _ _ _ (place_entry_sub_next f vis hid (field A r) es)).
  rewrite slice_last_annotation_substitution by exact maps.
  rewrite place_core_at.
  eapply sliced_last; [exact tail'| |exact sources'|exact target'|].
  + rewrite base_type_substitution, base; [reflexivity|exact maps].
  + rewrite <- place_core_at. apply right_base_ambient_substitution; [exact maps|exact right].
Qed.

Lemma slice_cone_after f hid Z vis es k F G r bs q :
  slice_prefix_after f hid Z vis es ->
  star_term (es ++ vis) hid (Some Z) F ->
  star_term (place_entries f vis hid es ++ place_visible f vis hid) (place_hidden f hid) (Some (slice_base f hid Z))
    (sub_value (place_entry_sub f vis hid es) F) ->
  lies_over (place_hidden f hid) (slice_base f hid Z) (place_entries f vis hid es ++ place_visible f vis hid)
    (sub (place_entry_sub f vis hid es) (val_source F)) q ->
  slice_prefix_after f hid Z vis (star_cell k F G r bs :: es).
Proof.
  intros tail original value projection.
  unfold slice_prefix_after. rewrite place_entry_sub_cons.
  eapply sliced_cone; [exact tail|exact value|].
  rewrite (star_term_source_substitution _ _ _ _ original). exact projection.
Qed.
