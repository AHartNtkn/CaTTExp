(* Substitution below the hidden, visible, and current entries of a place. *)
From CaTTExp.Kernel Require Import Places.
From CaTTExp.Facts Require Import PlacesAmbientFamilies PlacesAmbientSyntax PlacesAmbientTransportInputs
  RenamingSyntax SourceSubstitution StructureSourceSubstitution.

Lemma substitute_entries_ext f g es :
  (forall i, f i = g i) -> substitute_entries f es = substitute_entries g es.
Proof.
  intros agree. induction es as [|e es IH]; [reflexivity|].
  rewrite !substitute_entries_cons, IH.
  f_equal. apply sub_entry_ext. intro i. unfold up_sub.
  now rewrite agree.
Qed.

Local Lemma substitute_entries_under f es vis hid :
  substitute_entries (up_sub (total entry_size (vis ++ hid)) f) es ++
    substitute_entries (up_sub (total entry_size hid) f) vis =
  substitute_entries (up_sub (total entry_size hid) f) (es ++ vis).
Proof.
  rewrite substitute_entries_app. f_equal.
  apply substitute_entries_ext. intro i.
  rewrite total_entry_size_app. symmetry. apply up_sub_nested.
Qed.

Definition place_hidden f hid := substitute_entries f hid.
Definition place_visible f vis hid := substitute_entries (up_sub (total entry_size hid) f) vis.
Definition place_base f hid bz := option_map (sub (up_sub (total entry_size hid) f)) bz.
Definition place_visible_sub f vis hid := up_sub (total entry_size (vis ++ hid)) f.
Definition place_entries f vis hid es := substitute_entries (place_visible_sub f vis hid) es.
Definition place_entry_sub f vis hid es := place_visible_sub f (es ++ vis) hid.

Lemma place_visible_app f vis hid es :
  place_visible f (es ++ vis) hid = place_entries f vis hid es ++ place_visible f vis hid.
Proof. symmetry. apply substitute_entries_under. Qed.

Lemma place_entry_sub_under f vis hid es i :
  place_entry_sub f vis hid es i = up_sub (total entry_size es) (place_visible_sub f vis hid) i.
Proof.
  unfold place_entry_sub, place_visible_sub.
  rewrite !total_entry_size_app, <- Nat.add_assoc.
  symmetry. apply up_sub_nested.
Qed.

Lemma place_entry_sub_var f vis hid es i :
  i < total entry_size es -> sub (place_entry_sub f vis hid es) (var i) = var i.
Proof.
  intros inside. change (place_entry_sub f vis hid es i = var i).
  rewrite place_entry_sub_under. now apply up_sub_keeps.
Qed.

Lemma place_entry_sub_type f vis hid es A :
  sub_ty (place_entry_sub f vis hid es) A =
  sub_ty (up_sub (total entry_size es) (place_visible_sub f vis hid)) A.
Proof. apply sub_ty_ext, place_entry_sub_under. Qed.

Lemma place_entry_sub_cons f vis hid e es :
  place_entries f vis hid (e :: es) =
  sub_entry (place_entry_sub f vis hid es) e :: place_entries f vis hid es.
Proof.
  unfold place_entries. rewrite substitute_entries_cons. f_equal.
  apply sub_entry_ext. intro i. symmetry. apply place_entry_sub_under.
Qed.

Lemma place_recorded f vis hid es t r :
  recorded es t r ->
  recorded (place_entries f vis hid es) (sub (place_entry_sub f vis hid es) t) r.
Proof.
  intro record. unfold place_entries.
  rewrite (SourceSubstitution.sub_agree t _ _ (place_entry_sub_under f vis hid es)).
  now apply recorded_substituted_entries.
Qed.

Lemma place_el_target f vis hid es A :
  el_of (place_entries f vis hid es) (target_of (sub_ty (place_entry_sub f vis hid es) A)) =
  el_of es (target_of A).
Proof.
  unfold place_entries. rewrite place_entry_sub_type. apply target_el_of_substituted_entries.
Qed.

Lemma place_projection_target f vis hid es A :
  proj_of (place_entries f vis hid es) (target_of (sub_ty (place_entry_sub f vis hid es) A)) = None <->
  proj_of es (target_of A) = None.
Proof.
  unfold place_entries. rewrite place_entry_sub_type. apply target_projection_of_substituted_entries.
Qed.

Lemma place_declared f vis hid es :
  declared (place_entries f vis hid es) =
  let '(A, r, o) := declared es in (sub_ty (place_entry_sub f vis hid es) A, r, o).
Proof.
  unfold place_entries. rewrite declared_substituted_entries.
  destruct (declared es) as [[A r] o].
  now rewrite place_entry_sub_type.
Qed.

Lemma place_unprojected f vis hid es :
  (match es with field A _ :: rest => proj_of rest (target_of A) = None | _ => True end) ->
  match place_entries f vis hid es with field A _ :: rest => proj_of rest (target_of A) = None | _ => True end.
Proof.
  destruct es as [|e es]; [exact (fun H => H)|].
  rewrite place_entry_sub_cons. destruct e; try exact (fun H => H).
  change (proj_of es (target_of A) = None ->
    proj_of (place_entries f vis hid es) (target_of (sub_ty (place_entry_sub f vis hid es) A)) = None).
  apply place_projection_target.
Qed.

Lemma place_value_declaration f vis hid es bz w X v s G :
  star_term (es ++ vis) hid bz w ->
  (let '(A, _, _) := declared es in A = maps [val_source w] (var X) /\ el_of es X = Some (Fam v s G)) ->
  let '(A, _, _) := declared (place_entries f vis hid es) in
  A = maps [val_source (sub_value (place_entry_sub f vis hid es) w)] (var X) /\
  el_of (place_entries f vis hid es) X = Some (Fam v s G).
Proof.
  intros term declaration.
  rewrite place_declared. destruct (declared es) as [[A r] o].
  destruct declaration as [-> found]. split.
  - pose proof (protected_el_substitution (place_visible_sub f vis hid) _ _ _ found) as [kept _].
    change (up_sub (total entry_size es) (place_visible_sub f vis hid) X = var X) in kept.
    rewrite (star_term_source_substitution _ _ _ _ term). cbn [sub_ty tr_ty map].
    change (maps [sub (place_entry_sub f vis hid es) (val_source w)] (place_entry_sub f vis hid es X) =
      maps [sub (place_entry_sub f vis hid es) (val_source w)] (var X)).
    now rewrite place_entry_sub_under, kept.
  - unfold place_entries. now rewrite el_of_substituted_entries.
Qed.

Lemma place_cell_declaration f vis hid es k g A t u :
  fst (fst (declared es)) = cell k g A t u ->
  fst (fst (declared (place_entries f vis hid es))) =
  cell k g (sub_ty (place_entry_sub f vis hid es) A)
    (sub (place_entry_sub f vis hid es) t) (sub (place_entry_sub f vis hid es) u).
Proof.
  rewrite place_declared. destruct (declared es) as [[B r] o]. cbn [fst].
  now intros ->.
Qed.

Lemma place_cell_records f vis hid es k g A t u v s G r :
  fst (fst (declared es)) = cell k g A t u ->
  el_of es (target_of A) = Some (Fam v s G) ->
  Forall (fun X => recorded es X r) (inputs (view (pT (cell_transport es)))) ->
  Forall (fun X => recorded (place_entries f vis hid es) X r)
    (inputs (view (pT (cell_transport (place_entries f vis hid es))))).
Proof.
  unfold place_entries. destruct (declared es) as [[B rs] o] eqn:declaration.
  cbn [fst]. intros shape family records.
  exact (recorded_cell_transport_inputs_substitution _ _ B rs o k g A t u v s G r
    declaration shape family records).
Qed.

Lemma place_star_ends f F G :
  fst (star_ends (sub_value f F) (sub_value f G)) = sub_value f (fst (star_ends F G)).
Proof.
  unfold star_ends, star_sign. rewrite !value_sign_substitution.
  destruct (value_sign F) as [[[] s]|], (value_sign G) as [[[] s']|]; reflexivity.
Qed.

Lemma place_star_record f vis hid es bz F G r :
  star_term (es ++ vis) hid bz F -> star_term (es ++ vis) hid bz G ->
  recorded es (val_total (fst (star_ends F G))) r ->
  recorded (place_entries f vis hid es)
    (val_total (fst (star_ends (sub_value (place_entry_sub f vis hid es) F)
      (sub_value (place_entry_sub f vis hid es) G)))) r.
Proof.
  intros left right record. rewrite place_star_ends.
  assert (term : star_term (es ++ vis) hid bz (fst (star_ends F G))).
  { unfold star_ends. now destruct (star_sign F G). }
  rewrite (Logic.proj1 (star_term_projections_substitution _ _ _ _ term _)).
  now apply place_recorded.
Qed.

Lemma place_not_total f vis hid Z :
  not_total vis Z -> not_total (place_visible f vis hid) (sub (place_visible_sub f vis hid) Z).
Proof.
  intros valid. unfold place_visible, place_visible_sub.
  rewrite total_entry_size_app.
  rewrite (SourceSubstitution.sub_agree Z _ _
    (fun i => eq_sym (up_sub_nested f (total entry_size vis) (total entry_size hid) i))).
  now apply not_total_ambient_substitution.
Qed.
