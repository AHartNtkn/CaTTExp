(* Source substitution uses the recorded prefix and value placement. The
   ambient scope of the displayed terms is needed separately for scope. *)
From CaTTExp.Kernel Require Import Places.
From CaTTExp.Facts Require Import MorphismSourceWeakening PartSourceArity PartSourceScope
  SignatureScope StructureSourceWeakening MorphismAtomScope.

Definition recorded_source_placement es s : Prop :=
  match s with
  | of_ty t (Some r) => recorded es t (Some r)
  | of_value w (Some r) => recorded es (val_total w) (Some r) /\
      match w with
      | structure Z P => over_core Z (entries P)
      | _ => Forall (fun F => length (data F) = fib_size) (value_families w)
      end
  | _ => True
  end.

Lemma scoped_source_placement n es s :
  StructureSourceScope.scoped_recorded_source n es s -> recorded_source_placement es s.
Proof. destruct s as [t [r|]|w [r|]]; cbn [StructureSourceScope.scoped_recorded_source recorded_source_placement]; tauto. Qed.

Local Lemma recorded_value_renaming es es' f w r :
  (forall t, recorded es t (Some r) -> recorded es' (ren f t) (Some r)) ->
  recorded_source_placement es (of_value w (Some r)) ->
  recorded_source_placement es'
    (of_value (tr_value (nat -> nat) (fun f i => var (f i)) up_ren f w) (Some r)).
Proof.
  intros transfer [record evidence].
  destruct w as [X t N F|N F|Z P]; split.
  - rewrite value_total_renaming by exact evidence. now apply transfer.
  - now apply value_families_renaming_width.
  - rewrite value_total_renaming by exact evidence. now apply transfer.
  - now apply value_families_renaming_width.
  - change (recorded es' (ren f (gen P 0)) (Some r)). now apply transfer.
  - now apply over_core_renaming.
Qed.

Lemma placed_atom_sources_weakening d es k a :
  Forall (recorded_source_placement es) (sources a) ->
  Forall (recorded_source_placement (entries (wk_sg k (Sg d es))))
    (sources (wk_atom (total entry_size es) k a)).
Proof.
  cbn [wk_atom sources]. intros placed. rewrite Forall_map.
  eapply Forall_impl; [|exact placed]. intros [t [r|]|w [r|]] evidence; try exact I.
  - exact (recorded_object_weakening d es r k t evidence).
  - apply (recorded_value_renaming es); [|exact evidence]. intros. now apply recorded_object_weakening.
Qed.

Local Lemma placed_value_cons e es w r :
  recorded_source_placement es (of_value w r) ->
  recorded_source_placement (e :: es) (of_value (wkv (entry_size e) w) r).
Proof.
  destruct r as [r|]; [|intros; exact I].
  apply (recorded_value_renaming es). intros. now apply term_record_cons.
Qed.

Local Lemma placed_value_source es w r {bz} :
  star_term (es ++ []) [] bz w -> recorded es (val_total w) r ->
  recorded_source_placement es (of_value w r).
Proof.
  destruct r; [|intros; exact I].
  intros placed record. split; [exact record|]. exact (PartSourceScope.checked_value_sources _ _ placed).
Qed.

Local Lemma placed_star_end es F G r {bz} :
  star_term (es ++ []) [] bz F -> star_term (es ++ []) [] bz G ->
  recorded es (val_total (fst (star_ends F G))) r ->
  recorded_source_placement es (of_value (fst (star_ends F G)) r).
Proof.
  unfold star_ends. destruct (star_sign F G); cbn [fst]; intros; now apply (placed_value_source _ _ _ (bz := bz)).
Qed.

Local Lemma placed_recorded_inputs es Xs records :
  Forall2 (recorded es) Xs records ->
  Forall (recorded_source_placement es) (with_records Xs records).
Proof. induction 1; [constructor|]. constructor; [now destruct y|assumption]. Qed.

Local Lemma placed_recorded_inputs_cons e es Xs records :
  Forall2 (recorded es) Xs records ->
  Forall (recorded_source_placement (e :: es)) (with_records (map (wk (entry_size e)) Xs) records).
Proof.
  induction 1; [constructor|]. constructor; [|assumption].
  destruct y; [now apply term_record_cons|exact I].
Qed.

Local Lemma placed_over_sources es A records :
  of_maps A -> Forall2 (recorded es) (fst (base_type A)) records ->
  Forall (recorded_source_placement (field A records :: es))
    (with_records (inputs (view (wk_ty 1 A))) records).
Proof.
  intros based records_ok. pose proof (map_type_base _ based) as base.
  unfold inputs, wk_ty. rewrite renamed_hom_base, base.
  destruct (base_type A) as [Xs Z].
  change (Forall (recorded_source_placement (field A records :: es))
    (with_records (map (wk (entry_size (field A records))) Xs) records)).
  now apply placed_recorded_inputs_cons.
Qed.

Local Lemma placed_single_record es Xs r :
  Forall (fun t => recorded es t r) Xs ->
  Forall (recorded_source_placement es) (with_records Xs [r]).
Proof.
  destruct Xs as [|t Xs]; intros sources; [constructor|].
  constructor; [destruct r; [exact (Forall_inv sources)|exact I]|now destruct Xs].
Qed.

Local Lemma placed_single_record_cons e es Xs r :
  Forall (fun t => recorded es t r) Xs ->
  Forall (recorded_source_placement (e :: es)) (with_records (map (wk (entry_size e)) Xs) [r]).
Proof.
  destruct Xs as [|t Xs]; intros sources; [constructor|].
  constructor; [|now destruct Xs].
  destruct r; [apply term_record_cons; exact (Forall_inv sources)|exact I].
Qed.

Lemma ordinary_component_sources_placed m es e j {bz} :
  e <> carrier -> mor_size e <= 2 -> j < mor_size e -> all_entries m [] [] bz (e :: es) ->
  Forall (recorded_source_placement (cut e j es)) (part_sources es e j).
Proof.
  intros ordinary width index placed.
  inversion placed as [|? ? ? ? ? ? tail head]; subst.
  inversion head; subst; try contradiction; try solve [cbn [mor_size] in width; lia].
  - assert (j = 0) by (cbn [mor_size] in index; lia). subst j.
    constructor; [apply PartSourceScope.zero_source_record|constructor].
  - assert (j = 0) by (cbn [mor_size] in index; lia). subst j.
    cbn [part_sources cut]. apply placed_recorded_inputs.
    match goal with maps : of_maps ?A |- _ =>
      unfold inputs; rewrite (map_type_base A maps); destruct (base_type A); assumption end.
  - assert (j = 0) by (cbn [mor_size] in index; lia). subst j.
    cbn [part_sources declared cut].
    inversion tail as [|? ? ? ? ? ? _ field_ok]; subst. inversion field_ok; subst.
    now apply placed_over_sources.
  - destruct j as [|[|j]]; cbn [mor_size] in index; try lia.
    + cbn [cut part_sources]. rewrite SignatureScope.wk_value_zero.
      constructor; [now apply (placed_value_source _ _ _ (bz := bz))|constructor].
    + cbn [cut first_part part_sources]. constructor; [|constructor].
      change (recorded_source_placement (over_value_first w r :: es)
        (of_value (wkv (entry_size (over_value_first w r)) w) r)).
      now apply placed_value_cons, (placed_value_source _ _ _ (bz := bz)).
  - destruct j as [|[|j]]; cbn [mor_size] in index; try lia.
    + cbn [cut part_sources]. rewrite PartSourceScope.weakening_zero_inputs.
      now apply placed_single_record.
    + cbn [cut first_part part_sources].
      change (Forall (recorded_source_placement (over_cell_first w r :: es))
        (with_records (map (wk (entry_size (over_cell_first w r))) (inputs (view (pT (cell_transport es))))) [r])).
      now apply placed_single_record_cons.
  - destruct j as [|[|j]]; cbn [mor_size] in index; try lia.
    + cbn [cut part_sources]. rewrite SignatureScope.wk_value_zero.
      constructor; [now apply (placed_star_end _ _ _ _ (bz := bz))|constructor].
    + cbn [cut first_part part_sources]. constructor; [|constructor].
      change (recorded_source_placement (star_cell_first F G r (first_star_faces bs) :: es)
        (of_value (wkv (entry_size (star_cell_first F G r (first_star_faces bs))) (fst (star_ends F G))) r)).
      now apply placed_value_cons, (placed_star_end _ _ _ _ (bz := bz)).
  - assert (j = 0) by (cbn [mor_size] in index; lia). subst j.
    cbn [cut part_sources]. rewrite SignatureScope.wk_value_zero.
    constructor; [now apply (placed_value_source _ _ _ (bz := bz))|constructor].
  - assert (j = 0) by (cbn [mor_size] in index; lia). subst j.
    cbn [cut part_sources]. rewrite PartSourceScope.weakening_zero_inputs.
    now apply placed_single_record.
  - assert (j = 0) by (cbn [mor_size] in index; lia). subst j.
    cbn [cut part_sources]. rewrite SignatureScope.wk_value_zero.
    constructor; [now apply (placed_star_end _ _ _ _ (bz := bz))|constructor].
Qed.
