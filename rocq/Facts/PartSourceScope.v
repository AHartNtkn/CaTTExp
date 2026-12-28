(* Scope and recorded initial signatures of ordinary component sources. *)
From Stdlib Require Import Lia.
From CaTTExp.Kernel Require Import Places Scope.
From CaTTExp.Facts Require Import IdentityComponentScope MorphismAtomScope
  MorphismComponentScope MorphismSourceWeakening NamedScope OverCellSourceScope
  PartSourceArity PartSourceRecords ScopeTraversal SignaturePrefixes
  SignatureScope SourceSubstitution StructureSourceScope StructureSourceWeakening.
Import ListNotations.

Local Lemma recorded_term_source n es t r :
  scoped_tm (total entry_size es+n) t -> recorded es t r ->
  scoped_recorded_source n es (of_ty t r).
Proof. destruct r; [now split|intros; exact I]. Qed.

Local Lemma record_sources_scoped n es Xs records :
  Forall (scoped_tm (total entry_size es+n)) Xs ->
  Forall2 (recorded es) Xs records ->
  Forall (scoped_recorded_source n es) (with_records Xs records).
Proof.
  intros scope record. induction record; [constructor|].
  inversion scope as [|? ? first rest]; subst.
  cbn [with_records combine map fst snd].
  constructor; [now apply recorded_term_source|now apply IHrecord].
Qed.

Local Lemma record_sources_cons e n es Xs records :
  Forall (scoped_tm (total entry_size es+n)) Xs ->
  Forall2 (recorded es) Xs records ->
  Forall (scoped_recorded_source n (e :: es))
    (with_records (map (wk (entry_size e)) Xs) records).
Proof.
  intros scope record. induction record; [constructor|].
  inversion scope as [|? ? first rest]; subst.
  cbn [with_records combine map fst snd].
  constructor; [|now apply IHrecord].
  destruct y as [r|]; [split|exact I].
  - cbn [total]. rewrite <- Nat.add_assoc. now apply wk_tm_scope_iff.
  - now apply term_record_cons.
Qed.

Local Lemma family_ok_width vis N F :
  family_ok vis [] None N F ->
  Forall (fun f => length (data f) = fib_size) (family_data N F).
Proof.
  intros checked.
  destruct (SignatureScope.ordinary_family_shape _ _ _ checked) as (v & s & args & -> & width).
  cbn [family_data data]. now constructor.
Qed.

Local Lemma checked_value_sources vis w :
  star_term vis [] None w ->
  match w with
  | structure Z P => over_core Z (entries P)
  | _ => Forall (fun f => length (data f) = fib_size) (value_families w)
  end.
Proof. intros checked. inversion checked; subst; cbn [value_families]; eauto using family_ok_width. Qed.

Local Lemma value_record_scope n es w r :
  scoped_value (total entry_size es+n) w ->
  star_term (es ++ []) [] None w -> recorded es (val_total w) r ->
  scoped_recorded_source n es (of_value w r).
Proof.
  destruct r; [|intros; exact I].
  intros scoped checked record. exact (conj scoped (conj record (checked_value_sources _ _ checked))).
Qed.

Local Lemma value_record_cons n e es w r :
  scoped_recorded_source n es (of_value w r) ->
  scoped_recorded_source n (e :: es) (of_value (wkv (entry_size e) w) r).
Proof.
  destruct r as [r|]; [|intros; exact I].
  intros (scoped & record & structure).
  split.
  - cbn [total]. rewrite <- Nat.add_assoc.
    unfold wkv, wk_value. apply (rename_value_scope w (total entry_size es+n)); [intros i bound; lia|exact scoped].
  - destruct w as [X t N F|N F|Z P]; split.
    + unfold wkv, wk_value. rewrite MorphismSourceWeakening.value_total_renaming by exact structure.
      now apply term_record_cons.
    + apply MorphismSourceWeakening.value_families_renaming_width. exact structure.
    + unfold wkv, wk_value. rewrite MorphismSourceWeakening.value_total_renaming by exact structure.
      now apply term_record_cons.
    + apply MorphismSourceWeakening.value_families_renaming_width. exact structure.
    + change (recorded (e :: es) (wk (entry_size e) (gen P 0)) (Some r)).
      now apply term_record_cons.
    + now apply over_core_renaming.
Qed.

Local Lemma zero_source_record es :
  recorded (carrier :: es) (var 0) (Some (length (carrier :: es))).
Proof.
  split; [lia|]. rewrite Nat.sub_diag. exists (var 0). reflexivity.
Qed.

Local Lemma star_end_source n es F G r :
  scoped_value (total entry_size es+n) F -> scoped_value (total entry_size es+n) G ->
  star_term (es ++ []) [] None F -> star_term (es ++ []) [] None G ->
  recorded es (val_total (fst (star_ends F G))) r ->
  scoped_recorded_source n es (of_value (fst (star_ends F G)) r).
Proof.
  unfold star_ends. destruct (star_sign F G); cbn [fst]; intros;
    now apply value_record_scope.
Qed.

Local Lemma field_sources_scoped n es A records :
  scoped_ty (total entry_size es+n) A ->
  of_maps A -> Forall2 (recorded es) (fst (base_type A)) records ->
  Forall (scoped_recorded_source n es) (with_records (inputs (view A)) records).
Proof.
  intros scoped based records_ok. pose proof (map_type_base _ based) as base.
  assert (same : inputs (view A) = fst (base_type A)).
  { unfold inputs. rewrite base. now destruct (base_type A). }
  apply record_sources_scoped; [now apply input_scopes|now rewrite same].
Qed.

Local Lemma over_sources_scoped n es A records :
  scoped_ty (total entry_size es+n) A ->
  of_maps A -> Forall2 (recorded es) (fst (base_type A)) records ->
  Forall (scoped_recorded_source n (field A records :: es))
    (with_records (inputs (view (wk_ty 1 A))) records).
Proof.
  intros scoped based records_ok. pose proof (map_type_base _ based) as base.
  pose proof (input_scopes _ _ scoped) as inputs_ok.
  unfold inputs in inputs_ok |- *.
  unfold wk_ty. rewrite renamed_hom_base, base.
  rewrite base in inputs_ok.
  destruct (base_type A) as [Xs Z].
  change (Forall (scoped_recorded_source n (field A records :: es))
    (with_records (map (wk (entry_size (field A records))) Xs) records)).
  now apply record_sources_cons.
Qed.

Local Lemma first_value_component_source n es w r :
  scoped_value (total entry_size es+n) w ->
  star_term (es ++ []) [] None w -> recorded es (val_total w) r ->
  Forall (scoped_recorded_source n es) [of_value (wkv 0 w) r].
Proof. intros. rewrite SignatureScope.wk_value_zero. constructor; [now apply value_record_scope|constructor]. Qed.

Local Lemma next_value_component_source n es w r e :
  entry_size e = 1 ->
  scoped_value (total entry_size es+n) w ->
  star_term (es ++ []) [] None w -> recorded es (val_total w) r ->
  Forall (scoped_recorded_source n (e :: es)) [of_value (wkv 1 w) r].
Proof.
  intros width scoped checked record.
  constructor; [|constructor].
  rewrite <- width. now apply value_record_cons, value_record_scope.
Qed.

Local Lemma ordinary_part_records_scope n m d es e j :
  e <> carrier -> mor_size e <= 2 -> j < mor_size e ->
  all_entries m [] [] None (e :: es) ->
  scoped_sg n (Sg d (e :: es)) -> scoped_ctx n (sg_ctx (e :: es)) ->
  Forall (scoped_recorded_source n (cut e j es)) (part_sources es e j).
Proof.
  intros ordinary width index placed signature context.
  inversion placed as [|? ? ? ? ? ? tail_ok head_ok]; subst.
  inversion head_ok; subst; try contradiction; try solve [cbn [mor_size] in width; lia].
  - assert (j = 0) by (cbn [mor_size] in index; lia). subst j.
    cbn [part_sources cut]. constructor; [|constructor].
    split; [cbn [scoped_tm total entry_size]; lia|apply zero_source_record].
  - assert (j = 0) by (cbn [mor_size] in index; lia). subst j.
    cbn [part_sources cut]. eapply field_sources_scoped; try eassumption.
    exact (Logic.proj1 signature).
  - assert (j = 0) by (cbn [mor_size] in index; lia). subst j.
    cbn [part_sources declared cut].
    inversion tail_ok as [|? ? ? ? ? ? _ checked_field]; subst.
    inversion checked_field; subst.
    eapply over_sources_scoped; try eassumption.
    exact (Logic.proj1 (Logic.proj2 signature)).
  - destruct j as [|[|j]]; cbn [mor_size] in index; try lia.
    + cbn [cut part_sources]. eapply first_value_component_source; try eassumption.
      exact (Logic.proj1 signature).
    + cbn [cut first_part part_sources]. eapply next_value_component_source; try eassumption.
      * reflexivity.
      * exact (Logic.proj1 signature).
  - exact (over_cell_records_scope _ _ _ _ _ _ _ _ index placed context).
  - destruct (Logic.proj1 signature) as (left & right & _).
    destruct j as [|[|j]]; cbn [mor_size] in index; try lia.
    + cbn [cut part_sources]. rewrite SignatureScope.wk_value_zero.
      constructor; [now apply star_end_source|constructor].
    + cbn [cut first_part part_sources]. constructor; [|constructor].
      change (scoped_recorded_source n (star_cell_first F G r (first_star_faces bs) :: es)
        (of_value (wkv (entry_size (star_cell_first F G r (first_star_faces bs))) (fst (star_ends F G))) r)).
      now apply value_record_cons, star_end_source.
  - assert (j = 0) by (cbn [mor_size] in index; lia). subst j.
    cbn [cut part_sources]. eapply first_value_component_source; try eassumption.
    exact (Logic.proj1 signature).
  - exact (over_cell_first_records_scope _ _ _ _ _ _ index placed context).
  - destruct (Logic.proj1 signature) as (left & right & _).
    assert (j = 0) by (cbn [mor_size] in index; lia). subst j.
    cbn [cut part_sources]. rewrite SignatureScope.wk_value_zero.
    constructor; [now apply star_end_source|constructor].
Qed.

Theorem ordinary_component_sources_scoped : ordinary_component_sources_scope.
Proof.
  intros n m d es e j noncarrier width index placements signature context.
  assert (ordinary : match e with carrier | el _ _ => False | _ => True end).
  { destruct e; cbn [mor_size] in width; try exact I; [contradiction|lia]. }
  destruct (part_sources_base _ _ _ _ placements index ordinary) as (Xs & Z & base & bounded).
  exists Xs, Z. split; [exact base|]. split; [exact bounded|].
  exact (ordinary_part_records_scope n m d es e j noncarrier width index placements signature context).
Qed.
