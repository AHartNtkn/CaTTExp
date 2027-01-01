(* A slice step checks displayed comparisons exactly and finds one
   available projection at an entry that omits its comparison. *)
From CaTTExp.Checker Require Import Check.
From CaTTExp.Facts Require Import Equality PlaceChecks PlacesAmbientSyntax
  SignatureScope SliceProjectionSelection SliceWitnesses TypedSliceProjectionSources
  SourceSubstitution.

Local Lemma exact_list_read source hid Z vis Xs q :
  list_over hid Z vis Xs q ->
  (forall S_ p, In S_ Xs -> lies_over hid Z vis S_ p -> source hid Z vis S_ p = true) ->
  displayed_list_projection_b source hid Z vis Xs q = true.
Proof.
  intros projected. destruct projected as [hid Z vis S_ p projected|hid Z vis flip S_ k p projected].
  - cbn [displayed_list_projection_b]. intros checked. apply checked; [now left|exact projected].
  - intros checked. destruct flip; cbn [displayed_list_projection_b on_disk];
      apply placement_if_or_true; [right|left]; apply SliceWitnesses.list_disk_projection_complete;
      apply checked; [now right; left|exact projected|now left|exact projected].
Qed.

Local Lemma first_field_not_fixed vis hid Z es A r :
  entry_ok FirstOnly vis hid (Some Z) es (field A r) ->
  ~ fixed_in (es ++ vis) hid (snd (base_type A)).
Proof.
  intros entry fixed. inversion entry; subst.
  match goal with
  | fitted : between FirstOnly _ _ _ _ _ _ |- _ => inversion fitted; subst; try discriminate
  end.
  match goal with
  | carrier : carrier_at es ?i |- _ =>
    apply (from_carrier_not_weakened_from_ambient vis hid (Some Z) es (var i));
      [now apply from_X|]
  end.
  unfold fixed_in in fixed. destruct fixed as [t lifted].
  rewrite total_entry_size_app, <- wk_add in lifted.
  exists (wk (total entry_size hid) t).
  match goal with target : var _ = snd (base_type A) |- _ => now rewrite target end.
Qed.

Local Lemma select_available previous fuel hid Z vis es S_ p :
  from_carrier vis hid (Some Z) es S_ ->
  lies_over hid Z (es ++ vis) S_ p ->
  carrier_source_demands (recursive_demanded_projection fuel previous) hid Z vis es S_ ->
  exists q, slice_projection_choice previous fuel hid Z (es ++ vis) S_ = Some q.
Proof.
  intros carrier projected checked. unfold slice_projection_choice.
  apply SliceProjectionSelection.choose_projection_exists. right.
  exact (select_carrier_source_projection_complete _ hid Z vis es S_ p carrier projected checked).
Qed.

Local Lemma select_last_field_available previous fuel hid Z vis es A r q :
  entry_ok LastOnly vis hid (Some Z) es (field A r) ->
  list_over hid Z (es ++ vis) (fst (base_type A)) q ->
  (forall S_, In S_ (fst (base_type A)) ->
    carrier_source_demands (recursive_demanded_projection fuel previous) hid Z vis es S_) ->
  exists p, select_list_projection (slice_projection_choice previous fuel hid Z (es ++ vis))
    Z (es ++ vis) (fst (base_type A)) = Some p.
Proof.
  intros placed projected ready.
  destruct (last_field_slice_uses_carrier_source vis hid Z es A r q placed projected)
    as (S_ & p & carrier & over & alternatives).
  assert (member : In S_ (fst (base_type A))).
  { destruct alternatives as [[-> _]|(flip & k & -> & _)].
    - now left.
    - destruct flip; simpl; auto. }
  destruct (select_available previous fuel hid Z vis es S_ p carrier over (ready _ member)) as (q' & selected).
  destruct alternatives as [[-> _]|(flip & k & -> & _)].
  - now exists q'.
  - exact (select_list_projection_with_disk_complete _ _ _ flip S_ k q' selected).
Qed.

Theorem sliced_step_from_local_checks previous fuel hid Z vis es m :
  let source := recursive_demanded_projection fuel previous in
  m = FirstOnly \/ m = LastOnly ->
  all_entries m vis hid (Some Z) es ->
  sliced hid Z vis es ->
  (forall past prefix, es = past ++ prefix -> past <> [] -> sliced hid Z vis prefix ->
    check_sliced previous hid Z vis prefix = true) ->
  (forall k F G r bs prefix, es = star_cell k F G r bs :: prefix ->
    star_term (prefix ++ vis) hid (Some Z) F ->
    check_term previous (prefix ++ vis) hid (Some Z) F = true) ->
  (forall comparison A r prefix S_ p, es = comparison :: field A r :: prefix ->
    In S_ (fst (base_type A)) \/ S_ = snd (base_type A) ->
    lies_over hid Z (prefix ++ vis) S_ p -> source hid Z (prefix ++ vis) S_ p = true) ->
  (forall A r prefix S_, es = field A r :: prefix -> In S_ (fst (base_type A)) ->
    carrier_source_demands source hid Z vis prefix S_) ->
  (forall k F G r bs prefix, es = star_cell k F G r bs :: prefix ->
    carrier_source_demands source hid Z vis prefix (val_source F)) ->
  sliced_step previous fuel hid Z vis es = true.
Proof.
  intros source allowed placed projected prefix_ok term_ok exact_ok field_ok cone_ok.
  destruct projected as
    [hid Z vis|hid Z vis es companion prefix C equation
    |hid Z vis es e allowed_entry prefix
    |hid Z vis es A r Xs i q q' w prefix shape carrier sources target right
    |hid Z vis es A r Xs T q prefix shape fixed sources
    |hid Z vis es A r r' Xs T q q' w prefix shape sources target C right c
    |hid Z vis es k F G r bs q prefix term projected].
  - reflexivity.
  - destruct equation as [->|(r & ->)].
    + cbn [sliced_step]. rewrite (Logic.proj2 (eqtm_eq _ _) eq_refl).
      exact (prefix_ok [_; _] es eq_refl ltac:(discriminate) prefix).
    + cbn [sliced_step]. apply placement_if_or_true. left. apply placement_if_or_true. left.
      rewrite (Logic.proj2 (eqty_eq _ _) eq_refl).
      exact (prefix_ok [_; _] es eq_refl ltac:(discriminate) prefix).
  - destruct e; try contradiction; cbn [sliced_step];
      exact (prefix_ok [_] es eq_refl ltac:(discriminate) prefix).
  - cbn [sliced_step]. apply placement_if_and_true. split.
    + eapply first_comparison_b_complete; [exact shape|exact carrier|exact target|exact right|].
      apply exact_list_read; [exact sources|].
      intros S_ p source_member. eapply exact_ok; [reflexivity|left].
      now rewrite shape.
    + exact (prefix_ok [_; _] es eq_refl ltac:(discriminate) prefix).
  - assert (head : entry_ok m vis hid (Some Z) es (field A r)) by now inversion placed.
    destruct allowed as [-> | ->].
    + exfalso. apply (first_field_not_fixed _ _ _ _ _ _ head). now rewrite shape.
    + assert (found : exists p, select_list_projection (slice_projection_choice previous fuel hid Z (es ++ vis))
        Z (es ++ vis) (fst (base_type A)) = Some p).
      { eapply select_last_field_available with (q := q); [exact head|now rewrite shape|].
        intros S_ member. exact (field_ok A r es S_ eq_refl member). }
      cbn [sliced_step]. apply placement_if_or_true. left. apply placement_if_or_true. right.
      apply placement_if_and_true. split; [apply placement_if_and_true; split|].
      * rewrite shape. now apply over_last_iff.
      * destruct found as (p & ->). reflexivity.
      * exact (prefix_ok [_] es eq_refl ltac:(discriminate) prefix).
  - cbn [sliced_step]. apply placement_if_or_true. right. apply placement_if_and_true. split.
    + apply last_comparison_b_complete with (q := q); [exact right| |].
      * rewrite shape. apply exact_list_read; [exact sources|].
        intros S_ p source_member. eapply exact_ok; [reflexivity|left]. now rewrite shape.
      * eapply exact_ok; [reflexivity|now right|]. now rewrite shape.
    + exact (prefix_ok [_; _] es eq_refl ltac:(discriminate) prefix).
  - assert (head : entry_ok m vis hid (Some Z) es (star_cell k F G r bs)) by now inversion placed.
    destruct allowed as [-> | ->].
    + inversion head; subst; contradiction.
    + assert (carrier : from_carrier vis hid (Some Z) es (val_source F)).
      { inversion head; subst.
        match goal with
        | last : LastOnly = LastOnly -> from_carrier _ _ _ _ _ |- _ => exact (last eq_refl)
        end. }
      destruct (select_available previous fuel hid Z vis es (val_source F) q
        carrier projected (cone_ok k F G r bs es eq_refl)) as (p & found).
      cbn [sliced_step]. rewrite (term_ok k F G r bs es eq_refl term), found.
      exact (prefix_ok [_] es eq_refl ltac:(discriminate) prefix).
Qed.
