(* A replaced band can lie in the visible entries or, inside a structure,
   among the entries that have become hidden. *)
From Stdlib Require Import List Lia.
From CaTTExp.Kernel Require Import Places.
From CaTTExp.Facts Require Import PlacesAmbientFrame PlacesAmbientPlacement PlacesAmbientSyntax RelativePlaceLookup
  RelativePlacementFrame SignatureContextSubstitution SourceMap SourceSubstitution StructureSourceSubstitution Substitution.
Import ListNotations.

Inductive placement_replacement removed pad :
    (nat -> tm) -> list entry -> list entry -> option tm ->
    list entry -> list entry -> option tm -> Prop :=
| replace_visible before after hid bz f :
    detached_prefix before ->
    (forall i, f i = replacement_sub before removed pad i) ->
    placement_replacement removed pad f (before ++ removed ++ after) hid bz (replaced_view before removed pad after) hid bz
| replace_hidden before after vis bz f :
    detached_prefix (vis ++ before) ->
    (forall i, f i = up_sub (total entry_size vis) (replacement_sub before removed pad) i) ->
    placement_replacement removed pad f vis (before ++ removed ++ after) bz
      (replaced_entries before removed pad vis) (replaced_view before removed pad after)
      (option_map (sub (replacement_sub before removed pad)) bz).

Lemma placement_replacement_under removed pad f vis hid bz vis' hid' bz' es :
  placement_replacement removed pad f vis hid bz vis' hid' bz' ->
  detached_prefix es ->
  placement_replacement removed pad (up_sub (total entry_size es) f) (es ++ vis) hid bz
    (substitute_entries f es ++ vis') hid' bz'.
Proof.
  intros ins local_safe.
  destruct ins as [before after hid bz f safe eqf|before after vis bz f safe eqf].
  - rewrite app_assoc, (substitute_entries_ext f _ es eqf).
    change (placement_replacement removed pad (up_sub (total entry_size es) f) ((es ++ before) ++ removed ++ after) hid bz
      (replaced_entries before removed pad es ++ replaced_view before removed pad after) hid bz).
    rewrite <- replaced_view_under.
    apply replace_visible.
    + now apply detached_prefix_append.
    + intro i. rewrite replacement_sub_under. unfold up_sub. now rewrite eqf.
  - unfold replaced_entries.
    rewrite (substitute_entries_ext f _ es eqf), <- substitute_entries_app.
    apply replace_hidden.
    + rewrite <- app_assoc. now apply detached_prefix_append.
    + intro i. rewrite total_entry_size_app, <- up_sub_nested. unfold up_sub. now rewrite eqf.
Qed.

Lemma placement_replacement_hidden removed pad f vis hid bz vis' hid' bz' Z :
  placement_replacement removed pad f vis hid bz vis' hid' bz' ->
  placement_replacement removed pad f [] (vis ++ hid) (Some Z) [] (vis' ++ hid') (Some (sub f Z)).
Proof.
  destruct 1 as [before after hid bz f safe eqf|before after vis bz f safe eqf].
  - unfold replaced_view. rewrite <- !app_assoc.
    rewrite (SourceSubstitution.sub_agree _ _ _ eqf).
    apply replace_hidden; [exact safe|].
    intro i. rewrite eqf. change (replacement_sub before removed pad i = up_sub 0 (replacement_sub before removed pad) (0 + i)).
    now rewrite up_sub_shift, wk_zero.
  - rewrite app_assoc, <- replaced_view_under.
    assert (agree : forall i, f i = replacement_sub (vis ++ before) removed pad i).
    { intro i. now rewrite replacement_sub_under. }
    rewrite (SourceSubstitution.sub_agree _ _ _ agree).
    apply replace_hidden; [exact safe|].
    intro i. rewrite agree. change (replacement_sub (vis ++ before) removed pad i = up_sub 0 (replacement_sub (vis ++ before) removed pad) (0 + i)).
    now rewrite up_sub_shift, wk_zero.
Qed.

Lemma placement_replacement_base_present removed pad f vis hid bz vis' hid' bz' :
  placement_replacement removed pad f vis hid bz vis' hid' bz' ->
  bz <> None -> bz' <> None.
Proof. destruct 1; [exact id|now destruct bz]. Qed.

Lemma placement_replacement_place removed pad f vis hid bz vis' hid' bz' i :
  placement_replacement removed pad f vis hid bz vis' hid' bz' ->
  is_place vis i ->
  (exists j, f i = var j /\ is_place vis' j) \/ f i = top.
Proof.
  destruct 1 as [before after hid bz f safe eqf|before after vis bz f safe eqf].
  - rewrite eqf. apply replacement_preserves_place.
  - intros place. left.
    assert (inside : i < total entry_size vis).
    { destruct (Nat.lt_ge_cases i (total entry_size vis)) as [inside|outside]; [exact inside|].
      exact (False_rect _ (place (comp_index_outside _ _ outside))). }
    exists i. split.
    + rewrite eqf. now apply up_sub_keeps.
    + unfold replaced_entries, is_place, substitute_entries.
      now rewrite comp_index_substituted_signature.
Qed.

Local Lemma sub_fam_agree f g F :
  (forall i, f i = g i) -> sub_fam f F = sub_fam g F.
Proof.
  intro agrees.
  pose proof (sub_entry_ext (over_value (itself (var 0) F) None) f g agrees) as equation.
  now injection equation.
Qed.

Lemma placement_replacement_el removed pad f vis hid bz vis' hid' bz' i F :
  detached_without_el removed -> detached_prefix pad ->
  placement_replacement removed pad f vis hid bz vis' hid' bz' ->
  el_of (vis ++ hid) i = Some F ->
  exists j, f i = var j /\ el_of (vis' ++ hid') j = Some (sub_fam f F).
Proof.
  intros band_safe pad_safe. destruct 1 as [before after hid bz f safe eqf|before after vis bz f safe eqf].
  - unfold replaced_view. rewrite <- !app_assoc.
    intro found.
    destruct (replacement_preserves_el before removed pad (after ++ hid) i F safe band_safe pad_safe found)
      as (j & moved & family).
    exists j. split; [now rewrite eqf|].
    change (el_of (replaced_view before removed pad (after ++ hid)) j = Some (sub_fam f F)).
    rewrite family. f_equal. symmetry. now apply sub_fam_agree.
  - rewrite app_assoc, <- replaced_view_under.
    assert (agree : forall j, f j = replacement_sub (vis ++ before) removed pad j).
    { intro j. now rewrite replacement_sub_under. }
    intro found.
    destruct (replacement_preserves_el (vis ++ before) removed pad after i F safe band_safe pad_safe found)
      as (j & moved & family).
    exists j. split; [now rewrite agree|].
    rewrite family. f_equal. symmetry. now apply sub_fam_agree.
Qed.

Local Lemma replacement_sub_wk before removed pad after t :
  sub (replacement_sub before removed pad)
    (wk (total entry_size before + total entry_size removed + after) t) =
  wk (total entry_size before + total entry_size pad + after) t.
Proof.
  rewrite !wk_as_sub. apply sub_tm_comp. intro i.
  change (replacement_sub before removed pad (total entry_size before + total entry_size removed + after + i) =
    var (total entry_size before + total entry_size pad + after + i)).
  rewrite <- (Nat.add_assoc (total entry_size before + total entry_size removed) after i),
    replacement_sub_at_suffix.
  f_equal. lia.
Qed.

Lemma placement_replacement_over_ctx removed pad f vis hid bz vis' hid' bz' t :
  placement_replacement removed pad f vis hid bz vis' hid' bz' ->
  over_ctx (total entry_size (vis ++ hid)) t ->
  over_ctx (total entry_size (vis' ++ hid')) (sub f t).
Proof.
  intros ins [T <-].
  destruct ins as [before after hid bz f safe eqf|before after vis bz f safe eqf]; exists T.
  - rewrite (SourceSubstitution.sub_agree _ _ _ eqf).
    rewrite !total_entry_size_app, replaced_view_width.
    replace (total entry_size before + (total entry_size removed + total entry_size after) + total entry_size hid)
      with (total entry_size before + total entry_size removed + (total entry_size after + total entry_size hid)) by lia.
    rewrite replacement_sub_wk. f_equal. lia.
  - assert (agree : forall i, f i = replacement_sub (vis ++ before) removed pad i).
    { intro i. now rewrite replacement_sub_under. }
    rewrite (SourceSubstitution.sub_agree _ _ _ agree), app_assoc, <- replaced_view_under.
    rewrite !total_entry_size_app, replaced_view_width.
    replace (total entry_size vis + total entry_size before + (total entry_size removed + total entry_size after))
      with (total entry_size (vis ++ before) + total entry_size removed + total entry_size after)
      by (rewrite total_entry_size_app; lia).
    symmetry. apply replacement_sub_wk.
Qed.

Lemma placement_replacement_under_visible removed pad f vis hid bz vis' hid' bz' :
  placement_replacement removed pad f vis hid bz vis' hid' bz' ->
  exists g,
    (hid' = hid /\ bz' = bz /\ (forall i, g i = var i) \/
      placement_replacement removed pad g [] hid bz [] hid' bz') /\
    bz' = option_map (sub g) bz /\
    forall i, f (total entry_size vis + i) = wk (total entry_size vis') (g i).
Proof.
  destruct 1 as [before after hid bz f safe eqf|before after vis bz f safe eqf].
  - exists var. split; [left; now repeat split|].
    split.
    + destruct bz as [Z|]; [|reflexivity]. cbn [option_map].
      now rewrite (sub_tm_identity Z var (fun _ => eq_refl)).
    + intro i. rewrite eqf, !total_entry_size_app, replaced_view_width.
      replace (total entry_size before + (total entry_size removed + total entry_size after) + i)
        with (total entry_size before + total entry_size removed + (total entry_size after + i)) by lia.
      rewrite replacement_sub_at_suffix. change (var (total entry_size before + total entry_size pad + (total entry_size after + i)) =
        var (total entry_size before + total entry_size pad + total entry_size after + i)).
      f_equal. lia.
  - exists (replacement_sub before removed pad). split.
    + right. apply (replace_hidden removed pad before after [] bz).
      * destruct before as [|e before].
        -- exact I.
        -- exact (Logic.proj1 (detached_prefix_nonempty_suffix vis (e :: before) ltac:(discriminate)) safe).
      * intro i. apply eq_sym, SignatureContextSubstitution.up_sub_zero.
    + split; [reflexivity|].
      intro i. rewrite eqf, up_sub_shift. unfold replaced_entries. now rewrite substitute_entries_size.
Qed.

Lemma placed_entries_detached m vis hid bz es :
  all_entries m vis hid bz es -> detached_prefix es.
Proof.
  induction 1 as [|m vis hid bz e es tail IH head]; [exact I|].
  destruct es as [|a es].
  - inversion head; subst; try exact I; contradiction.
  - apply (Logic.proj2 (detached_prefix_nonempty_suffix [e] (a :: es) ltac:(discriminate))).
    exact IH.
Qed.

Lemma weaken_through_replacement f g a a' t :
  (forall i, f (a + i) = wk a' (g i)) ->
  sub f (wk a t) = wk a' (sub g t).
Proof.
  intro agrees. rewrite !wk_as_sub.
  rewrite (sub_tm_comp t g _ (fun i => wk a' (g i))) by (intro i; symmetry; apply wk_as_sub).
  now apply sub_tm_comp.
Qed.

Lemma weaken_value_through_replacement f g a a' w :
  (forall i, f (a + i) = wk a' (g i)) ->
  sub_value f (wk_value a w) = wk_value a' (sub_value g w).
Proof.
  intro agrees. unfold wk_value. rewrite !ren_value_as_sub.
  rewrite (StructureSourceSubstitution.sub_value_comp w g _ (fun i => wk a' (g i)))
    by (intro i; symmetry; apply wk_as_sub).
  now apply StructureSourceSubstitution.sub_value_comp.
Qed.

Lemma placement_replacement_star_cov_frame removed pad f vis hid bz vis' hid' bz' t :
  placement_replacement removed pad f vis hid bz vis' hid' bz' ->
  (forall f' vis'' hid'' bz'', placement_replacement removed pad f' vis [] bz vis'' hid'' bz'' ->
    cov vis'' hid'' bz'' (sub f' t)) ->
  cov vis [] bz t ->
  cov vis' [] bz' (sub f t).
Proof.
  intros frame IH base.
  destruct frame as [before after hid bz f safe eqf|before after vis bz f safe eqf].
  - apply IH. now apply replace_visible.
  - assert (same : forall i, up_sub 0 (replacement_sub before removed pad) i = replacement_sub before removed pad i)
      by apply SignatureContextSubstitution.up_sub_zero.
    destruct placement_ambient_transport as (covariant & _).
    specialize (covariant vis [] bz t base (replacement_sub before removed pad)).
    unfold PlacesAmbientPlacement.cov_after_substitution in covariant.
    unfold place_visible, place_visible_sub, place_hidden, place_base in covariant.
    rewrite app_nil_r, (substitute_entries_ext _ _ _ same) in covariant.
    assert (base_same :
      option_map (sub (up_sub 0 (replacement_sub before removed pad))) bz =
      option_map (sub (replacement_sub before removed pad)) bz).
    { destruct bz as [Z|]; [|reflexivity]. cbn [option_map].
      f_equal. now apply SourceSubstitution.sub_agree. }
    cbn [total] in covariant. rewrite base_same in covariant.
    unfold replaced_entries.
    now rewrite (SourceSubstitution.sub_agree _ _ _ eqf).
Qed.
