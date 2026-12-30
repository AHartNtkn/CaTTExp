(* Replace a band of outer entries. Variables in the removed band are
   sent to the closed object top, and binders above it are protected. *)
From Stdlib Require Import List Lia.
From CaTTExp.Kernel Require Import Places.
From CaTTExp.Facts Require Import PlacesAmbientFamilies PlacesAmbientFrame PlacesAmbientSyntax
  RelativePlaceLookup SourceMap SourceSubstitution StructureSourceSubstitution Substitution.
Import ListNotations.

Definition replace_variables removed pad i :=
  if i <? total entry_size removed then top
  else var (total entry_size pad + (i - total entry_size removed)).

Definition replacement_sub before removed pad :=
  up_sub (total entry_size before) (replace_variables removed pad).

Definition replaced_view before removed pad after :=
  substitute_entries (replace_variables removed pad) before ++ pad ++ after.

Definition replaced_entries before removed pad es :=
  substitute_entries (replacement_sub before removed pad) es.

Lemma replaced_view_width before removed pad after :
  total entry_size (replaced_view before removed pad after) =
  total entry_size before + total entry_size pad + total entry_size after.
Proof. unfold replaced_view. rewrite !total_entry_size_app, substitute_entries_size. lia. Qed.

Lemma replacement_sub_under before removed pad es i :
  replacement_sub (es ++ before) removed pad i =
  up_sub (total entry_size es) (replacement_sub before removed pad) i.
Proof. unfold replacement_sub. rewrite total_entry_size_app. symmetry. apply up_sub_nested. Qed.

Lemma replaced_view_under before removed pad after es :
  replaced_view (es ++ before) removed pad after =
  replaced_entries before removed pad es ++ replaced_view before removed pad after.
Proof.
  unfold replaced_view, replaced_entries, replacement_sub.
  rewrite substitute_entries_app, <- app_assoc. reflexivity.
Qed.

Lemma replace_variables_at_suffix removed pad i :
  replace_variables removed pad (total entry_size removed + i) =
  var (total entry_size pad + i).
Proof.
  unfold replace_variables.
  rewrite (Logic.proj2 (Nat.ltb_ge (total entry_size removed + i) (total entry_size removed)) ltac:(lia)).
  f_equal. lia.
Qed.

Lemma replacement_sub_at_suffix before removed pad i :
  replacement_sub before removed pad (total entry_size before + total entry_size removed + i) =
  var (total entry_size before + total entry_size pad + i).
Proof.
  unfold replacement_sub. rewrite <- (Nat.add_assoc (total entry_size before)), up_sub_shift.
  rewrite replace_variables_at_suffix. change (var (total entry_size before + (total entry_size pad + i)) =
    var (total entry_size before + total entry_size pad + i)).
  f_equal. lia.
Qed.

Lemma replacement_sub_in_band before removed pad i :
  i < total entry_size removed ->
  replacement_sub before removed pad (total entry_size before + i) = top.
Proof.
  intro inside. unfold replacement_sub. rewrite up_sub_shift. unfold replace_variables.
  rewrite (Logic.proj2 (Nat.ltb_lt _ _) inside). reflexivity.
Qed.

Lemma replacement_sub_at_prefix before removed pad i :
  i < total entry_size before -> replacement_sub before removed pad i = var i.
Proof. apply up_sub_keeps. Qed.

Lemma replacement_preserves_place before removed pad after i :
  is_place (before ++ removed ++ after) i ->
  (exists j, replacement_sub before removed pad i = var j /\
    is_place (replaced_view before removed pad after) j) \/
  replacement_sub before removed pad i = top.
Proof.
  intro found. unfold replaced_view.
  set (newer := substitute_entries (replace_variables removed pad) before).
  assert (width : total entry_size newer = total entry_size before) by apply substitute_entries_size.
  destruct (Nat.lt_ge_cases i (total entry_size before)) as [within|past].
  - left. exists i. split; [now apply replacement_sub_at_prefix|].
    apply (Logic.proj2 (is_place_before_suffix newer (pad ++ after) i ltac:(now rewrite width))).
    unfold newer, substitute_entries, is_place.
    rewrite comp_index_substituted_signature.
    exact (Logic.proj1 (is_place_before_suffix _ _ _ within) found).
  - destruct (Nat.lt_ge_cases i (total entry_size before + total entry_size removed)) as [inside|outside].
    + right. replace i with (total entry_size before + (i - total entry_size before)) by lia.
      apply replacement_sub_in_band. lia.
    + left. set (j := i - (total entry_size before + total entry_size removed)).
      replace i with (total entry_size before + total entry_size removed + j) in found |- * by (unfold j; lia).
      rewrite replacement_sub_at_suffix. eexists. split; [reflexivity|].
      rewrite app_assoc in found |- *.
      replace (total entry_size before + total entry_size removed + j)
        with (total entry_size (before ++ removed) + j) in found by now rewrite total_entry_size_app.
      apply is_place_at_suffix in found.
      replace (total entry_size before + total entry_size pad + j)
        with (total entry_size (newer ++ pad) + j) by now rewrite total_entry_size_app, width.
      now apply is_place_at_suffix.
Qed.

Lemma detached_prefix_substituted f es :
  detached_prefix es -> detached_prefix (substitute_entries f es).
Proof.
  induction es as [|e es IH]; intros safe; [exact I|].
  rewrite substitute_entries_cons. destruct es as [|a es].
  - destruct e; exact safe.
  - apply (Logic.proj2 (detached_prefix_nonempty_suffix [_]
      (substitute_entries f (a :: es)) ltac:(rewrite substitute_entries_cons; discriminate))).
    apply IH. exact (Logic.proj1 (detached_prefix_nonempty_suffix [e] (a :: es) ltac:(discriminate)) safe).
Qed.

Local Lemma wk_fam_add a b F : wk_fam a (wk_fam b F) = wk_fam (a + b) F.
Proof.
  destruct F as [v s G|w].
  - cbn [wk_fam tr_fam]. f_equal. rewrite map_map. apply map_ext, wk_add.
  - change (Val (wk_value a (wk_value b w)) = Val (wk_value (a + b) w)).
    f_equal. unfold wk_value. rewrite !ren_value_as_sub.
    apply StructureSourceSubstitution.sub_value_comp. intros i. cbn [sub tr_tm]. f_equal. lia.
Qed.

Local Lemma sub_weakened_family_at_suffix removed pad F :
  sub_fam (replace_variables removed pad) (wk_fam (total entry_size removed) F) =
    wk_fam (total entry_size pad) F.
Proof.
  destruct F as [v s G|w].
  - change (Fam v s (map (sub (replace_variables removed pad)) (map (wk (total entry_size removed)) G)) =
      Fam v s (map (wk (total entry_size pad)) G)).
    f_equal. rewrite map_map. apply map_ext. intro t.
    rewrite !wk_as_sub. apply sub_tm_comp. apply replace_variables_at_suffix.
  - change (Val (sub_value (replace_variables removed pad) (wk_value (total entry_size removed) w)) =
      Val (wk_value (total entry_size pad) w)).
    f_equal. unfold wk_value. rewrite !ren_value_as_sub.
    apply StructureSourceSubstitution.sub_value_comp. apply replace_variables_at_suffix.
Qed.

Lemma replacement_preserves_el_at_retained_index before removed pad after i F :
  detached_prefix before -> detached_prefix removed -> detached_prefix pad ->
  (i < total entry_size before \/ total entry_size before + total entry_size removed <= i) ->
  el_of (before ++ removed ++ after) i = Some F ->
  exists j, replacement_sub before removed pad i = var j /\
    el_of (replaced_view before removed pad after) j = Some (sub_fam (replacement_sub before removed pad) F).
Proof.
  intros safe band_detached pad_safe retained found. unfold replaced_view.
  set (newer := substitute_entries (replace_variables removed pad) before).
  assert (width : total entry_size newer = total entry_size before) by apply substitute_entries_size.
  destruct (Nat.lt_ge_cases i (total entry_size before)) as [within|past].
  - rewrite el_of_before_suffix in found by exact within.
    exists i. split; [now apply replacement_sub_at_prefix|].
    rewrite el_of_before_suffix by now rewrite width.
    unfold newer. rewrite el_of_substituted_entries.
    destruct (protected_el_substitution (replace_variables removed pad) before i F found)
      as [_ kept]. unfold replacement_sub. now rewrite kept.
  - destruct (Nat.lt_ge_cases i (total entry_size before + total entry_size removed)) as [inside|outside].
    + lia.
    + set (j := i - (total entry_size before + total entry_size removed)).
      replace i with (total entry_size before + total entry_size removed + j) in found |- * by (unfold j; lia).
      rewrite replacement_sub_at_suffix. eexists. split; [reflexivity|].
      rewrite app_assoc in found |- *.
      replace (total entry_size before + total entry_size removed + j)
        with (total entry_size (before ++ removed) + j) in found by now rewrite total_entry_size_app.
      rewrite el_of_at_detached_suffix in found
        by (apply detached_prefix_append; [exact safe|exact band_detached]).
      destruct (el_of after j) as [G|] eqn:family; [|discriminate].
      injection found as <-.
      replace (total entry_size before + total entry_size pad + j)
        with (total entry_size (newer ++ pad) + j) by now rewrite total_entry_size_app, width.
      rewrite el_of_at_detached_suffix
        by (apply detached_prefix_append; [now apply detached_prefix_substituted|exact pad_safe]).
      rewrite family. cbn [option_map]. f_equal.
      rewrite !total_entry_size_app, width, <- (wk_fam_add (total entry_size before) (total entry_size removed)).
      unfold replacement_sub. now rewrite sub_wk_family, sub_weakened_family_at_suffix, wk_fam_add.
Qed.


Lemma replacement_preserves_el before removed pad after i F :
  detached_prefix before -> detached_without_el removed -> detached_prefix pad ->
  el_of (before ++ removed ++ after) i = Some F ->
  exists j, replacement_sub before removed pad i = var j /\
    el_of (replaced_view before removed pad after) j = Some (sub_fam (replacement_sub before removed pad) F).
Proof.
  intros safe [band_detached no_family] pad_safe found.
  apply replacement_preserves_el_at_retained_index; [exact safe|exact band_detached|exact pad_safe| |exact found].
  destruct (Nat.lt_ge_cases i (total entry_size before)) as [inside|past]; [now left|right].
  destruct (Nat.lt_ge_cases i (total entry_size before + total entry_size removed)) as [inside|outside]; [|exact outside].
  replace i with (total entry_size before + (i - total entry_size before)) in found by lia.
  rewrite el_of_at_detached_suffix in found by exact safe.
  rewrite el_of_before_suffix in found by lia.
  now rewrite no_family in found.
Qed.

Lemma detached_without_el_substituted f es :
  detached_without_el es -> detached_without_el (substitute_entries f es).
Proof.
  intros [detached no_family]. split.
  - now apply detached_prefix_substituted.
  - intro i. now rewrite el_of_substituted_entries.
Qed.
