(* Replace a band of outer entries. Variables in the removed band are
   sent to the closed object top, and binders above it are protected. *)
From Stdlib Require Import List Lia.
From CaTTExp.Kernel Require Import Places.
From CaTTExp.Facts Require Import PlacesAmbientFamilies PlacesAmbientFrame PlacesAmbientSyntax
  RelativeElAtCut RelativePlaceLookup SourceMap SourceSubstitution StructureSourceSubstitution Substitution.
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

Local Lemma replacement_el_in_earlier_suffix before removed pad after j G :
  el_of after j = Some G ->
  let i := total entry_size before + total entry_size removed + j in
  let F := wk_fam (total entry_size before + total entry_size removed) G in
  exists k, replacement_sub before removed pad i = var k /\
    el_of (replaced_view before removed pad after) k = Some (sub_fam (replacement_sub before removed pad) F).
Proof.
  intros found i F. unfold i, F, replaced_view.
  set (newer := substitute_entries (replace_variables removed pad) before).
  assert (width : total entry_size newer = total entry_size before) by apply substitute_entries_size.
  rewrite replacement_sub_at_suffix. eexists. split; [reflexivity|].
  rewrite app_assoc.
  replace (total entry_size before + total entry_size pad + j)
    with (total entry_size (newer ++ pad) + j) by now rewrite total_entry_size_app, width.
  rewrite (el_of_shifted_present (newer ++ pad) after j G found). f_equal.
  rewrite total_entry_size_app, width,
    <- (wk_fam_add (total entry_size before) (total entry_size removed)).
  unfold replacement_sub.
  now rewrite sub_wk_family, sub_weakened_family_at_suffix, wk_fam_add.
Qed.

Theorem replacement_el_at_a_surviving_total before removed pad after i F j :
  detached_prefix before -> el_of (before ++ removed ++ after) i = Some F ->
  fam_total F = var j ->
  (exists a, replacement_sub before removed pad j = var a) ->
  exists k, replacement_sub before removed pad i = var k /\
    el_of (replaced_view before removed pad after) k = Some (sub_fam (replacement_sub before removed pad) F).
Proof.
  intros safe found total_eq [a kept].
  set (b := total entry_size before) in *.
  set (m := total entry_size removed) in *.
  destruct (Nat.lt_ge_cases i b) as [newest|older].
  - rewrite el_of_before_suffix in found by exact newest.
    exists i. split; [now apply replacement_sub_at_prefix|].
    unfold replaced_view.
    rewrite el_of_before_suffix by (now rewrite substitute_entries_size).
    rewrite el_of_substituted_entries.
    destruct (protected_el_substitution (replace_variables removed pad) before i F found) as [_ same].
    unfold replacement_sub. now rewrite same.
  - set (i0 := i - b).
    assert (position : b + i0 = i) by (unfold i0; lia).
    replace i with (total entry_size before + i0) in found by exact position.
    rewrite el_of_at_detached_suffix in found by exact safe.
    destruct (el_of (removed ++ after) i0) as [F0|] eqn:lower; [|discriminate].
    cbn [option_map] in found. injection found as <-.
    destruct (PlacesAmbientFamilies.protected_el_parts _ _ _ lower) as (v & s & q & exact_family & block & _).
    assert (total_pos : j = b + (q + (fib_size - 1))).
    {
      rewrite exact_family, RelativePlaceLookup.wk_fam_variables, RelativeElAtCut.el_total_of_indexed_data in total_eq.
      injection total_eq as total_index.
      change (b + q + (fib_size - 1) = j) in total_index. lia.
    }
    assert (total_kept : m <= q + (fib_size - 1)).
    {
      destruct (Nat.lt_ge_cases (q + (fib_size - 1)) m) as [erased|retained]; [|exact retained].
      rewrite total_pos, replacement_sub_in_band in kept by exact erased. discriminate.
    }
    assert (older_index : m <= i0) by (unfold fib_size in *; lia).
    set (h := i0 - m).
    replace i0 with (total entry_size removed + h) in lower by (unfold h; lia).
    assert (old_scope : over_ctx m (fam_total F0)).
    {
      rewrite exact_family, RelativeElAtCut.el_total_of_indexed_data.
      exists (var (q + (fib_size - 1) - m)).
      change (var (m + (q + (fib_size - 1) - m)) = var (q + (fib_size - 1))).
      f_equal. lia.
    }
    destruct (el_of_split_data_retained removed after h F0 lower old_scope) as (G & retained & ->).
    rewrite wk_fam_add.
    replace i with (b + m + h) by (unfold h; lia).
    apply replacement_el_in_earlier_suffix. exact retained.
Qed.
