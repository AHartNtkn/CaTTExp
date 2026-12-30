(* A lookup at a retained carrier either stays in the retained entries or
   takes all of its El data from the declarations above the boundary. *)
From Stdlib Require Import List Lia.
From CaTTExp.Kernel Require Import Places.
From CaTTExp.Facts Require Import PlacesAmbientFamilies PlacesAmbientSyntax RelativePlaceLookup SourceMap.
Import ListNotations.

Lemma el_of_shifted_present before es i F :
  el_of es i = Some F ->
  el_of (before ++ es) (total entry_size before + i) =
    Some (wk_fam (total entry_size before) F).
Proof.
  unfold el_of, locate.
  rewrite RelativePlaceLookup.locate_past_prefix, app_nil_r, (RelativePlaceLookup.locate_accumulated (rev before) es i).
  destruct (locate_ [] es i) as [[[[newer e] earlier] j]|] eqn:found; [|discriminate].
  change (RelativePlaceLookup.entry_el i newer e = Some F ->
    RelativePlaceLookup.entry_el (total entry_size before + i) (newer ++ rev before) e =
    Some (wk_fam (total entry_size before) F)).
  destruct e; try (rewrite RelativePlaceLookup.noncarrier_has_no_el by discriminate; discriminate).
  pose proof (locate_decomposition _ _ _ _ _ _ _ found) as (_ & _ & offset).
  destruct newer as [|d newer]; [discriminate|].
  destruct d; try discriminate.
  - destruct newer as [|d newer]; [discriminate|].
    destruct d; try discriminate.
    intros [= <-]. cbn [RelativePlaceLookup.entry_el app]. rewrite RelativePlaceLookup.wk_fam_variables.
    cbn [total entry_size] in offset. f_equal. f_equal. f_equal. lia.
  - intros [= <-]. cbn [RelativePlaceLookup.entry_el app]. rewrite RelativePlaceLookup.wk_fam_variables.
    cbn [total entry_size] in offset. f_equal. f_equal. f_equal. lia.
Qed.

Lemma el_of_at_split_carrier before es i F :
  el_of (before ++ es) (total entry_size before + i) = Some F ->
  (exists G, el_of es i = Some G /\ F = wk_fam (total entry_size before) G) \/
  (exists v s k, F = Fam v s (vs k fib_size) /\ k + fib_size <= total entry_size before).
Proof.
  intro found. destruct (el_of es i) as [G|] eqn:old.
  - rewrite (el_of_shifted_present before es i G old) in found. injection found as same. left. exists G. split; [reflexivity|now symmetry].
  - right. unfold el_of, locate in found, old.
    rewrite RelativePlaceLookup.locate_past_prefix, RelativePlaceLookup.locate_accumulated, app_nil_r in found.
    destruct (locate_ [] es i) as [[[[newer e] earlier] j]|] eqn:located; [|discriminate].
    change (RelativePlaceLookup.entry_el i newer e = None) in old.
    change (RelativePlaceLookup.entry_el (total entry_size before + i) (newer ++ rev before) e = Some F) in found.
    destruct e; try (rewrite RelativePlaceLookup.noncarrier_has_no_el in found by discriminate; discriminate).
    pose proof (locate_decomposition _ _ _ _ _ _ _ located) as (_ & slot & offset).
    assert (j = 0) by (cbn [entry_size] in slot; lia).
    subst j.
    destruct newer as [|d newer].
    + cbn [rev total] in offset. replace i with 0 in found by lia.
      pose proof (reversed_entry_width before) as bound.
      destruct (rev before) as [|p prefix]; [discriminate|].
      destruct p; try discriminate.
      * destruct prefix as [|a prefix]; [discriminate|].
        destruct a; try discriminate.
        cbn [total entry_size] in bound.
        cbn [RelativePlaceLookup.entry_el app] in found. injection found as <-.
        do 3 eexists. split; [reflexivity|lia].
      * cbn [total entry_size] in bound.
        cbn [RelativePlaceLookup.entry_el app] in found. injection found as <-.
        do 3 eexists. split; [reflexivity|lia].
    + destruct d; try discriminate found; try discriminate old.
      destruct newer as [|d newer].
      * cbn [rev total entry_size] in offset. replace i with 1 in found by lia.
        pose proof (reversed_entry_width before) as bound.
        destruct (rev before) as [|p tail]; [discriminate|].
        destruct p; try discriminate.
        cbn [total entry_size] in bound.
        cbn [RelativePlaceLookup.entry_el app] in found. injection found as <-.
        do 3 eexists. split; [reflexivity|lia].
      * destruct d; discriminate.
Qed.

Local Lemma el_total_of_indexed_data k v s :
  fam_total (Fam v s (vs k fib_size)) = var (k + (fib_size - 1)).
Proof.
  unfold fam_total, part_of, vs.
  change (nth 7 (map var (seq k 8)) (var 0) = var (k + 7)).
  rewrite map_nth, seq_nth by lia. reflexivity.
Qed.

Corollary el_of_split_data_retained before es i F :
  el_of (before ++ es) (total entry_size before + i) = Some F ->
  over_ctx (total entry_size before) (fam_total F) ->
  exists G, el_of es i = Some G /\ F = wk_fam (total entry_size before) G.
Proof.
  intros found support.
  destruct (el_of_at_split_carrier before es i F found) as [retained | (v & s & k & -> & inside)];
    [exact retained|].
  rewrite el_total_of_indexed_data in support.
  destruct support as [X same]. destruct X; try discriminate same.
  change (var (total entry_size before + n) = var (k + (fib_size - 1))) in same.
  injection same as index. unfold fib_size in *. lia.
Qed.
