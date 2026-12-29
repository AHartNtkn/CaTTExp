(* An actual carrier projection can be read from its companion entry in a
   slice. This supplies the cone's projection when its source is a carrier. *)
From CaTTExp.Kernel Require Import Places.
From CaTTExp.Facts Require Import PlacesAmbientFrame PlacesAmbientSlice PlacesAmbientSyntax
  RenamingSyntax SourceSubstitution.

Local Definition located_carrier (found : option (list entry * entry * list entry * nat)) :=
  match found with Some (_, carrier, _, _) => true | _ => false end.

Local Lemma located_carrier_independent es i later later' :
  located_carrier (locate_ later es i) = located_carrier (locate_ later' es i).
Proof.
  revert later later' i. induction es as [|e es IH]; intros later later' i; [reflexivity|].
  cbn [locate_]. destruct (i <? entry_size e); [now destruct e|apply IH].
Qed.

Local Lemma is_carrier_after_entry e es i :
  is_carrier (e :: es) (entry_size e + i) = is_carrier es i.
Proof.
  change (located_carrier (locate_ [] (e :: es) (entry_size e + i)) =
    located_carrier (locate_ [] es i)).
  cbn [locate_].
  assert (after : (entry_size e + i <? entry_size e) = false) by (apply Nat.ltb_ge; lia).
  rewrite after. replace (entry_size e + i - entry_size e) with i by lia.
  apply located_carrier_independent.
Qed.

Local Lemma is_carrier_app_inside vis es i :
  i < total entry_size es -> is_carrier (es ++ vis) i = is_carrier es i.
Proof.
  change (i < total entry_size es ->
    located_carrier (locate_ [] (es ++ vis) i) = located_carrier (locate_ [] es i)).
  generalize (@nil entry) as later. revert i.
  induction es as [|e es IH]; intros i later inside; [cbn [total] in inside; lia|].
  cbn [app locate_ total] in *. destruct (i <? entry_size e) eqn:before; [reflexivity|].
  apply Nat.ltb_ge in before. apply IH. lia.
Qed.

Local Lemma signature_lookup_after_prefix pre es j :
  nth_error (sg_ctx (pre ++ es)) (total entry_size pre + j) = nth_error (sg_ctx es) j.
Proof.
  induction pre as [|e pre IH]; [reflexivity|].
  cbn [app sg_ctx total].
  rewrite nth_error_app2, length_map, length_rev, length_seq.
  - now replace (entry_size e + total entry_size pre + j - entry_size e) with
      (total entry_size pre + j) by lia.
  - rewrite length_map, length_rev, length_seq. lia.
Qed.

Local Definition carrier_declaration Z es i :=
  exists j A, i = S j /\ nth_error (sg_ctx es) j = Some A /\
    wk_ty (S j) A = maps [var (S j)] (core_at es Z).

Local Lemma carrier_declaration_after_prefix Z pre es i :
  carrier_declaration Z es i -> carrier_declaration Z (pre ++ es) (total entry_size pre + i).
Proof.
  intros (j & A & -> & lookup & declared). exists (total entry_size pre + j), A.
  repeat split.
  - lia.
  - now rewrite signature_lookup_after_prefix.
  - replace (S (total entry_size pre + j)) with (total entry_size pre + S j) by lia.
    rewrite <- wk_ty_plus, declared.
    change (maps [var (total entry_size pre + S j)] (wk (total entry_size pre) (core_at es Z)) =
      maps [var (total entry_size pre + S j)] (core_at (pre ++ es) Z)).
    unfold core_at. now rewrite wk_add, total_entry_size_app.
Qed.

Local Lemma carrier_declaration_after_noncarrier Z vis es e :
  e <> carrier ->
  (forall i, is_carrier es i = true -> carrier_declaration Z (es ++ vis) i) ->
  forall i, is_carrier (e :: es) i = true -> carrier_declaration Z ((e :: es) ++ vis) i.
Proof.
  intros noncarrier previous i found.
  destruct (Nat.lt_ge_cases i (entry_size e)) as [before|after].
  - exfalso. change (located_carrier (locate_ [] (e :: es) i) = true) in found.
    cbn [locate_] in found. apply Nat.ltb_lt in before. rewrite before in found.
    now destruct e.
  - assert (offset : entry_size e + (i - entry_size e) = i) by lia.
    rewrite <- offset in found. rewrite is_carrier_after_entry in found.
    pose proof (carrier_declaration_after_prefix Z [e] (es ++ vis) _
      (previous (i - entry_size e) found)) as carried.
    cbn [app total] in carried. rewrite Nat.add_0_r, offset in carried. exact carried.
Qed.

Local Lemma carrier_declaration_after_pair Z vis es p :
  or (p = proj (core_at ((carrier :: es) ++ vis) Z))
     (exists r, p = field (maps [var 0] (core_at ((carrier :: es) ++ vis) Z)) r) ->
  (forall i, is_carrier es i = true -> carrier_declaration Z (es ++ vis) i) ->
  forall i, is_carrier (p :: carrier :: es) i = true ->
    carrier_declaration Z ((p :: carrier :: es) ++ vis) i.
Proof.
  intros pair previous i found.
  assert (width : entry_size p = 1).
  { destruct pair as [->|[r ->]]; reflexivity. }
  destruct i as [|[|i]].
  - destruct pair as [->|[r ->]]; discriminate found.
  - exists 0, (maps [var 0] (core_at ((carrier :: es) ++ vis) Z)). split; [reflexivity|].
    split.
    + destruct pair as [->|[r ->]]; reflexivity.
    + change (maps [var 1] (wk 1 (core_at ((carrier :: es) ++ vis) Z)) =
        maps [var 1] (core_at ((p :: carrier :: es) ++ vis) Z)).
      unfold core_at. cbn [app total]. now rewrite wk_add, width.
  - assert (old : is_carrier es i = true).
    {
      change (is_carrier (p :: carrier :: es) (1 + (entry_size carrier + i)) = true) in found.
      rewrite <- width in found. now rewrite !is_carrier_after_entry in found.
    }
    pose proof (carrier_declaration_after_prefix Z [p; carrier] (es ++ vis) i (previous i old)) as carried.
    cbn [app total] in carried. now rewrite width in carried.
Qed.

Theorem sliced_carrier_declaration hid Z vis es :
  sliced hid Z vis es ->
  forall i, is_carrier es i = true -> carrier_declaration Z (es ++ vis) i.
Proof.
  intros valid. induction valid.
  - discriminate.
  - apply carrier_declaration_after_pair; assumption.
  - apply carrier_declaration_after_noncarrier; [|assumption].
    intros ->. contradiction.
  - apply carrier_declaration_after_noncarrier; [discriminate|].
    apply carrier_declaration_after_noncarrier; [discriminate|assumption].
  - apply carrier_declaration_after_noncarrier; [discriminate|assumption].
  - apply carrier_declaration_after_noncarrier; [discriminate|].
    apply carrier_declaration_after_noncarrier; [discriminate|assumption].
  - apply carrier_declaration_after_noncarrier; [discriminate|assumption].
Qed.

Theorem sliced_carrier_has_projection hid Z vis es i :
  sliced hid Z vis es -> is_carrier es i = true ->
  exists q, lies_over hid Z (es ++ vis) (var i) q.
Proof.
  intros valid carrier.
  pose proof (is_carrier_inside _ _ carrier) as inside.
  destruct (sliced_carrier_declaration _ _ _ _ valid _ carrier) as (j & A & -> & lookup & declaration).
  exists (var j). apply lies_carrier with (A := A); [|exact lookup|exact declaration].
  now rewrite is_carrier_app_inside.
Qed.

Theorem aligned_cone_carrier_projection f hid Z vis es F i :
  PlacesAmbientSlice.slice_prefix_after f hid Z vis es ->
  is_carrier es i = true -> val_source F = var i ->
  exists projection,
    lies_over (place_hidden f hid) (PlacesAmbientSlice.slice_base f hid Z)
      (place_entries f vis hid es ++ place_visible f vis hid)
      (sub (place_entry_sub f vis hid es) (val_source F)) projection.
Proof.
  intros prefix carrier ->.
  rewrite place_entry_sub_var by now apply is_carrier_inside.
  apply sliced_carrier_has_projection; [exact prefix|].
  unfold place_entries. now rewrite is_carrier_substituted_entries.
Qed.
