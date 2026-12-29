(* A carrier-dependent comma cannot use the raw structure projection
   witness. Its ordinary or star comma projection is checked separately. *)
From CaTTExp.Kernel Require Import Places.
From CaTTExp.Facts Require Import PlacesAmbientSyntax SourceSubstitution.

Local Lemma protected_variable_not_fixed vis hid i :
  i < total entry_size (vis ++ hid) -> ~ fixed_in vis hid (var i).
Proof.
  intros inside [t same].
  destruct t; try discriminate.
  change (var (total entry_size (vis ++ hid) + n) = var i) in same.
  injection same. lia.
Qed.

Local Lemma sliced_map_above_field_fixed hid Z vis es Xs T r A r' :
  sliced hid Z vis (field (maps Xs T) r :: field A r' :: es) ->
  fixed_in ((field A r' :: es) ++ vis) hid T.
Proof.
  intro valid. inversion valid; subst; try contradiction.
  match goal with
  | base : base_type (maps _ _) = (_, _) |- _ => injection base as <- <-; assumption
  end.
Qed.

Local Lemma sliced_To_above_field_tail hid Z vis es k A t u r B s :
  sliced hid Z vis (field (cell To k A t u) r :: field B s :: es) ->
  sliced hid Z vis (field B s :: es).
Proof.
  intro valid. inversion valid; subst; try contradiction; assumption.
Qed.

Local Lemma sliced_cone_tail hid Z vis es k F G r bs :
  sliced hid Z vis (star_cell k F G r bs :: es) -> sliced hid Z vis es.
Proof.
  intro valid. inversion valid; subst; try contradiction; try assumption.
  match goal with projection : or (star_cell _ _ _ _ _ = proj _) _ |- _ =>
    destruct projection as [absurd|[record absurd]]; discriminate absurd
  end.
Qed.

Local Lemma sliced_second_carrier_leg_impossible hid Z vis i Xs r A r' :
  i < total entry_size vis ->
  ~ sliced hid Z vis [field (maps Xs (var (2 + i))) r; field A r'; carrier].
Proof.
  intros inside valid.
  pose proof (sliced_map_above_field_fixed _ _ _ _ _ _ _ _ _ valid) as fixed.
  apply (protected_variable_not_fixed ((field A r' :: [carrier]) ++ vis) hid (2 + i)); [|exact fixed].
  rewrite total_entry_size_app. cbn [total app entry_size]. lia.
Qed.

Local Lemma comma_entries_true g N X P n x :
  exists A t u r r' r'',
  entries (comma_ob_sg true g N X P n x) =
  [field (cell To g A t u) r; field (maps [var 1] (wk 2 N)) r'; field (maps [var 0] (wk 1 X)) r''; carrier].
Proof. repeat eexists. Qed.

Local Lemma comma_entries_false g N X P n x :
  exists A t u r r' r'',
  entries (comma_ob_sg false g N X P n x) =
  [field (cell To g A t u) r; field (maps [var 1] (wk 2 X)) r'; field (maps [var 0] (wk 1 N)) r''; carrier].
Proof. repeat eexists. Qed.

Theorem ordinary_carrier_comma_not_sliced_structure hid Z vis flip g N i P n x :
  i < total entry_size vis ->
  over_core (wk (total entry_size vis) Z) (entries (comma_ob_sg flip g N (var i) P n x)) ->
  ~ sliced hid Z vis (entries (comma_ob_sg flip g N (var i) P n x)).
Proof.
  intro inside. destruct flip.
  - destruct (comma_entries_true g N (var i) P n x) as (A & t & u & r & r' & r'' & entries).
    rewrite entries. intro over. discriminate over.
  - destruct (comma_entries_false g N (var i) P n x) as (A & t & u & r & r' & r'' & entries).
    rewrite entries. intros _ slice.
    apply sliced_To_above_field_tail in slice.
    exact (sliced_second_carrier_leg_impossible hid Z vis i _ _ _ _ inside slice).
Qed.

Theorem star_carrier_comma_not_sliced_structure hid Z vis flip N i F x M G r :
  i < total entry_size vis ->
  over_core (wk (total entry_size vis) Z) (entries (star_comma_sg flip N (var i) F x M G r)) ->
  ~ sliced hid Z vis (entries (star_comma_sg flip N (var i) F x M G r)).
Proof.
  intro inside. destruct flip.
  - intro over. discriminate over.
  - intros _ slice.
    apply sliced_cone_tail in slice.
    exact (sliced_second_carrier_leg_impossible hid Z vis i _ _ _ _ inside slice).
Qed.
