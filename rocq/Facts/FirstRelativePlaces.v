(* Relative First placement under replacement of an unused outer prefix. *)
From Stdlib Require Import List Lia.
From CaTTExp.Kernel Require Import Places.
From CaTTExp.Facts Require Import ConeSubstitution MorphismSourceWeakening MorphismTelescopeFormation
  OrdinaryMorphismFormation PlacesAmbientSyntax RecordedMotivePlacement RecordedSignatureSyntax
  RenamingSyntax SourceMap SourceSubstitution Substitution.
Import ListNotations.

Local Definition padding_relocation a b i := var (b + (i - a)).

Local Lemma relocate_padded_variable n a b i :
  sub (up_sub n (padding_relocation a b)) (up_sub n (shift_variables a) i) =
  up_sub n (shift_variables b) i.
Proof.
  destruct (Nat.lt_ge_cases i n) as [inside|outside].
  - rewrite !up_sub_keeps by exact inside.
    change (up_sub n (padding_relocation a b) i = var i).
    now apply up_sub_keeps.
  - replace i with (n + (i - n)) at 1 2 by lia.
    rewrite !up_sub_shift. unfold shift_variables.
    change (up_sub n (padding_relocation a b) (n + (a + (i-n))) =
      var (n + (b + (i-n)))).
    rewrite up_sub_shift. unfold padding_relocation. cbn [wk ren tr_tm].
    f_equal. lia.
Qed.

Local Lemma relocate_padded_term n a b X :
  sub (up_sub n (padding_relocation a b)) (sub (up_sub n (shift_variables a)) X) =
  sub (up_sub n (shift_variables b)) X.
Proof. apply sub_tm_comp, relocate_padded_variable. Qed.

Local Lemma relocate_padded_entries a b es :
  substitute_entries (padding_relocation a b) (substitute_entries (shift_variables a) es) =
  substitute_entries (shift_variables b) es.
Proof.
  pose proof (sub_tm_comp (gen (Sg First es) 0) (shift_variables a) (padding_relocation a b)
    (shift_variables b) ltac:(intro i; unfold shift_variables, padding_relocation; cbn [sub tr_tm];
      f_equal; lia)) as action.
  cbn [sub tr_tm sub_sg tr_sg] in action. now injection action.
Qed.

Local Lemma relocate_padded_fixed n a b k X :
  over_ctx (n + a + k) (sub (up_sub n (shift_variables a)) X) ->
  over_ctx (n + b + k) (sub (up_sub n (shift_variables b)) X).
Proof.
  intros [Y fixed]. exists Y.
  rewrite <- (relocate_padded_term n a b), <- fixed, !wk_as_sub.
  symmetry. apply sub_tm_comp. intro i.
  change (up_sub n (padding_relocation a b) (n+a+k+i) = var (n+b+k+i)).
  replace (n+a+k+i) with (n + (a+k+i)) by lia.
  rewrite up_sub_shift. unfold padding_relocation. cbn [wk ren tr_tm]. f_equal. lia.
Qed.

Local Lemma substituted_entries_has_place f es i :
  is_place (substitute_entries f es) i <-> is_place es i.
Proof.
  unfold is_place. change (comp_index (entries (sub_sg f (Sg First es))) i <> None <-> comp_index es i <> None).
  now rewrite comp_index_substituted_signature.
Qed.

Local Lemma place_under_padding local dropped inserted earlier i :
  let n := total entry_size local in
  let a := total entry_size dropped in let b := total entry_size inserted in
  let old := substitute_entries (shift_variables a) local in
  let new := substitute_entries (shift_variables b) local in
  is_place (old ++ dropped ++ earlier) (up_ren n (Nat.add a) i) ->
  is_place (new ++ inserted ++ earlier) (up_ren n (Nat.add b) i).
Proof.
  intros n a b old new.
  assert (old_width : total entry_size old = n) by apply substitute_entries_size.
  assert (new_width : total entry_size new = n) by apply substitute_entries_size.
  destruct (Nat.lt_ge_cases i n) as [inside|outside].
  - rewrite !up_ren_below by exact inside.
    rewrite !is_place_before_suffix by lia. unfold old, new. now rewrite !substituted_entries_has_place.
  - assert (old_index : up_ren n (Nat.add a) i = total entry_size (old ++ dropped) + (i-n)).
    { replace i with (n + (i-n)) at 1 by lia. rewrite shift_lookup, total_entry_size_app, old_width.
      unfold a. lia. }
    assert (new_index : up_ren n (Nat.add b) i = total entry_size (new ++ inserted) + (i-n)).
    { replace i with (n + (i-n)) at 1 by lia. rewrite shift_lookup, total_entry_size_app, new_width.
      unfold b. lia. }
    now rewrite old_index, new_index, !app_assoc, !is_place_at_suffix.
Qed.

Local Lemma covariance_under_padding local dropped inserted earlier X :
  let n := total entry_size local in
  let a := total entry_size dropped in let b := total entry_size inserted in
  let old := substitute_entries (shift_variables a) local ++ dropped ++ earlier in
  let new := substitute_entries (shift_variables b) local ++ inserted ++ earlier in
  let Y := sub (up_sub n (shift_variables a)) X in
  (forall P i, Y = gen P i -> over_ctx (total entry_size old) Y) ->
  cov old [] None Y -> cov new [] None (sub (up_sub n (shift_variables b)) X).
Proof.
  intros n a b old new Y generated relative.
  assert (old_width : total entry_size old = n + a + total entry_size earlier).
  { unfold old. rewrite !total_entry_size_app, substitute_entries_size. unfold a, n. lia. }
  assert (new_width : total entry_size new = n + b + total entry_size earlier).
  { unfold new. rewrite !total_entry_size_app, substitute_entries_size. unfold b, n. lia. }
  assert (fixed_case : over_ctx (total entry_size old) Y ->
    cov new [] None (sub (up_sub n (shift_variables b)) X)).
  { rewrite old_width. intros ambient. apply cov_fixed, fixed_over.
    rewrite app_nil_r, new_width. exact (relocate_padded_fixed n a b _ X ambient). }
  assert (variable_case : forall i, Y = var i -> is_place old i ->
    cov new [] None (sub (up_sub n (shift_variables b)) X)).
  { intros i shape found. unfold Y in shape.
    destruct X as [j| | | | | | | | |]; try discriminate.
    change (up_sub n (fun x => var (a + x)) j = var i) in shape.
    rewrite up_sub_ren_as_sub in shape. injection shape as <-.
    change (cov new [] None (up_sub n (fun x => var (b + x)) j)).
    rewrite up_sub_ren_as_sub. apply cov_carrier.
    exact (place_under_padding local dropped inserted earlier j found). }
  remember Y as U eqn:shape in relative.
  inversion relative as [vis hid bz t fixed|vis hid bz i found|vis hid bz P i m _ _ _ _]; subst.
  - apply fixed_case. inversion fixed; subst; try contradiction. now rewrite app_nil_r in *.
  - apply (variable_case i); [now symmetry|exact found].
  - apply fixed_case. apply (generated P i); now symmetry.
Qed.

(* An ordinary nested First signature can have fields of any dimension.
   A generated base input of one of those fields is allowed when fixed
   over the whole relative context; variable sources can be relative. *)
Fixpoint relative_first_fields (vis es : list entry) : Prop :=
  match es with
  | [] => True
  | carrier :: rest => relative_first_fields vis rest
  | field A _ :: rest =>
      (forall P i, In (gen P i) (fst (base_type A)) ->
        over_ctx (total entry_size (rest ++ vis)) (gen P i)) /\
      relative_first_fields vis rest
  | _ => False
  end.

Local Lemma relocated_field_records f es A R :
  of_maps A -> Forall2 (recorded es) (fst (base_type A)) R ->
  Forall2 (recorded (substitute_entries f es))
    (fst (base_type (sub_ty (up_sub (total entry_size es) f) A))) R.
Proof.
  intros based records. rewrite base_type_substitution by exact based.
  cbn [fst]. unfold sub_args. induction records; cbn [map]; constructor; auto using recorded_substituted_entries.
Qed.

Local Lemma first_field_after_padding dropped inserted earlier es A R :
  let a := total entry_size dropped in let b := total entry_size inserted in
  let f := padding_relocation a b in
  let k := total entry_size es in
  let old := substitute_entries (shift_variables a) es in
  let new := substitute_entries (shift_variables b) es in
  let A0 := sub_ty (up_sub k (shift_variables a)) A in
  let A1 := sub_ty (up_sub k (shift_variables b)) A in
  (forall P i, In (gen P i) (fst (base_type A0)) ->
    over_ctx (total entry_size (old ++ dropped ++ earlier)) (gen P i)) ->
  entry_ok FirstOnly (dropped ++ earlier) [] None old (field A0 R) ->
  entry_ok FirstOnly (inserted ++ earlier) [] None new (field A1 R).
Proof.
  intros a b f k old new A0 A1 generated placed.
  assert (old_width : total entry_size old = k) by apply substitute_entries_size.
  assert (image_entries : substitute_entries f old = new) by apply relocate_padded_entries.
  assert (image_type : sub_ty (up_sub (total entry_size old) f) A0 = A1).
  { rewrite old_width. unfold A0, A1, f. apply sub_ty_comp, relocate_padded_variable. }
  inversion placed as [| | |? ? ? ? ? ? ? closed_old based0 records between0 el_condition| | | | | | |]; subst.
  assert (based : of_maps A).
  { unfold A0 in based0. now apply of_maps_substitution in based0. }
  apply ok_field.
  - rewrite <- image_entries. now apply closed_substituted_entries.
  - unfold A1. now apply of_maps_substitution.
  - rewrite <- image_entries, <- image_type. now apply relocated_field_records.
  - inversion between0 as [|? ? ? ? ? ? i _ inputs carrier|]; subst; try discriminate.
    assert (target0 : snd (base_type A0) = var i) by congruence.
    assert (target1 : snd (base_type A1) = var i).
    { rewrite <- image_type, base_type_substitution by exact based0. cbn [snd].
      rewrite target0. change (up_sub (total entry_size old) f i = var i).
      rewrite up_sub_keeps by now apply carrier_at_inside. reflexivity. }
    rewrite target1. apply between_first; [reflexivity| |].
    + unfold A0 in inputs, generated. unfold A1.
      rewrite (base_type_substitution (up_sub k (shift_variables a)) _ based) in inputs, generated.
      rewrite (base_type_substitution (up_sub k (shift_variables b)) _ based).
      cbn [fst] in *. unfold sub_args in *.
      apply Forall_map.
      apply Forall_forall. intros X member.
      eapply (covariance_under_padding es dropped inserted earlier X).
      * intros P j shape. rewrite shape. apply generated. rewrite <- shape.
        now apply in_map.
      * apply (Logic.proj1 (Forall_forall _ _) inputs). now apply in_map.
    + rewrite <- image_entries. now apply carrier_at_substituted_entries.
  - rewrite <- image_entries, <- image_type, target_el_of_substituted_entries.
    intros has. destruct (el_condition has) as [shape width]. split.
    + now rewrite star_type_substitution.
    + rewrite base_type_substitution by exact based0. cbn [fst]. unfold sub_args.
      now rewrite length_map.
Qed.

Local Lemma first_entries_after_padding dropped inserted earlier es :
  let a := total entry_size dropped in let b := total entry_size inserted in
  let old := substitute_entries (shift_variables a) es in
  let new := substitute_entries (shift_variables b) es in
  relative_first_fields (dropped ++ earlier) old ->
  all_entries FirstOnly (dropped ++ earlier) [] None old ->
  all_entries FirstOnly (inserted ++ earlier) [] None new.
Proof.
  induction es as [|e es IH]; cbn zeta; intros shape placed; [constructor|].
  rewrite !substitute_entries_cons in *.
  destruct e; cbn [sub_entry tr_entry relative_first_fields] in shape, placed |- *; try contradiction.
  - inversion placed as [|? ? ? ? ? ? earlier_placed head]; subst.
    apply more_entries; [now apply IH|].
    inversion head as [? ? ? ? ? closed_old| | | | | | | | | |]; subst.
    apply ok_carrier, closed_substituted_entries.
    now apply closed_substituted_entries in closed_old.
  - inversion placed as [|? ? ? ? ? ? earlier_placed head]; subst.
    destruct shape as [fixed_inputs rest].
    apply more_entries; [now apply IH|].
    exact (first_field_after_padding dropped inserted earlier es A r fixed_inputs head).
Qed.

Theorem relative_first_placement_after_padding dropped inserted earlier P :
  let a := total entry_size dropped in let b := total entry_size inserted in
  relative_first_fields (dropped ++ earlier) (entries (wk_sg a P)) ->
  placed FirstOnly (dropped ++ earlier) [] None (wk_sg a P) ->
  placed FirstOnly (inserted ++ earlier) [] None (wk_sg b P).
Proof.
  destruct P as [d es]. cbn zeta.
  rewrite !ConeSubstitution.wk_sg_as_sub. intros shape position. inversion position as [? ? ? ? ? entries_ok full closed_old]; subst.
  change (relative_first_fields (dropped ++ earlier)
    (substitute_entries (shift_variables (total entry_size dropped)) es)) in shape.
  apply placed_sg.
  - exact (first_entries_after_padding dropped inserted earlier es shape entries_ok).
  - apply full_entries_substitution. now apply full_entries_substitution in full.
  - apply closed_substituted_entries. now apply closed_substituted_entries in closed_old.
Qed.

Local Lemma carrier_after_padding a b P i :
  carrier_at (entries (wk_sg a P)) i -> carrier_at (entries (wk_sg b P)) i.
Proof.
  destruct P as [d es]. rewrite !ConeSubstitution.wk_sg_as_sub.
  change (carrier_at (substitute_entries (shift_variables a) es) i ->
    carrier_at (substitute_entries (shift_variables b) es) i).
  intro old. rewrite <- relocate_padded_entries with (a := a).
  now apply carrier_at_substituted_entries.
Qed.

Theorem relative_first_generator_after_padding dropped inserted earlier P i :
  dir_of P = First ->
  let a := total entry_size dropped in let b := total entry_size inserted in
  relative_first_fields (dropped ++ earlier) (entries (wk_sg a P)) ->
  cov (dropped ++ earlier) [] None (gen (wk_sg a P) i) ->
  cov (inserted ++ earlier) [] None (gen (wk_sg b P) i).
Proof.
  intros first a b shape relative.
  assert (sizes : sg_size (wk_sg a P) = sg_size (wk_sg b P)).
  { destruct P. unfold sg_size. now rewrite !MorphismSourceWeakening.weakened_signature_size. }
  assert (direction : forall n, dir_of (wk_sg n P) = First) by now destruct P.
  inversion relative as [vis hid bz X fixed| |vis hid bz W j m carrier bound mode placement]; subst.
  - inversion fixed as [? ? ? ? [V ambient]| |]; subst; try contradiction.
    rewrite app_nil_r, total_entry_size_app in ambient. fold a in ambient.
    change (wk (a + total entry_size earlier) V = wk a (gen P i)) in ambient.
    rewrite <- wk_add in ambient. apply (f_equal (unwk a)) in ambient.
    rewrite !unwk_wk in ambient.
    apply cov_fixed, fixed_over. rewrite app_nil_r, total_entry_size_app. fold b.
    exists V. rewrite <- wk_add, ambient. reflexivity.
  - apply cov_form with (m := FirstOnly).
    + rewrite <- sizes. now apply carrier_after_padding with (a := a).
    + now rewrite <- sizes.
    + now rewrite direction.
    + apply (relative_first_placement_after_padding dropped inserted earlier P); [exact shape|].
      now rewrite direction in placement.
Qed.

Theorem recorded_relative_first_generator es r P i :
  dir_of P = First -> relative_first_fields es (entries P) ->
  cov es [] None (gen P i) -> recorded es (gen P i) (Some r) ->
  recorded_motive_target es r (gen P i).
Proof.
  intros direction shape covariance [_ [X weakened]].
  set (later := source_later es r).
  set (earlier := source_earlier es r).
  set (a := total entry_size later).
  set (m := total mor_size earlier).
  change (wk a X = gen P i) in weakened.
  destruct X as [| | | | | |Q j| | |]; try discriminate.
  change (gen (wk_sg a Q) j = gen P i) in weakened. injection weakened as <- <-.
  change (cov (dummies m ++ earlier) [] None (wk m (unwk a (wk a (gen Q j))))).
  rewrite unwk_wk.
  change (cov (dummies m ++ earlier) [] None (gen (wk_sg m Q) j)).
  assert (whole : later ++ earlier = es) by apply firstn_skipn.
  pose proof (relative_first_generator_after_padding later (dummies m) earlier Q j) as move.
  cbv zeta in move. rewrite whole, morphism_dummies_width in move.
  assert (first_Q : dir_of Q = First) by (destruct Q; exact direction).
  exact (move first_Q shape covariance).
Qed.
