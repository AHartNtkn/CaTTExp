(* Relative First placement under replacement of an unused outer prefix. *)
From Stdlib Require Import List Lia.
From CaTTExp.Kernel Require Import Places.
From CaTTExp.Facts Require Import ConeSubstitution MorphismSourceWeakening MorphismTelescopeFormation
  OrdinaryMorphismFormation PlacesAmbientFrame PlacesAmbientPlacement PlacesAmbientSyntax
  RecordedMotivePlacement RecordedSignatureSyntax
  RenamingSyntax SourceMap SourceSubstitution StructureSourceSubstitution Substitution.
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

Local Lemma relocate_padded_entries n a b es :
  substitute_entries (up_sub n (padding_relocation a b))
    (substitute_entries (up_sub n (shift_variables a)) es) =
  substitute_entries (up_sub n (shift_variables b)) es.
Proof.
  pose proof (sub_tm_comp (gen (Sg First es) 0)
    (up_sub n (shift_variables a)) (up_sub n (padding_relocation a b))
    (up_sub n (shift_variables b)) (relocate_padded_variable n a b)) as action.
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

(* The shape restriction is recursive in generated inputs. The kernel
   placement derivation still supplies the actual covariance and records. *)
Inductive relative_first_input : list entry -> tm -> Prop :=
| relative_first_fixed vis X :
    over_ctx (total entry_size vis) X -> relative_first_input vis X
| relative_first_variable vis i : relative_first_input vis (var i)
| relative_first_generated vis es i :
    relative_first_fields vis es -> relative_first_input vis (gen (Sg First es) i)
with relative_first_fields : list entry -> list entry -> Prop :=
| relative_first_empty vis : relative_first_fields vis []
| relative_first_carrier vis es :
    relative_first_fields vis es -> relative_first_fields vis (carrier :: es)
| relative_first_field vis es A R :
    relative_first_fields vis es -> Forall (relative_first_input (es ++ vis)) (fst (base_type A)) ->
    relative_first_fields vis (field A R :: es).

Local Lemma relative_first_fields_tail vis e es :
  relative_first_fields vis (e :: es) -> relative_first_fields vis es.
Proof. inversion 1; assumption. Qed.

Local Lemma relative_first_field_inputs vis es A R :
  relative_first_fields vis (field A R :: es) ->
  Forall (relative_first_input (es ++ vis)) (fst (base_type A)).
Proof. inversion 1; assumption. Qed.

Local Definition padded_view pad earlier locals :=
  substitute_entries (shift_variables (total entry_size pad)) locals ++ pad ++ earlier.
Local Definition padded_sub pad locals :=
  up_sub (total entry_size locals) (shift_variables (total entry_size pad)).
Local Definition padded_entries pad locals es :=
  substitute_entries (padded_sub pad locals) es.

Local Lemma padded_sub_app pad locals es i :
  padded_sub pad (es ++ locals) i =
  up_sub (total entry_size es) (padded_sub pad locals) i.
Proof. unfold padded_sub. rewrite total_entry_size_app. symmetry. apply up_sub_nested. Qed.

Local Lemma padded_entries_cons pad locals e es :
  padded_entries pad locals (e :: es) =
  sub_entry (padded_sub pad (es ++ locals)) e :: padded_entries pad locals es.
Proof.
  unfold padded_entries. rewrite substitute_entries_cons. f_equal.
  apply sub_entry_ext. intro i. symmetry. apply padded_sub_app.
Qed.

Local Lemma padded_view_app pad earlier locals es :
  padded_entries pad locals es ++ padded_view pad earlier locals =
  padded_view pad earlier (es ++ locals).
Proof.
  unfold padded_view, padded_entries, padded_sub.
  rewrite substitute_entries_app, <- app_assoc. reflexivity.
Qed.

Local Lemma padded_entries_width pad locals es :
  total entry_size (padded_entries pad locals es) = total entry_size es.
Proof. apply substitute_entries_size. Qed.

Local Lemma padded_view_width pad earlier locals :
  total entry_size (padded_view pad earlier locals) =
  total entry_size locals + total entry_size pad + total entry_size earlier.
Proof.
  unfold padded_view. rewrite !total_entry_size_app, substitute_entries_size. lia.
Qed.

Local Lemma relocated_field_records f es A R :
  of_maps A -> Forall2 (recorded es) (fst (base_type A)) R ->
  Forall2 (recorded (substitute_entries f es))
    (fst (base_type (sub_ty (up_sub (total entry_size es) f) A))) R.
Proof.
  intros based records. rewrite base_type_substitution by exact based.
  cbn [fst]. unfold sub_args. induction records; cbn [map]; constructor; auto using recorded_substituted_entries.
Qed.

Section RelativeMove.
Context (dropped inserted earlier : list entry).

Local Abbreviation old_view := (padded_view dropped earlier).
Local Abbreviation new_view := (padded_view inserted earlier).
Local Abbreviation old_entries := (padded_entries dropped).
Local Abbreviation new_entries := (padded_entries inserted).
Local Abbreviation old_sub := (padded_sub dropped).
Local Abbreviation new_sub := (padded_sub inserted).
Local Definition move_past locals :=
  up_sub (total entry_size locals)
    (padding_relocation (total entry_size dropped) (total entry_size inserted)).

Local Lemma move_old_entries locals es :
  substitute_entries (move_past locals) (old_entries locals es) = new_entries locals es.
Proof. apply relocate_padded_entries. Qed.

Local Lemma move_old_type locals es A :
  sub_ty (up_sub (total entry_size (old_entries locals es)) (move_past locals))
    (sub_ty (old_sub (es ++ locals)) A) = sub_ty (new_sub (es ++ locals)) A.
Proof.
  rewrite padded_entries_width. apply sub_ty_comp. intro i.
  assert (nested : forall j, up_sub (total entry_size es) (move_past locals) j = move_past (es ++ locals) j).
  { intro j. unfold move_past. rewrite total_entry_size_app. apply up_sub_nested. }
  rewrite (SourceSubstitution.sub_agree _ _ _ nested). apply relocate_padded_variable.
Qed.

Local Lemma move_old_term locals X :
  sub (move_past locals) (sub (old_sub locals) X) = sub (new_sub locals) X.
Proof. apply relocate_padded_term. Qed.

Local Lemma move_fixed_input locals X bz :
  over_ctx (total entry_size (old_view locals)) (sub (old_sub locals) X) ->
  cov (new_view locals) [] bz (sub (new_sub locals) X).
Proof.
  intro fixed. apply cov_fixed, fixed_over. rewrite app_nil_r.
  rewrite padded_view_width in *.
  exact (relocate_padded_fixed (total entry_size locals) (total entry_size dropped)
    (total entry_size inserted) (total entry_size earlier) X fixed).
Qed.

Local Lemma move_place_input locals X i bz :
  var i = sub (old_sub locals) X -> is_place (old_view locals) i ->
  cov (new_view locals) [] bz (sub (new_sub locals) X).
Proof.
  intros same at_place.
  destruct X as [j| | | | | | | | |]; try discriminate.
  unfold padded_sub, shift_variables in same |- *. cbn [sub tr_tm] in same |- *.
  rewrite up_sub_ren_as_sub in same |- *. injection same as ->.
  apply cov_carrier. exact (place_under_padding locals dropped inserted earlier j at_place).
Qed.

(* Replacing visible padding leaves the base in the ambient context. *)
Local Definition move_cov (vis hid : list entry) (bz : option tm) t := forall locals X,
  hid = [] -> vis = old_view locals -> t = sub (old_sub locals) X ->
  relative_first_input vis t -> cov (new_view locals) [] bz (sub (new_sub locals) X).

Local Definition move_placed m (vis hid : list entry) (bz : option tm) P := forall locals Q,
  m = FirstOnly -> hid = [] -> vis = old_view locals -> P = sub_sg (old_sub locals) Q ->
  relative_first_fields vis (entries P) ->
  placed FirstOnly (new_view locals) [] bz (sub_sg (new_sub locals) Q).

Local Definition move_entries m (vis hid : list entry) (bz : option tm) es := forall locals qs,
  m = FirstOnly -> hid = [] -> vis = old_view locals -> es = old_entries locals qs ->
  relative_first_fields vis es -> all_entries FirstOnly (new_view locals) [] bz (new_entries locals qs).

Local Definition move_entry m (vis hid : list entry) (bz : option tm) es e := forall locals qs q,
  m = FirstOnly -> hid = [] -> vis = old_view locals ->
  es = old_entries locals qs -> e = sub_entry (old_sub (qs ++ locals)) q ->
  relative_first_fields vis (e :: es) ->
  entry_ok FirstOnly (new_view locals) [] bz (new_entries locals qs) (sub_entry (new_sub (qs ++ locals)) q).

Local Definition move_between m (vis hid : list entry) (bz : option tm) es Xs Z := forall locals qs Us W,
  m = FirstOnly -> hid = [] -> vis = old_view locals -> es = old_entries locals qs ->
  Xs = sub_args (old_sub (qs ++ locals)) Us -> Z = sub (old_sub (qs ++ locals)) W ->
  Forall (relative_first_input (es ++ vis)) Xs ->
  between FirstOnly (new_view locals) [] bz (new_entries locals qs)
    (sub_args (new_sub (qs ++ locals)) Us) (sub (new_sub (qs ++ locals)) W).

Local Lemma other_entry_cannot_move m vis hid bz es e :
  (match e with carrier | field _ _ => False | _ => True end) -> move_entry m vis hid bz es e.
Proof.
  intros other locals qs q _ _ _ _ _ shape.
  destruct e; try contradiction; inversion shape.
Qed.

Local Lemma forall_transport_member (A : Type) (P Q : A -> Prop) xs (ps : Forall P xs) :
  Forall_all A P (fun x _ => Q x) xs ps -> forall x, In x xs -> Q x.
Proof.
  induction 1 as [|x xs px qx pts all IH]; intros y member; [contradiction|].
  destruct member as [->|member]; [exact qx|now apply IH].
Qed.

Local Lemma relative_first_generator_shape vis P i :
  relative_first_input vis (gen P i) ->
  over_ctx (total entry_size vis) (gen P i) \/
  (dir_of P = First /\ relative_first_fields vis (entries P)).
Proof. inversion 1; subst; auto. Qed.

Local Theorem recursive_relative_first_transport :
  (forall vis hid bz X, cov vis hid bz X -> move_cov vis hid bz X) /\
  (forall m vis hid bz P, placed m vis hid bz P -> move_placed m vis hid bz P) /\
  (forall m vis hid bz es, all_entries m vis hid bz es -> move_entries m vis hid bz es) /\
  (forall m vis hid bz es e, entry_ok m vis hid bz es e -> move_entry m vis hid bz es e) /\
  (forall m vis hid bz es Xs Z, between m vis hid bz es Xs Z -> move_between m vis hid bz es Xs Z).
Proof.
  assert (transport :
    (forall vis hid bz X, cov vis hid bz X -> move_cov vis hid bz X) /\
    (forall vis hid bz X, fixed vis hid bz X -> True) /\
    (forall m vis hid bz P, placed m vis hid bz P -> move_placed m vis hid bz P) /\
    (forall m vis hid bz es, all_entries m vis hid bz es -> move_entries m vis hid bz es) /\
    (forall m vis hid bz es e, entry_ok m vis hid bz es e -> move_entry m vis hid bz es e) /\
    (forall m vis hid bz es Xs Z, between m vis hid bz es Xs Z -> move_between m vis hid bz es Xs Z) /\
    (forall vis hid bz es X, from_carrier vis hid bz es X -> True) /\
    (forall vis hid bz N P n, fixed_map vis hid bz N P n -> True) /\
    (forall vis hid bz w, star_term vis hid bz w -> True) /\
    (forall vis hid bz N F, family_ok vis hid bz N F -> True) /\
    (forall hid Z vis X q, lies_over hid Z vis X q -> True) /\
    (forall hid Z vis Xs q, list_over hid Z vis Xs q -> True) /\
    (forall hid Z vis es, sliced hid Z vis es -> True) /\
    (forall hid Z N E p, slice_value_origin hid Z N E p -> True)).
  { apply (ambient_placement_ind move_cov (fun _ _ _ _ => True)
      move_placed move_entries move_entry move_between
      (fun _ _ _ _ _ => True) (fun _ _ _ _ _ _ => True)
      (fun _ _ _ _ => True) (fun _ _ _ _ _ => True)
      (fun _ _ _ _ _ => True) (fun _ _ _ _ _ => True) (fun _ _ _ _ => True) (fun _ _ _ _ _ => True)).
    all: try solve [intros; exact I].
    all: try solve [
      repeat (lazymatch goal with |- move_entry _ _ _ _ _ _ => fail | |- forall _, _ => intro end);
      now apply other_entry_cannot_move].
    - intros vis hid bz X fixed _ locals Y -> -> same _.
      apply move_fixed_input.
      rewrite <- same. inversion fixed; subst.
      + now rewrite app_nil_r in *.
      + now exists (val_total w).
      + now exists (core Z).
    - intros vis hid bz i found locals X -> -> same _.
      exact (move_place_input locals X i bz same found).
    - intros vis hid bz b P i m carrier bound direction based placement IH locals X
        -> -> same shape.
      destruct X as [k| | | | | |Q j| | |]; try discriminate same.
      { change (gen P i = up_sub (total entry_size locals)
          (fun n => var (total entry_size dropped + n)) k) in same.
        rewrite up_sub_ren_as_sub in same. discriminate. }
      change (gen P i = gen (sub_sg (old_sub locals) Q) j) in same.
      injection same as equal_P equal_i. subst P. subst i.
      destruct (relative_first_generator_shape _ _ _ shape) as [fixed|[first nested]].
      + exact (move_fixed_input locals (gen Q j) bz fixed).
      + change (cov (new_view locals) [] bz (gen (sub_sg (new_sub locals) Q) j)).
        apply cov_form with (m := FirstOnly) (b := b).
        * rewrite substituted_signature_entry_size, substitute_entries_direction.
          change (carrier_at (new_entries locals (entries Q)) (sg_size Q - 1 - j)).
          rewrite <- move_old_entries. apply carrier_at_substituted_entries.
          change (carrier_at (substitute_entries (old_sub locals) (entries Q)) (sg_size Q - 1 - j)).
          rewrite <- (substitute_entries_direction (old_sub locals) Q).
          now rewrite <- (substituted_signature_entry_size (old_sub locals) Q).
        * now rewrite substituted_signature_entry_size in bound |- *.
        * destruct Q as [d es]. change (d = First) in first. now subst d.
        * exact based.
        * apply (IH locals Q); try reflexivity.
          -- now rewrite first in direction.
          -- exact nested.
    - intros m vis hid bz P entered IH full closed locals Q -> -> -> -> shape.
      apply placed_sg; rewrite substitute_entries_direction.
      + apply (IH locals (entries Q)); try reflexivity.
        * apply substitute_entries_direction.
        * exact shape.
      + rewrite substitute_entries_direction in full.
        apply full_entries_substitution. now apply full_entries_substitution in full.
      + rewrite substitute_entries_direction in closed.
        apply closed_substituted_entries. now apply closed_substituted_entries in closed.
    - intros m vis hid bz locals qs -> -> -> same _.
      destruct qs as [|q qs]; [constructor|]. now rewrite padded_entries_cons in same.
    - intros m vis hid bz e es entries IH head headIH locals [|q qs] -> -> -> same shape;
        [discriminate|].
      rewrite padded_entries_cons in same. injection same as head_shape tail_shape.
      rewrite padded_entries_cons. apply more_entries.
      + apply (IH locals qs); try reflexivity; [exact tail_shape|].
        exact (relative_first_fields_tail _ _ _ shape).
      + now apply (headIH locals qs q).
    - intros m vis hid bz es closed locals qs q -> -> -> -> same _.
      destruct q; try discriminate. apply ok_carrier.
      rewrite <- move_old_entries. now apply closed_substituted_entries.
    - intros m vis hid bz es A R closed maps records sides IH target locals qs q
        -> -> -> -> same shape.
      destruct q as [| | |B rs| | | | | | |]; try discriminate.
      cbn [sub_entry tr_entry] in same |- *. injection same as -> ->.
      assert (based : of_maps B) by now apply of_maps_substitution in maps.
      apply ok_field.
      + rewrite <- move_old_entries. now apply closed_substituted_entries.
      + now apply of_maps_substitution.
      + rewrite <- move_old_entries, <- move_old_type. now apply relocated_field_records.
      + rewrite base_type_substitution by exact based. cbn [fst snd].
        apply (IH locals qs (fst (base_type B)) (snd (base_type B))); try reflexivity.
        * now rewrite base_type_substitution.
        * now rewrite base_type_substitution.
        * exact (relative_first_field_inputs _ _ _ _ shape).
      + rewrite <- move_old_entries, <- move_old_type, target_el_of_substituted_entries.
        rewrite star_type_substitution, base_type_substitution by exact maps.
        cbn [fst]. unfold sub_args. now rewrite length_map.
    - intros m vis hid bz es Xs Z mode inputs inputIH target targetIH not_total
        locals qs Us W first. congruence.
    - intros m vis hid bz es Xs i mode inputs inputIH carrier locals qs Us W
        -> -> -> -> mapped same shapes.
      assert (target : sub (new_sub (qs ++ locals)) W = var i).
      { rewrite <- move_old_term, <- same. change (move_past (qs ++ locals) i = var i).
        apply up_sub_keeps. apply carrier_at_inside in carrier.
        rewrite padded_entries_width in carrier. rewrite total_entry_size_app. lia. }
      rewrite target. apply between_first; [reflexivity| |].
      + unfold sub_args in mapped |- *. apply Forall_map, Forall_forall.
        intros X member.
        assert (in_old : In (sub (old_sub (qs ++ locals)) X) Xs) by (rewrite mapped; now apply in_map).
        pose proof (forall_transport_member _ _ _ _ inputs inputIH _ in_old) as move.
        rewrite padded_view_app. apply (move (qs ++ locals) X); try reflexivity.
        * apply padded_view_app.
        * exact (Logic.proj1 (Forall_forall _ _) shapes _ in_old).
      + rewrite <- move_old_entries. now apply carrier_at_substituted_entries.
    - intros m vis hid bz es Xs X Xs' Z mode left leftIH center centerIH right rightIH target targetIH
        not_total locals qs Us W first. congruence. }
  destruct transport as (objects & _ & signatures & lists & fields & boundaries & _).
  now repeat first [assumption|split].
Qed.
End RelativeMove.

Local Lemma padded_empty_term pad X :
  sub (padded_sub pad []) X = wk (total entry_size pad) X.
Proof.
  rewrite wk_as_sub. apply SourceSubstitution.sub_agree.
  intro i. unfold padded_sub. cbn [total].
  exact (SignatureContextSubstitution.up_sub_zero _ i).
Qed.

Local Lemma padded_empty_signature pad P :
  sub_sg (padded_sub pad []) P = wk_sg (total entry_size pad) P.
Proof.
  pose proof (padded_empty_term pad (gen P 0)) as image. now injection image.
Qed.

Theorem relative_first_placement_after_padding dropped inserted earlier P :
  let a := total entry_size dropped in let b := total entry_size inserted in
  relative_first_fields (dropped ++ earlier) (entries (wk_sg a P)) ->
  placed FirstOnly (dropped ++ earlier) [] None (wk_sg a P) ->
  placed FirstOnly (inserted ++ earlier) [] None (wk_sg b P).
Proof.
  intros a b shape placement.
  destruct (recursive_relative_first_transport dropped inserted earlier) as (_ & place & _).
  pose proof (place _ _ _ _ _ placement [] P eq_refl eq_refl eq_refl
    (eq_sym (padded_empty_signature dropped P))) as moved.
  rewrite padded_empty_signature in moved. exact (moved shape).
Qed.

Theorem relative_first_generator_after_padding dropped inserted earlier P i :
  dir_of P = First ->
  let a := total entry_size dropped in let b := total entry_size inserted in
  relative_first_fields (dropped ++ earlier) (entries (wk_sg a P)) ->
  cov (dropped ++ earlier) [] None (gen (wk_sg a P) i) ->
  cov (inserted ++ earlier) [] None (gen (wk_sg b P) i).
Proof.
  intros first a b shape relative.
  destruct P as [d es]. change (d = First) in first. subst d.
  assert (supported : relative_first_input (dropped ++ earlier) (gen (wk_sg a (Sg First es)) i)).
  { exact (relative_first_generated _ _ i shape). }
  pose proof (Logic.proj1 (recursive_relative_first_transport dropped inserted earlier)) as move.
  pose proof (move _ _ _ _ relative [] (gen (Sg First es) i)
    eq_refl eq_refl
    (eq_sym (padded_empty_term dropped (gen (Sg First es) i))) supported) as moved.
  rewrite padded_empty_term in moved. exact moved.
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
