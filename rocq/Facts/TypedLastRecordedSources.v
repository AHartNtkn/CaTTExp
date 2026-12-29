(* Recorded sources of formed, baseless Last signatures. *)
From Stdlib Require Import List Lia.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import AmbientOperationFormation LastCommaCovariance NaturalityAmbient
  PlacesAmbientComma PlacesAmbientOrdinaryComma PlacesAmbientPlacement PlacesAmbientSyntax RecordedMotivePlacement
  RecordedSignatureSyntax RenamingSyntax SignatureProjectionTyping SliceProjectionSteps
  SourceSubstitution Substitution TypedSliceProjectionSources.
Import ListNotations.

Local Definition recorded_visible es r :=
  dummies (total mor_size (source_earlier es r)) ++ source_earlier es r.

Local Definition record_relocation es r i :=
  var (total mor_size (source_earlier es r) + (i - total entry_size (source_later es r))).

Local Lemma recorded_motive_relocated es r S :
  recorded_motive_target es r S <->
  cov (recorded_visible es r) [] None (sub (record_relocation es r) S).
Proof.
  unfold recorded_motive_target, source_at_record, recorded_visible, record_relocation.
  cbv zeta. unfold wk, unwk.
  rewrite (ren_ren
    (fun i => i - total entry_size (source_later es r))
    (Nat.add (total mor_size (source_earlier es r)))
    (fun i => total mor_size (source_earlier es r) + (i - total entry_size (source_later es r)))
    ltac:(reflexivity)).
  now rewrite ren_tm_as_sub.
Qed.

Local Lemma recorded_retained_carrier es r i :
  total entry_size (source_later es r) <= i -> carrier_at es i ->
  carrier_at (recorded_visible es r)
    (total mor_size (source_earlier es r) + (i - total entry_size (source_later es r))).
Proof.
  intros lower bound.
  set (later := source_later es r). set (earlier := source_earlier es r).
  set (a := total entry_size later). set (m := total mor_size earlier).
  fold later a in lower.
  assert (dummy_width : total entry_size (dummies m) = m).
  { pose proof (NaturalityAmbient.dummies_entry_size m []) as size.
    now rewrite app_nil_r, Nat.add_0_r in size. }
  assert (layout : later ++ earlier = es) by apply firstn_skipn.
  assert (cut : carrier_at earlier (i-a)).
  { apply (Logic.proj1 (carrier_at_suffix later earlier (i-a))).
    rewrite layout. fold a. replace (a + (i-a)) with i by lia. exact bound. }
  unfold recorded_visible. fold earlier m a.
  replace (m + (i-a)) with (total entry_size (dummies m) + (i-a)) by lia.
  now apply carrier_at_suffix.
Qed.

Local Lemma recorded_relocation_fixes_ambient es r X :
  over_ctx (total entry_size es) X ->
  over_ctx (total entry_size (recorded_visible es r)) (sub (record_relocation es r) X).
Proof.
  intros [W <-]. set (later := source_later es r). set (earlier := source_earlier es r).
  set (m := total mor_size earlier). set (a := total entry_size later).
  assert (size : total entry_size es = a + total entry_size earlier).
  { symmetry. apply total_split. }
  exists W. unfold recorded_visible. fold earlier m.
  rewrite NaturalityAmbient.dummies_entry_size, wk_as_sub.
  change (sub (fun i => var (m + total entry_size earlier + i)) W =
    sub (record_relocation es r) (wk (total entry_size es) W)).
  rewrite wk_as_sub. symmetry. apply sub_tm_comp. intro i.
  unfold record_relocation. fold earlier m later a. cbn [sub tr_tm].
  rewrite size. f_equal. lia.
Qed.

Local Lemma recorded_visible_has_no_base es r :
  Forall no_base_entry es -> Forall no_base_entry (recorded_visible es r).
Proof.
  intro all. unfold recorded_visible. apply Forall_app. split.
  - induction (total mor_size (source_earlier es r)); cbn [dummies repeat]; now constructor.
  - rewrite <- (firstn_skipn (length es - r) es) in all.
    apply Forall_app in all as [_ earlier]. exact earlier.
Qed.

Local Lemma recorded_family_relocation es r N F :
  Forall no_base_entry es -> family_ok es [] None N F ->
  family_ok (recorded_visible es r) [] None (sub (record_relocation es r) N)
    (sub_fam (record_relocation es r) F).
Proof.
  intros no_base family.
  inversion family as [vis hid bz U v s xs source data width|vis hid bz i P el_found|vis hid bz w some placed]; subst.
  - rewrite app_nil_r in source, data. cbn [sub_fam tr_fam].
    apply family_over; rewrite ?app_nil_r.
    + now apply recorded_relocation_fixes_ambient.
    + apply Forall_map. eapply Forall_impl; [|exact data].
      intros t fixed_t. now apply recorded_relocation_fixes_ambient.
    + now rewrite length_map.
  - rewrite app_nil_r, (Logic.proj2 (no_base_lookups _ _ no_base)) in el_found. discriminate.
  - contradiction.
Qed.

Local Lemma fixed_in_empty_last_view es N :
  fixed (es ++ []) [] None N -> over_ctx (total entry_size es) N.
Proof. intro valid. apply fixed_last_over_context in valid. now rewrite app_nil_r in valid. Qed.

Lemma recorded_ordinary_comma_motive_covariance es r flip g i N C n x :
  carrier_at es i ->
  over_ctx (total entry_size es) N -> over_ctx (total entry_size es) C ->
  recorded es (gen (comma_ob_sg flip g N (var i) C n x) 0) (Some r) ->
  recorded_motive_target es r (gen (comma_ob_sg flip g N (var i) C n x) 0).
Proof.
  intros carrier fixed_N fixed_C [_ record].
  set (a := total entry_size (source_later es r)).
  assert (lower : a <= i).
  { destruct (Nat.lt_ge_cases i a) as [bad|valid]; [|exact valid].
    exfalso. exact (ordinary_carrier_comma_not_over_ctx a flip g i N C n x bad record). }
  apply recorded_motive_relocated. rewrite comma_gen_substitution.
  eapply covariance_of_ordinary_carrier_comma.
  - now apply recorded_relocation_fixes_ambient.
  - now apply recorded_relocation_fixes_ambient.
  - reflexivity.
  - now apply recorded_retained_carrier.
Qed.

Lemma typed_star_comma_recorded_motive_covariance Σ Γ es r flip i N F x M G record :
  Forall no_base_entry es -> carrier_at es i ->
  family_ok es [] None N F -> family_ok es [] None M G ->
  recorded es (gen (star_comma_sg flip N (var i) F x M G record) 0) (Some r) ->
  derivable Σ (j_tm Γ (gen (star_comma_sg flip N (var i) F x M G record) 0) star) ->
  recorded_motive_target es r (gen (star_comma_sg flip N (var i) F x M G record) 0).
Proof.
  intros no_base carrier family_F family_G [_ outer_record] typed.
  set (a := total entry_size (source_later es r)).
  assert (lower : a <= i).
  { destruct (Nat.lt_ge_cases i a) as [bad|valid]; [|exact valid].
    exfalso. exact (TypedSliceProjectionSources.star_carrier_comma_not_over_ctx
      a flip i N F x M G record bad outer_record). }
  destruct (generated_object_signature_premises _ _ _ _ _ typed) as [placement _].
  pose proof (first_or_last_ambient_substitution (record_relocation es r) _ placement) as moved.
  rewrite star_comma_sg_ambient_substitution in moved.
  apply recorded_motive_relocated. rewrite star_comma_gen_substitution.
  eapply covariance_of_star_comma.
  - now apply recorded_visible_has_no_base.
  - now apply recorded_family_relocation.
  - now apply recorded_family_relocation.
  - reflexivity.
  - now apply recorded_retained_carrier.
  - exact moved.
Qed.

Local Lemma typed_carrier_source_at_record Σ Γ es S r :
  Forall no_base_entry es -> from_carrier [] [] None es S ->
  recorded es S (Some r) -> derivable Σ (j_tm Γ S star) ->
  operation_source es S (Some r).
Proof.
  intros no_base source record typed.
  assert (covariant : cov es [] None S).
  { pose proof (checked_covariance_of_from_carrier_after_prefix Σ Γ [] es None S
      (Forall_nil _) no_base source) as placed.
    cbn [total app] in placed. rewrite wk_zero in placed. now apply placed. }
  apply recorded_operation_source; try assumption.
  inversion source as [vis hid z tail i carrier
    |vis hid z tail i N C n x flip g carrier gap fixed_N fixed_C fixed_n
    |vis hid z tail i N F x M G flip r' carrier fallback fixed_N family_F family_G]; subst.
  - apply variable_place_recorded_motive_covariance; [now apply AmbientOperationFormation.carrier_is_place|exact record].
  - apply recorded_ordinary_comma_motive_covariance; try assumption; now apply fixed_in_empty_last_view.
  - rewrite app_nil_r in family_F, family_G.
    eapply typed_star_comma_recorded_motive_covariance; eassumption.
Qed.

Local Lemma fixed_input_at_record es S r :
  fixed es [] None S -> recorded es S (Some r) -> operation_source es S (Some r).
Proof.
  intros ambient [bound _]. apply fixed_last_over_context in ambient.
  destruct ambient as [W <-]. now apply recorded_fixed_operation_source.
Qed.

Local Lemma operation_source_rel_from_pairs es Xs R :
  Forall2 (recorded es) Xs R ->
  (forall X r, In (X,r) (combine Xs R) -> operation_source es X r) ->
  Forall2 (operation_source es) Xs R.
Proof.
  induction 1 as [|X r Xs R head tail IH]; intros sources; [constructor|].
  constructor.
  - apply sources. now left.
  - apply IH. intros S q member. apply sources. now right.
Qed.

Theorem typed_last_operation_sources Σ Γ es Xs Z R :
  Forall no_base_entry es ->
  entry_ok LastOnly [] [] None es (field (maps Xs Z) R) ->
  derivable Σ (j_ctx (sg_ctx (field (maps Xs Z) R :: es) ++ Γ)) ->
  Forall2 (operation_source es) Xs R.
Proof.
  intros no_base placed formed.
  pose proof (displayed_field_objects_typed Σ Γ es (maps Xs Z) R I formed) as objects.
  change (Forall (fun X => derivable Σ (j_tm (sg_ctx es ++ Γ) X star)) (Z :: Xs)) in objects.
  apply Forall_inv_tail in objects.
  inversion placed as [| | |? ? ? ? ? ? ? _ _ records boundaries _| | | | | | |]; subst.
  cbn [base_type fst snd] in records, boundaries.
  apply operation_source_rel_from_pairs; [exact records|].
  intros S [r|] present.
  - destruct (RecordedMotivePlacement.in_recorded_pairs _ _ _ _ _ records present) as [record source].
    assert (typed : derivable Σ (j_tm (sg_ctx es ++ Γ) S star)).
    { exact (Logic.proj1 (Forall_forall _ _) objects S source). }
    inversion boundaries; subst; try discriminate; rewrite ?app_nil_r in *.
    apply in_app_or in source as [left|[principal|right]].
    + eapply fixed_input_at_record; [|exact record].
      match goal with H : Forall (fixed es [] None) ?l, member : In S ?l |- _ =>
        exact (Logic.proj1 (Forall_forall (fixed es [] None) l) H S member)
      end.
    + subst S. eapply typed_carrier_source_at_record; eassumption.
    + eapply fixed_input_at_record; [|exact record].
      match goal with H : Forall (fixed es [] None) ?l, member : In S ?l |- _ =>
        exact (Logic.proj1 (Forall_forall (fixed es [] None) l) H S member)
      end.
  - destruct (Logic.proj1 (RecordedMotivePlacement.in_recorded_pairs es Xs R S None records present)) as [X <-].
    apply omitted_operation_source.
Qed.
