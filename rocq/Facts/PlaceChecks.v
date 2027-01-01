(* Soundness of the nonrecursive place checks and the interface for one fuel step. *)
From CaTTExp.Checker Require Export Check.
From CaTTExp.Facts Require Import Equality NamedScope SourceMap SourceSubstitution Substitution.

(* Placement computes boolean connectives by case analysis so that the VM
   only evaluates the branches it needs. Expose the ordinary connectives at
   the proof boundary to reuse the boolean reflection lemmas. *)
Local Lemma placement_andb a b : andb a b = (if a then b else false).
Proof. reflexivity. Qed.

Local Lemma placement_orb a b : orb a b = (if a then true else b).
Proof. reflexivity. Qed.

Lemma placement_if_and_true (a b : bool) :
  (if a then b else false) = true <-> a = true /\ b = true.
Proof. apply andb_true_iff. Qed.

Lemma placement_if_or_true (a b : bool) :
  (if a then true else b) = true <-> a = true \/ b = true.
Proof. apply orb_true_iff. Qed.

Ltac placement_booleans :=
  repeat (rewrite <- placement_andb in * || rewrite <- placement_orb in *).

Import ListNotations.

Theorem transport_inputs_exact n F H r :
  transport_inputs n F H = inputs (view (pT (transport n F H r))).
Proof.
  revert H r. induction n as [|n IH]; intros H r; [reflexivity|].
  cbn [transport_inputs transport].
  destruct (rev (faces H)) as [|[[k a] b] [|next rest]]; [reflexivity| |].
  - destruct F as [[|] side G|x]; reflexivity.
  - cbn [pT]. unfold eq_fst, inputs. rewrite eqT_base. apply IH.
Qed.

Lemma cell_transport_inputs_exact es :
  cell_transport_inputs es = inputs (view (pT (cell_transport es))).
Proof.
  unfold cell_transport_inputs, cell_transport.
  destruct (declared es) as [[A l] i].
  apply transport_inputs_exact.
Qed.

Record signature_checks_sound (checks : signature_checks) : Prop := {
  check_cov_sound : forall vis hid bz t,
    check_cov checks vis hid bz t = true -> cov vis hid bz t;
  check_fixed_sound : forall vis hid bz t,
    check_fixed checks vis hid bz t = true -> fixed vis hid bz t;
  check_placed_sound : forall m vis hid bz P,
    check_placed checks m vis hid bz P = true -> placed m vis hid bz P;
  check_entries_sound : forall m vis hid bz es,
    check_entries checks m vis hid bz es = true -> all_entries m vis hid bz es;
  check_entry_sound : forall m vis hid bz es e,
    check_entry checks m vis hid bz es e = true -> entry_ok m vis hid bz es e;
  check_from_sound : forall vis hid bz es t,
    check_from checks vis hid bz es t = true -> from_carrier vis hid bz es t;
  check_term_sound : forall vis hid bz w,
    check_term checks vis hid bz w = true -> star_term vis hid bz w;
  check_family_sound : forall vis hid bz N F,
    check_family checks vis hid bz N F = true -> family_ok vis hid bz N F;
  check_lies_sound : forall hid Z vis S_ q,
    check_lies checks hid Z vis S_ = Some q -> lies_over hid Z vis S_ q;
  check_sliced_sound : forall hid Z vis es,
    check_sliced checks hid Z vis es = true -> sliced hid Z vis es
}.

Lemma opt_true_iff {A} (o : option A) : opt o = true <-> o <> None.
Proof. destruct o; cbn; split; congruence. Qed.

Lemma opt_false_iff {A} (o : option A) : opt o = false <-> o = None.
Proof. destruct o; cbn; split; congruence. Qed.

Lemma forallb_sound {A} (f : A -> bool) (P : A -> Prop) :
  (forall x, f x = true -> P x) -> forall xs, forallb f xs = true -> Forall P xs.
Proof.
  intros sound xs. rewrite forallb_forall, Forall_forall.
  intros accepted x occurs. apply sound, accepted, occurs.
Qed.

Lemma over_last_iff k t : over_last k t = true <-> over_ctx k t.
Proof.
  unfold over_last, over_ctx. rewrite eqtm_eq.
  split.
  - intro same. now exists (unwk k t).
  - intros [u <-]. now rewrite unwk_wk.
Qed.

Lemma over_last_sound k t : over_last k t = true -> over_ctx k t.
Proof. apply over_last_iff. Qed.

Lemma value_over_last_sound k w : value_over_last k w = true -> value_over_ctx k w.
Proof. intro same. apply eqvalue_eq in same. eexists. exact same. Qed.

Lemma fixed_in_b_sound vis hid t : fixed_in_b vis hid t = true -> fixed_in vis hid t.
Proof. apply over_last_sound. Qed.

Lemma closed_b_sound es : closed_b es = true -> closed es.
Proof.
  destruct es as [|e es]; [exact (fun _ => I)|].
  destruct e; cbn [closed_b closed]; try exact (fun _ => I).
  - rewrite andb_true_iff, !negb_true_iff, !opt_false_iff. exact (fun H => H).
  - destruct es as [|e es]; [exact (fun _ => I)|].
    destruct e; cbn [closed_b closed]; try exact (fun _ => I).
    now rewrite negb_true_iff, opt_false_iff.
Qed.

Lemma of_maps_b_sound A : of_maps_b A = true -> of_maps A.
Proof. induction A as [|Xs Z|k g A IH t u]; cbn; auto; discriminate. Qed.

Lemma recorded_b_iff es t r : recorded_b es t r = true <-> recorded es t r.
Proof.
  destruct r as [m|]; cbn [recorded_b recorded].
  - now rewrite andb_true_iff, Nat.leb_le, over_last_iff.
  - apply over_last_iff.
Qed.

Lemma recorded_b_sound es t r : recorded_b es t r = true -> recorded es t r.
Proof. apply recorded_b_iff. Qed.

Lemma same_sign_b_sound a b : same_sign_b a b = true -> same_sign a b.
Proof. destruct a as [[[] []]|], b as [[[] []]|]; cbn; auto; discriminate. Qed.

Lemma not_total_b_sound vis Z : not_total_b vis Z = true -> not_total vis Z.
Proof.
  destruct Z; cbn [not_total_b not_total]; try exact (fun _ => I).
  rewrite orb_true_iff, negb_true_iff, opt_false_iff.
  intros [absent|carrier] place; [contradiction|now apply is_carrier_iff].
Qed.

Lemma over_core_b_iff Z es : over_core_b Z es = true <-> over_core Z es.
Proof.
  unfold over_core_b, over_core.
  destruct (rev es) as [|e [|f es']].
  - split; [discriminate|contradiction].
  - destruct e; (split; [discriminate|contradiction]).
  - destruct e; try (split; [discriminate|contradiction]).
    destruct f; try (split; [discriminate|contradiction]).
    + apply eqtm_eq.
    + apply eqty_eq.
Qed.

Lemma over_core_b_sound Z es : over_core_b Z es = true -> over_core Z es.
Proof. apply over_core_b_iff. Qed.

Lemma structure_projection_b_sound previous hid Z vis P :
  signature_checks_sound previous ->
  structure_projection_b previous hid Z vis P = true ->
  lies_over hid Z vis (gen P 0) (gen P 1).
Proof.
  intros sound accepted. unfold structure_projection_b in accepted.
  apply andb_true_iff in accepted as [accepted slice].
  apply andb_true_iff in accepted as [base placement].
  apply lies_structure.
  - now apply over_core_b_sound.
  - now apply (check_placed_sound previous sound).
  - now apply (check_sliced_sound previous sound).
Qed.

Lemma full_entry_b_sound e : full_entry_b e = true -> full_entry e.
Proof.
  destruct e; cbn [full_entry_b full_entry]; intros; try discriminate; exact I.
Qed.

Lemma cov_step_sound previous : signature_checks_sound previous ->
  forall vis hid bz t, cov_step previous vis hid bz t = true -> cov vis hid bz t.
Proof.
  intros sound vis hid bz t. unfold cov_step. rewrite orb_true_iff.
  intros [fixed_t|open_place].
  - apply cov_fixed. now apply (check_fixed_sound previous sound).
  - destruct t; try discriminate.
    + apply cov_carrier. now apply opt_true_iff in open_place.
    + apply andb_true_iff in open_place as [valid placed_P].
      apply andb_true_iff in valid as [bound carrier].
      apply Nat.ltb_lt in bound.
      cbv zeta in placed_P. apply orb_true_iff in placed_P as [placed_P|placed_P].
      * apply (cov_form vis hid bz bz) with (1 := Logic.proj1 (is_carrier_iff _ _) carrier) (2 := bound) (3 := eq_refl) (4 := or_introl eq_refl).
        exact (check_placed_sound previous sound _ _ _ _ _ placed_P).
      * destruct bz; [discriminate|].
        apply (cov_form vis hid None (Some top)) with (1 := Logic.proj1 (is_carrier_iff _ _) carrier) (2 := bound) (3 := eq_refl) (4 := or_intror eq_refl).
        exact (check_placed_sound previous sound _ _ _ _ _ placed_P).
Qed.

Lemma placed_step_sound previous : signature_checks_sound previous ->
  forall m vis hid bz P, placed_step previous m vis hid bz P = true -> placed m vis hid bz P.
Proof.
  intros sound m vis hid bz P. unfold placed_step. rewrite !andb_true_iff.
  intros [[checked complete] closed_P]. apply placed_sg.
  - now apply (check_entries_sound previous sound).
  - exact (forallb_sound full_entry_b full_entry full_entry_b_sound _ complete).
  - now apply closed_b_sound.
Qed.

Lemma entries_step_sound previous : signature_checks_sound previous ->
  forall m vis hid bz es, entries_step previous m vis hid bz es = true -> all_entries m vis hid bz es.
Proof.
  intros sound m vis hid bz [|e es]; cbn [entries_step].
  - intros _. apply no_entries.
  - rewrite andb_true_iff. intros [tail next]. apply more_entries.
    + now apply (check_entries_sound previous sound).
    + now apply (check_entry_sound previous sound).
Qed.

Lemma term_step_sound previous : signature_checks_sound previous ->
  forall vis hid bz w, term_step previous vis hid bz w = true -> star_term vis hid bz w.
Proof.
  intros sound vis hid bz [X t N F|N F|Z P]; cbn [term_step].
  - intro accepted. apply pulled_ok. now apply (check_family_sound previous sound).
  - intro accepted. apply itself_ok. now apply (check_family_sound previous sound).
  - rewrite !andb_true_iff, orb_true_iff.
    intros [[[source placed_P] over_Z] sliced_P].
    eapply structure_ok.
    + reflexivity.
    + destruct source as [cov_Z|base_Z].
      * left. now apply (check_cov_sound previous sound).
      * right. destruct bz as [Z0|]; [|discriminate].
        apply eqtm_eq in base_Z. now rewrite base_Z.
    + now apply (check_placed_sound previous sound).
    + now apply over_core_b_sound.
    + now apply (check_sliced_sound previous sound).
Qed.

Local Lemma unwk_under_one j t :
  unwk 1 (ren (up_ren 1 (Nat.add j)) (wk 1 t)) = wk j t.
Proof.
  replace (ren (up_ren 1 (Nat.add j)) (wk 1 t)) with (wk 1 (wk j t)).
  - apply unwk_wk.
  - unfold wk. transitivity (ren (fun i => 1 + (j + i)) t).
    + now apply ren_ren.
    + symmetry. apply ren_ren, shift_lookup.
Qed.

Local Lemma wk_sg_last_two j d es e :
  exists rest, rev (entries (wk_sg j (Sg d (es ++ [e; carrier])))) =
    carrier :: tr_entry (nat -> nat) (fun f n => var (f n)) up_ren (up_ren 1 (Nat.add j)) e :: rest.
Proof.
  induction es as [|a es [rest IH]].
  - exists []. reflexivity.
  - set (a' := tr_entry (nat -> nat) (fun f n => var (f n)) up_ren
      (up_ren (total entry_size (es ++ [e; carrier])) (Nat.add j)) a).
    exists (rest ++ [a']).
    change (rev (entries (wk_sg j (Sg d ((a :: es) ++ [e; carrier]))))) with
      (rev (entries (wk_sg j (Sg d (es ++ [e; carrier])))) ++ [a']).
    now rewrite IH.
Qed.

(* In a checked structure the projection target comes from outside the carrier
   binder, so removing that binder commutes with weakening the source. *)
Local Lemma val_source_wkv_structure j Z P :
  over_core Z (entries P) ->
  val_source (wkv j (structure Z P)) = wk j (val_source (structure Z P)).
Proof.
  destruct P as [d es]. cbn [entries]. unfold over_core.
  destruct (rev es) as [|e [|f rest]] eqn:ends;
    try contradiction; try (destruct e; contradiction).
  destruct e; try contradiction.
  assert (es_shape : es = rev rest ++ [f; carrier]).
  { rewrite <- (rev_involutive es), ends. cbn [rev]. now rewrite <- app_assoc. }
  intro core_P.
  change (val_source (structure (wk j Z) (wk_sg j (Sg d es))) =
    wk j (val_source (structure Z (Sg d es)))).
  assert (wk_shape : exists rest',
    rev (entries (wk_sg j (Sg d es))) =
      carrier :: tr_entry (nat -> nat) (fun f n => var (f n)) up_ren (up_ren 1 (Nat.add j)) f :: rest').
  { rewrite es_shape. apply wk_sg_last_two. }
  destruct wk_shape as [rest' wk_ends].
  cbn [val_source]. rewrite wk_ends. cbn [entries]. rewrite ends.
  destruct f as [|B| |A records| | | | | | |]; try contradiction; rewrite core_P;
    cbn [tr_entry tr_ty nth_error]; rewrite unwk_wk; apply unwk_under_one.
Qed.

Local Lemma val_source_wkv vis hid bz j w :
  star_term vis hid bz w -> val_source (wkv j w) = wk j (val_source w).
Proof.
  intros accepted. destruct accepted as [| |vis hid bz Z P m dir source placed core_P slices].
  - reflexivity.
  - reflexivity.
  - now apply val_source_wkv_structure.
Qed.

Lemma family_step_sound previous : signature_checks_sound previous ->
  forall vis hid bz N F, family_step previous vis hid bz N F = true -> family_ok vis hid bz N F.
Proof.
  intros sound vis hid bz N [v s G|w]; cbn [family_step].
  - rewrite orb_true_iff. intros [over|local_family].
    + apply andb_true_iff in over as [over size].
      apply andb_true_iff in over as [base data].
      apply family_over.
      * now apply over_last_sound.
      * eapply forallb_sound; [apply over_last_sound|exact data].
      * now apply Nat.eqb_eq.
    + destruct N; try discriminate.
      destruct (el_of (vis ++ hid) n) as [F'|] eqn:found; [|discriminate].
      apply eqfam_eq in local_family. now rewrite local_family; apply family_el.
  - destruct bz as [Z|]; [|discriminate].
    set (j := total entry_size vis).
    set (w' := tr_value (nat -> nat) (fun f n => var (f n)) up_ren (fun n => n - j) w).
    rewrite !andb_true_iff. intros [[same source] checked].
    apply eqvalue_eq in same. apply eqtm_eq in source.
    apply (check_term_sound previous sound) in checked.
    rewrite same in source |- *. rewrite source, (val_source_wkv _ _ _ _ _ checked).
    apply family_value; [discriminate|exact checked].
Qed.
