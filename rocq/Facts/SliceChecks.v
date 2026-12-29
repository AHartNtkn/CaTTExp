From CaTTExp.Checker Require Import Check.
From CaTTExp.Facts Require Import Equality PlaceChecks PlaceDecoders SourceMap.

Local Lemma first_some_sound {A} (valid : A -> Prop) (a b : option A) q :
  (forall u, a = Some u -> valid u) ->
  (forall u, b = Some u -> valid u) ->
  (match a with Some u => Some u | None => b end) = Some q -> valid q.
Proof.
  intros left right. destruct a as [u|].
  - intro H. injection H as <-. now apply left.
  - apply right.
Qed.

Section SliceStep.
Context (previous : signature_checks) (sound : signature_checks_sound previous).

Local Lemma lies_comma_test_sound hid Z vis P flip r :
  lies_comma_test previous hid Z vis P (gen P 0) flip = Some r ->
  lies_over hid Z vis (gen P 0) r.
Proof.
  unfold lies_comma_test, lies_leg.
  destruct (comma_args flip P) as [[[[[[g N] X] Q] a] x]|] eqn:args; [|discriminate].
  destruct (check_lies previous hid Z vis X) as [l|] eqn:Xproj.
  2: destruct (_ || _); discriminate.
  assert (sub : lies_over hid Z vis X l) by (eapply check_lies_sound; eassumption).
  destruct (_ || _) eqn:condition; [|discriminate].
  intro H. injection H as <-.
  apply comma_args_sound in args. subst P.
  apply lies_comma; [exact sub|].
  apply orb_true_iff in condition as [fixed|fiber].
  - left. cbn [forallb] in fixed.
    apply andb_true_iff in fixed as [Nfixed fixed].
    apply andb_true_iff in fixed as [Qfixed afixed].
    apply andb_true_iff in afixed as [afixed _].
    repeat split; now apply fixed_in_b_sound.
  - right. apply andb_true_iff in fiber as [base proj].
    apply eqtm_eq in base.
    destruct (check_lies previous hid Z vis N) as [l'|] eqn:Nproj; [|discriminate proj].
    apply andb_true_iff in proj as [xproj aproj].
    apply eqtm_eq in xproj, aproj. subst Q x a.
    repeat split. eapply check_lies_sound; eassumption.
Qed.

Local Lemma lies_star_test_sound hid Z vis P flip X r :
  lies_star_test previous hid Z vis P (gen P 0) flip X = Some r ->
  lies_over hid Z vis (gen P 0) r.
Proof.
  unfold lies_star_test, lies_leg.
  destruct (star_comma_args P X) as [[[[[[flip' N] F] x] M] G]|] eqn:args; [|discriminate].
  destruct (Bool.eqb flip flip' && fixed_in_b vis hid N) eqn:condition; [|discriminate].
  destruct (check_lies previous hid Z vis X) as [q|] eqn:proj; [|discriminate].
  intro H. injection H as <-.
  apply andb_true_iff in condition as [same fixed].
  apply -> Bool.eqb_true_iff in same. subst flip'.
  apply star_comma_args_sound in args as [record ->].
  apply lies_star_comma.
  - eapply check_lies_sound; eassumption.
  - now apply fixed_in_b_sound.
Qed.

Local Lemma lies_disk_test_sound hid Z vis S0 flip S_ D r :
  lies_disk_test previous hid Z vis S0 flip S_ D = Some r ->
  lies_over hid Z vis S0 r.
Proof.
  unfold lies_disk_test.
  destruct D as [| | | | | |Q [|j]| | |]; try discriminate.
  set (k := (length (entries Q) - 1) / 2).
  destruct (eqtm S0 (with_disk flip S_ k)) eqn:same; [|discriminate].
  destruct (check_lies previous hid Z vis S_) as [q|] eqn:proj; [|discriminate].
  intro H. injection H as <-.
  apply eqtm_eq in same. subst S0. apply lies_disk.
  eapply check_lies_sound; eassumption.
Qed.

Lemma lies_step_sound hid Z vis S_ q :
  lies_step previous hid Z vis S_ = Some q -> lies_over hid Z vis S_ q.
Proof.
  unfold lies_step.
  set (C := core_at vis Z).
  set (k := total entry_size vis).
  destruct (eqtm S_ C) eqn:is_core.
  { apply eqtm_eq in is_core. subst S_. intro H. injection H as <-. apply lies_core. }
  eapply (first_some_sound (lies_over hid Z vis S_)).
  - intros u.
    destruct (over_last k S_); [|discriminate].
    destruct (value_of_total hid (unwk k S_)) as [w|]; [|discriminate].
    destruct (check_term previous [] hid (Some Z) w && eqtm (val_source w) (core Z) &&
      eqtm S_ (wk k (val_total w))) eqn:accepted; [|discriminate].
    intro H. injection H as <-.
    apply andb_true_iff in accepted as [accepted total].
    apply andb_true_iff in accepted as [term source].
    apply eqtm_eq in total, source. subst S_.
    apply lies_value; [eapply check_term_sound|]; eassumption.
  - intros u. destruct S_ as [[|i]| | | | | |P [|j]| | |]; try discriminate.
    + destruct (is_carrier vis (S i)) eqn:carrier.
      * destruct (nth_error (sg_ctx vis) i) as [A|] eqn:decl; [|discriminate].
        destruct (eqty (wk_ty (S i) A) (maps [var (S i)] C)) eqn:ty; [|discriminate].
        intro H. injection H as <-. apply eqty_eq in ty.
        apply is_carrier_iff in carrier. now apply lies_carrier with A.
      * destruct (find _ (els vis)) as [(j, F)|] eqn:found; [|discriminate].
        apply find_some in found as [el total]. apply els_sound in el.
        apply eqtm_eq in total.
        destruct (check_lies previous hid Z vis (var j)) as [r|] eqn:projection; [|discriminate].
        intro H. injection H as <-. rewrite <- total.
        apply lies_el; [exact el|eapply check_lies_sound; eassumption].
    + cbn beta iota zeta.
      eapply (first_some_sound (lies_over hid Z vis (gen P 0))).
      * intros r. eapply (first_some_sound (lies_over hid Z vis (gen P 0))).
        -- intros s. eapply (first_some_sound (lies_over hid Z vis (gen P 0))).
           ++ apply lies_comma_test_sound.
           ++ apply lies_comma_test_sound.
        -- intros s. eapply (first_some_sound (lies_over hid Z vis (gen P 0))).
           ++ intros candidate.
              destruct (entries P) as [|e1 es]; [discriminate|].
              destruct e1; try discriminate.
              destruct es as [|e2 es]; [discriminate|].
              destruct e2 as [| | |A t| | | | | | |]; try discriminate.
              destruct A; try discriminate.
              destruct es as [|e3 es]; [discriminate|].
              destruct e3 as [| | |A t'| | | | | | |]; try discriminate.
              destruct A; try discriminate.
              destruct es as [|e4 [|e5 es]]; try discriminate.
              eapply (first_some_sound (lies_over hid Z vis (gen P 0)));
                apply lies_star_test_sound.
           ++ intros candidate.
              destruct (entries P) as [|e1 es]; [discriminate|].
              destruct e1 as [| | |A t| | | | | | |]; try discriminate.
              destruct A as [|Xs T|]; try discriminate.
              destruct Xs as [|a [|b [|c Xs]]]; try discriminate.
              destruct es as [|e2 es]; [discriminate|].
              destruct e2; try discriminate.
              destruct es; try discriminate.
              eapply (first_some_sound (lies_over hid Z vis (gen P 0)));
                apply lies_disk_test_sound.
      * intros r.
        destruct (over_core_b (wk k Z) (entries P) && check_placed previous (mode_of P) vis hid (Some Z) P &&
          check_sliced previous hid Z vis (entries P))
          eqn:accepted; [|discriminate].
        intro H. injection H as <-.
        apply andb_true_iff in accepted as [accepted checks].
        apply andb_true_iff in accepted as [base placement].
        apply lies_structure.
        -- now apply over_core_b_sound.
        -- now apply (check_placed_sound previous sound).
        -- eapply check_sliced_sound; eassumption.
Qed.

Local Lemma slice_disk_test_sound hid Z vis flip S_ D r :
  slice_disk_test previous hid Z vis flip S_ D = Some r ->
  list_over hid Z vis (if flip then [D; S_] else [S_; D]) r.
Proof.
  unfold slice_disk_test.
  destruct D as [| | | | | |Q [|j]| | |]; try discriminate.
  set (k := (length (entries Q) - 1) / 2).
  destruct (eqtm (gen Q 0) (disk k)) eqn:same; [|discriminate].
  destruct (check_lies previous hid Z vis S_) as [q|] eqn:proj; [|discriminate].
  intro H. injection H as <-.
  apply eqtm_eq in same. rewrite same.
  apply over_disk. eapply check_lies_sound; eassumption.
Qed.

Local Lemma slice_list_test_sound hid Z vis A q :
  slice_list_test previous hid Z vis A = Some q ->
  list_over hid Z vis (fst (base_type A)) q.
Proof.
  unfold slice_list_test.
  destruct (fst (base_type A)) as [|a [|b [|c Xs]]]; try discriminate.
  - intros H. apply over_one. eapply check_lies_sound; eassumption.
  - eapply (first_some_sound (list_over hid Z vis [a; b])).
    + exact (slice_disk_test_sound hid Z vis false a b).
    + exact (slice_disk_test_sound hid Z vis true b a).
Qed.

Local Lemma based_test_sound H q w :
  (match w with
  | coh _ _ (o :: _ :: w' :: _) => over_last 1 w' && over_last 1 o && eqtm w (based H w' q o)
  | _ => false end) = true ->
  exists w' o, w = based H (wk 1 w') q (wk 1 o).
Proof.
  destruct w as [|D B [|o [|t [|w' ws]]]| | | | | | | |]; try discriminate.
  rewrite !andb_true_iff. intros [[earlier_cell earlier_start] same]. apply eqtm_eq in same.
  apply over_last_sound in earlier_cell as [cell <-]. apply over_last_sound in earlier_start as [start <-].
  now exists cell, start.
Qed.

Local Lemma slice_right_test_sound A C q' q w :
  slice_right_test A C q' q w = true -> right_base A C q' q w.
Proof.
  destruct A.
  - exact (based_test_sound (hom_of (followed star C q')) (wk 1 q) w).
  - apply eqtm_eq.
  - exact (based_test_sound (hom_of (followed (cell k g A t u) C q')) (wk 1 q) w).
Qed.

Lemma sliced_step_sound hid Z vis es :
  sliced_step previous hid Z vis es = true -> sliced hid Z vis es.
Proof.
  unfold sliced_step. cbn beta iota zeta.
  destruct es as [|e es]; [intros; apply sliced_nil|].
  destruct e as [|B|v s|A r|w|w r|w c i r|k F G r bs|w r|w r|F G r bs]; try discriminate.
  - destruct es as [|e es]; [discriminate|].
    destruct e; try discriminate.
    intros H. apply andb_true_iff in H as [same rest].
    apply sliced_carrier.
    + eapply check_sliced_sound; eassumption.
    + left. apply eqtm_eq in same. now subst B.
  - intro H. apply sliced_star; [exact I|].
    eapply check_sliced_sound; eassumption.
  - intro H. apply orb_true_iff in H as [H|last].
    + apply orb_true_iff in H as [carrier_case|fixed].
      * destruct es as [|e es]; [discriminate carrier_case|].
        destruct e; try discriminate carrier_case.
        apply andb_true_iff in carrier_case as [same rest].
        apply eqty_eq in same. subst A.
        apply sliced_carrier.
        -- eapply check_sliced_sound; eassumption.
        -- right. now exists r.
      * apply andb_true_iff in fixed as [fixed rest].
        apply andb_true_iff in fixed as [target sources].
        destruct (slice_list_test previous hid Z (es ++ vis) A) as [q|] eqn:projection;
          [|discriminate sources].
        apply slice_list_test_sound in projection.
        apply fixed_in_b_sound in target.
        destruct (base_type A) as [Xs T] eqn:base.
        eapply sliced_fixed; [eapply check_sliced_sound; eassumption|exact base|exact target|exact projection].
    + destruct es as [|e es]; [discriminate last|].
      destruct e as [| | |A' r'| | | | | | |]; try discriminate last.
      destruct A as [| |k g A a w]; try discriminate last.
      destruct k; try discriminate last.
      destruct (slice_list_test previous hid Z (es ++ vis) A') as [q|] eqn:source; [|discriminate last].
      destruct (check_lies previous hid Z (es ++ vis) (snd (base_type A'))) as [q'|]
        eqn:target; [|discriminate last].
      apply andb_true_iff in last as [last rest].
      apply andb_true_iff in last as [same right_base].
      apply eqty_eq in same.
      apply slice_list_test_sound in source.
      apply (check_lies_sound _ sound) in target.
      apply slice_right_test_sound in right_base.
      rewrite same.
      destruct (base_type A') as [Xs T] eqn:base.
      eapply sliced_last; [eapply check_sliced_sound; eassumption|exact base|exact source|exact target|exact right_base].
  - destruct es as [|e es]; [discriminate|].
    destruct e as [| | |A r| | | | | | |]; try discriminate.
    intro H. apply andb_true_iff in H as [H rest].
    destruct (base_type A) as [Xs [i| | | | | | | | |]] eqn:base; try discriminate H.
    apply andb_true_iff in H as [carrier_case check].
    cbn [snd] in check.
    destruct (slice_list_test previous hid Z (es ++ vis) A) as [q|] eqn:source; [|discriminate check].
    destruct (check_lies previous hid Z (es ++ vis) (var i)) as [q'|] eqn:target; [|discriminate check].
    apply slice_list_test_sound in source. rewrite base in source.
    apply slice_right_test_sound in check.
    apply is_carrier_iff in carrier_case.
    eapply sliced_first; try eassumption.
    + eapply check_sliced_sound; eassumption.
    + eapply check_lies_sound; eassumption.
  - intro H. apply sliced_star; [exact I|].
    eapply check_sliced_sound; eassumption.
  - intro H. apply sliced_star; [exact I|].
    eapply check_sliced_sound; eassumption.
  - intro H. apply andb_true_iff in H as [source rest].
    apply andb_true_iff in source as [value source].
    destruct (check_lies previous hid Z (es ++ vis) (val_source F)) as [q|] eqn:proj;
      [|discriminate source].
    eapply sliced_cone.
    + eapply check_sliced_sound; eassumption.
    + now apply (check_term_sound previous sound).
    + eapply check_lies_sound; eassumption.
Qed.

End SliceStep.
