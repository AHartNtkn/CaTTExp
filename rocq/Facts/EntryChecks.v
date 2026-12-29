(* Entry and carrier-source checks, assuming the preceding fuel step is sound. *)
From CaTTExp.Facts Require Import Equality PlaceChecks PlaceDecoders SourceMap.

Local Lemma mode_eqb_false m n : mode_eqb m n = false -> m <> n.
Proof. intros different ->. destruct n; discriminate. Qed.

Local Lemma star_type_b_sound A : star_type_b A = true -> star_type A.
Proof.
  induction A as [|Xs Z|[|] g A IH t u]; cbn; try discriminate; auto.
  destruct A; cbn; auto; discriminate.
Qed.

Local Lemma star_cell_faces_iff k (bs : list (tm * tm)) :
  (match bs with [] => true | _ => eqk k Eq && Nat.even (length bs) end) = true <->
  (bs <> [] -> k = Eq /\ Nat.Even (length bs)).
Proof.
  destruct bs as [|face bs].
  - split; [intros _ nonempty; contradiction (nonempty eq_refl)|intros _; reflexivity].
  - rewrite andb_true_iff, eqk_eq, Nat.even_spec.
    split; [intros valid _; exact valid|intros valid; apply valid; discriminate].
Qed.

Local Lemma recorded_list_sound es Xs rs :
  zipb (recorded_b es) Xs rs = true -> Forall2 (recorded es) Xs rs.
Proof.
  revert rs. induction Xs as [|X Xs IH]; intros [|r rs]; cbn [zipb];
    try discriminate.
  - intros _. constructor.
  - intros H. apply andb_true_iff in H as [head tail].
    constructor; [now apply recorded_b_sound | now apply IH].
Qed.

Local Lemma split_at {A} (d : A) (xs : list A) i :
  i < length xs -> xs = firstn i xs ++ nth i xs d :: skipn (S i) xs.
Proof.
  revert xs. induction i as [|i IH]; intros [|x xs] bound; cbn in *;
    try lia; try reflexivity.
  f_equal. apply IH. lia.
Qed.

Local Lemma alone_sound es :
  (match es with field A _ :: tl => negb (opt (proj_of tl (target_of A))) | _ => true end) = true ->
  match es with field A _ :: tl => proj_of tl (target_of A) = None | _ => True end.
Proof.
  destruct es as [|[] es]; cbn; auto.
  intros H. now apply negb_true_iff, opt_false_iff in H.
Qed.

Local Lemma value_fits_step_sound previous (sound : signature_checks_sound previous) vis hid bz es w r :
  value_fits_step previous vis hid bz es w r = true ->
  exists X v s data,
    (let '(A, _, _) := declared es in A = maps [val_source w] (var X) /\ el_of es X = Some (Fam v s data)) /\
    star_term (es ++ vis) hid bz w /\
    (value_sign w = None \/ value_sign w = Some (v, s)) /\
    recorded es (val_total w) r.
Proof.
  unfold value_fits_step. repeat rewrite andb_true_iff.
  intros [[H term] recorded].
  destruct (declared es) as [[D rs] j]. cbn [fst snd] in H.
  destruct D as [|[|S_ [|S' Xs]] [X| | | | | | | | |]|]; try discriminate.
  apply andb_true_iff in H as [source H].
  destruct (el_of es X) as [[v s data|w']|] eqn:family; try discriminate.
  apply eqtm_eq in source. subst S_.
  exists X, v, s, data. repeat split; try assumption.
  - now apply (check_term_sound _ sound).
  - destruct (value_sign w) as [[v' s']|] eqn:variance; [right | now left].
    change (same_sign_b (Some (v, s)) (Some (v', s')) = true) in H.
    apply same_sign_b_sound in H. cbn [same_sign] in H. now rewrite H.
  - now apply recorded_b_sound.
Qed.

Local Lemma cell_fits_sound es ir r :
  cell_fits es ir r = true ->
  exists k g A t u v s data,
    fst (fst (declared es)) = cell k g A t u /\
    el_of es (target_of A) = Some (Fam v s data) /\
    g = gap_at s /\
    (forall i, ir = Some i -> length i = match k, A with Eq, maps _ _ => 2 | _, _ => 0 end) /\
    Forall (fun S_ => recorded es S_ r) (inputs (view (pT (cell_transport es)))).
Proof.
  unfold cell_fits. rewrite andb_true_iff. intros [H records].
  destruct (fst (fst (declared es))) as [| |k g A t u] eqn:declaration; try discriminate.
  apply andb_true_iff in H as [arity H].
  change (target_of (cell k g A t u)) with (target_of A) in H.
  destruct (el_of es (target_of A)) as [[v s data|w']|] eqn:family; try discriminate.
  exists k, g, A, t, u, v, s, data. repeat split; try assumption.
  - now apply Nat.eqb_eq.
  - intros i ->. now apply Nat.eqb_eq.
  - eapply forallb_sound; [intros S_; apply recorded_b_sound | exact records].
Qed.

Local Lemma star_fits_step_sound previous (sound : signature_checks_sound previous) vis hid bz es F G :
  star_fits_step previous vis hid bz es F G = true ->
  closed es /\ star_term (es ++ vis) hid bz F /\ star_term (es ++ vis) hid bz G /\
    val_source F = val_source G /\ same_sign (value_sign F) (value_sign G).
Proof.
  unfold star_fits_step. repeat rewrite andb_true_iff.
  intros [[[[closed left] right] source] variance]. repeat split.
  - now apply closed_b_sound.
  - now apply (check_term_sound _ sound).
  - now apply (check_term_sound _ sound).
  - now apply eqtm_eq.
  - exact (same_sign_b_sound _ _ variance).
Qed.

Lemma entry_step_sound previous : signature_checks_sound previous ->
  forall m vis hid bz es e, entry_step previous m vis hid bz es e = true -> entry_ok m vis hid bz es e.
Proof.
  intros sound m vis hid bz es e.
  destruct e as [|B|v s|A r|w|w r|w c i r|k F G r bs|w r|w r|F G r bs]; cbn [entry_step];
    intros H; repeat rewrite andb_true_iff in H.
  - apply ok_carrier. now apply closed_b_sound.
  - destruct H as [mode H]. destruct es as [|[] es]; try discriminate.
    apply ok_proj.
    + now apply negb_true_iff, mode_eqb_false in mode.
    + now apply (check_fixed_sound _ sound).
  - destruct H as [mode H].
    apply ok_el.
    + now apply negb_true_iff, mode_eqb_false in mode.
    + destruct es as [|[] es]; try discriminate; auto. now apply opt_true_iff.
  - destruct (base_type A) as [Xs Z] eqn:base.
    repeat rewrite andb_true_iff in H.
    destruct H as [[closed maps] [[records star_typed] places]].
    apply ok_field; rewrite ?base; cbn [fst snd].
    + now apply closed_b_sound.
    + now apply of_maps_b_sound.
    + now apply recorded_list_sound.
    + destruct m; repeat rewrite andb_true_iff in places.
      * destruct places as [sources target]. destruct Z; try discriminate.
        apply between_first; [reflexivity | | now apply is_carrier_iff].
        eapply forallb_sound; [apply (check_cov_sound _ sound) | exact sources].
      * destruct places as [[target total] source].
        apply existsb_exists in source as (i & index & source).
        apply in_seq in index as [_ bound].
        apply andb_true_iff in source as [from fixeds].
        rewrite forallb_app, andb_true_iff in fixeds. destruct fixeds as [before after].
        pose proof (split_at (var 0) Xs i bound) as shape.
        rewrite shape at 1.
        apply between_last; try reflexivity.
        -- eapply forallb_sound; [apply (check_fixed_sound _ sound) | exact before].
        -- now apply (check_from_sound _ sound).
        -- eapply forallb_sound; [apply (check_fixed_sound _ sound) | exact after].
        -- now apply (check_cov_sound _ sound).
        -- now apply not_total_b_sound.
      * destruct places as [[sources target] total].
        apply between_any; try reflexivity.
        -- eapply forallb_sound; [apply (check_cov_sound _ sound) | exact sources].
        -- now apply (check_cov_sound _ sound).
        -- now apply not_total_b_sound.
    + intros based. apply opt_true_iff in based. rewrite based in star_typed.
      apply andb_true_iff in star_typed as [star_kind arity].
      split; [now apply star_type_b_sound | now apply Nat.eqb_eq].
  - destruct H as [[mode earlier] H].
    destruct es as [|[| | |A r| | | | | | |] es]; try discriminate.
    apply ok_over.
    + now apply negb_true_iff, mode_eqb_false in mode.
    + now apply opt_true_iff.
    + now apply over_last_sound.
  - destruct H as [[[mode earlier] alone] checked].
    destruct (value_fits_step_sound _ sound _ _ _ _ _ _ checked)
      as (X & v & s & data & declaration & term & variance & recorded).
    eapply ok_over_value; try eassumption.
    + now apply negb_true_iff, mode_eqb_false in mode.
    + now apply value_over_last_sound.
    + now apply alone_sound.
  - destruct H as [[[mode earlier] alone] checked].
    destruct (cell_fits_sound _ _ _ checked)
      as (k & g & A & t & u & v & s & data & declaration & family & gap & arity & records).
    eapply ok_over_cell; try eassumption.
    + now apply negb_true_iff, mode_eqb_false in mode.
    + eapply forallb_sound; [apply over_last_sound | exact earlier].
    + now apply alone_sound.
    + now apply arity.
  - destruct H as [[[[[mode checked] place] target] cells] recorded].
    destruct (star_fits_step_sound _ sound _ _ _ _ _ _ checked)
      as (closed & left & right & source & variance).
    apply ok_star_cell; try assumption.
    + now apply negb_true_iff, mode_eqb_false in mode.
    + intros ->. now apply (check_from_sound _ sound).
    + destruct m; intros mode_ok; try contradiction; now apply (check_cov_sound _ sound).
    + now apply (check_cov_sound _ sound).
    + now apply star_cell_faces_iff.
    + now apply recorded_b_sound.
  - destruct H as [[[mode earlier] alone] checked].
    destruct m; try discriminate.
    destruct (value_fits_step_sound _ sound _ _ _ _ _ _ checked)
      as (X & v & s & data & declaration & term & variance & recorded).
    eapply ok_over_value_first; try eassumption.
    + now apply value_over_last_sound.
    + now apply alone_sound.
  - destruct H as [[[mode earlier] alone] checked].
    destruct m; try discriminate.
    destruct (cell_fits_sound _ _ _ checked)
      as (k & g & A & t & u & v & s & data & declaration & family & gap & _ & records).
    eapply ok_over_cell_first; try eassumption.
    + now apply over_last_sound.
    + now apply alone_sound.
  - destruct H as [[[[mode checked] place] target] recorded].
    destruct m; try discriminate.
    destruct (star_fits_step_sound _ sound _ _ _ _ _ _ checked)
      as (closed & left & right & source & variance).
    apply ok_star_cell_first; try assumption.
    + now apply (check_cov_sound _ sound).
    + now apply (check_cov_sound _ sound).
    + now apply recorded_b_sound.
Qed.

Lemma from_step_sound previous : signature_checks_sound previous ->
  forall vis hid bz es t, from_step previous vis hid bz es t = true -> from_carrier vis hid bz es t.
Proof.
  intros sound vis hid bz es [i| | | | | |P [|j]| | |]; cbn [from_step]; try discriminate.
  - intro found. now apply from_X, is_carrier_iff.
  - intros H. apply orb_true_iff in H as [comma | star_comma].
    + apply existsb_exists in comma as (flip & _ & comma).
      destruct (comma_args flip P) as [[[[[[g N] X] Q] a] x]|] eqn:shape; try discriminate.
      destruct X as [i| | | | | | | | |]; try discriminate.
      repeat rewrite andb_true_iff in comma. destruct comma as [[[[carrier gap] base] target] map].
      apply comma_args_sound in shape. subst P.
      apply from_XN; [now apply is_carrier_iff | now apply Nat.leb_le | | |].
      * now apply (check_fixed_sound _ sound).
      * now apply (check_fixed_sound _ sound).
      * apply orb_true_iff in map as [closed | value_map].
        -- apply fixed_map_over. rewrite <- app_assoc. now apply over_last_sound.
        -- destruct bz; try discriminate.
           destruct (value_of_total hid (unwk (total entry_size (es ++ vis)) N)) as [w|]; try discriminate.
           repeat rewrite andb_true_iff in value_map. destruct value_map as [[[term N_eq] Q_eq] a_eq].
           apply eqtm_eq in N_eq, Q_eq, a_eq. subst N Q a.
           apply fixed_map_total; [discriminate | now apply (check_term_sound _ sound)].
    + apply existsb_exists in star_comma as (i & _ & star_comma).
      apply andb_true_iff in star_comma as [carrier star_comma].
      destruct (star_comma_args P (var i)) as [[[[[[flip N] F] x] M] G]|] eqn:shape;
        try discriminate.
      repeat rewrite andb_true_iff in star_comma. destruct star_comma as [[[base domain] target] map].
      apply star_comma_args_sound in shape as [r ->].
      apply from_XN_star; [now apply is_carrier_iff | | | |].
      * intros ->. now apply eqtm_eq.
      * now apply (check_fixed_sound _ sound).
      * now apply (check_family_sound _ sound).
      * now apply (check_family_sound _ sound).
Qed.
