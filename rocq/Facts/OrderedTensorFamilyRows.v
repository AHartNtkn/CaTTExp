(* Def 14 (§6). Ordinary entries over the sort with a list of sources. *)
From Stdlib Require Import Lists.List.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import AmbientOperationFormation ContractionReflexivityTyping
  EqualityTelescopeFormation FibrationSubstitution ObjectArrowTyping OrderedTensorSources
  MorphismPrefixFormation PlacesAmbientSyntax Presupposition ProductProjectionTyping PullbackFormation RelativeElAtCut
  RenamingSound ResidualFormation RuleWidths SignaturePartsSubstitution SourceMap SourceSubstitution
  Substitution TermFormation TypedRenaming.
Import ListNotations.

Definition bundled_family_value sources N F t :=
  pulled (ordered_tensor_source sources) (bundle_multimap sources N t) N F.

Definition bundled_family_operation es sources records i N F t total_record :=
  over_value (wkv 1 (bundled_family_value sources N F t)) total_record ::
  field (maps [ordered_tensor_source sources] (var i)) [bundled_cutoff records] :: es.

Local Lemma unary_type Σ Γ X Y :
  derivable Σ (j_tm Γ X star) -> derivable Σ (j_tm Γ Y star) ->
  derivable Σ (j_ty Γ (maps [X] Y)).
Proof.
  intros source target. apply maps_formation_iff. split; [exact (term_context _ _ _ _ source)|].
  split; [exact target|now constructor].
Qed.

Local Lemma sort_operation_context Σ Γ S X E W d p f :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ S star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ E star) -> derivable Σ (j_tm Γ W star) ->
  derivable Σ (j_tm Γ d (maps [S] X)) ->
  derivable Σ (j_tm Γ p (maps [E] X)) ->
  derivable Σ (j_tm Γ f (maps [W] S)) ->
  let A0 := maps [W] E in
  let A1 := eqT (maps [wk 1 W] (wk 1 X))
    (thenm (wk 1 W) (wk 1 E) (wk 1 X) (var 0) (wk 1 p))
    (thenm (wk 1 W) (wk 1 S) (wk 1 X) (wk 1 f) (wk 1 d)) in
  let A2 := Inv1 (wk 2 W) (pull (wk 2 E) (wk 2 S) (wk 2 X) (wk 2 p) (wk 2 d)) in
  let A3 := Inv2 (wk 3 W) (pull (wk 3 E) (wk 3 S) (wk 3 X) (wk 3 p) (wk 3 d))
    (into_pull (wk 3 E) (wk 3 S) (wk 3 X) (wk 3 p) (wk 3 d)
      (wk 3 W) (var 2) (wk 3 f) (var 1)) (var 0) in
  derivable Σ (j_ctx (A3 :: A2 :: A1 :: A0 :: Γ)).
Proof.
  intros checked source target el_total total d_type p_type f_type A0 A1 A2 A3.
  assert (ctx1 : derivable Σ (j_ctx (A0 :: Γ))) by
    (apply reflexivity_context_extend, unary_type; assumption).
  assert (ctx2 : derivable Σ (j_ctx (A1 :: A0 :: Γ))).
  { apply reflexivity_context_extend. unfold A1.
    assert (weaken : forall t A, derivable Σ (j_tm Γ t A) ->
      derivable Σ (j_tm (A0 :: Γ) (wk 1 t) (wk_ty 1 A))).
    { exact (fun t A => weaken_typed_term_aligned Σ Γ [A0] t A checked ctx1). }
    apply equality_type_formation_at_last_gap.
    - apply unary_type; now apply (weaken _ star).
    - apply thenm_typed; try solve [now apply (weaken _ star) |
        exact (variable_derivable Σ (A0 :: Γ) 0 A0 ctx1 eq_refl)]; exact (weaken _ _ p_type).
    - apply thenm_typed; try solve [now apply (weaken _ star)];
        [exact (weaken _ _ f_type)|exact (weaken _ _ d_type)]. }
  assert (ctx3 : derivable Σ (j_ctx (A2 :: A1 :: A0 :: Γ))).
  { apply reflexivity_context_extend. unfold A2, Inv1.
    assert (weaken : forall t A, derivable Σ (j_tm Γ t A) ->
      derivable Σ (j_tm (A1 :: A0 :: Γ) (wk 2 t) (wk_ty 2 A))).
    { exact (fun t A => weaken_typed_term_aligned Σ Γ [A1; A0] t A checked ctx2). }
    apply equality_type_formation_at_last_gap.
    - eapply derive; [apply r_star|now constructor].
    - exact (weaken _ _ total).
    - apply pull_typed; try solve [assumption|now apply (weaken _ star)];
        [exact (weaken _ _ p_type)|exact (weaken _ _ d_type)]. }
  apply reflexivity_context_extend. unfold A3, Inv2.
  assert (weaken : forall t A, derivable Σ (j_tm Γ t A) ->
      derivable Σ (j_tm (A2 :: A1 :: A0 :: Γ) (wk 3 t) (wk_ty 3 A))).
  { exact (fun t A => weaken_typed_term_aligned Σ Γ [A2; A1; A0] t A checked ctx3). }
  pose proof (weaken _ _ total) as W_type.
  pose proof (weaken _ _ source) as S_type.
  pose proof (weaken _ _ target) as X_type.
  pose proof (weaken _ _ el_total) as E_type.
  pose proof (weaken _ _ p_type) as p'_type.
  pose proof (weaken _ _ d_type) as d'_type.
  pose proof (weaken _ _ f_type) as f'_type.
  pose proof (pull_typed _ _ _ _ _ _ _ checked E_type S_type X_type p'_type d'_type) as pull_type.
  apply equality_type_formation_at_last_gap.
  - now apply unary_type.
  - apply object_arrow_typed; try assumption.
    pose proof (variable_derivable Σ _ 0 A2 ctx3 eq_refl) as comparison.
    unfold A2, Inv1 in comparison. unfold wk_ty at 1 in comparison.
    rewrite ren_ty_as_sub, ConeSubstitution.subst_eqT in comparison.
    rewrite PullbackFormation.pull_substitution in comparison.
    rewrite <- !ConeSubstitution.ren_as_sub in comparison.
    change (derivable Σ (j_tm (A2 :: A1 :: A0 :: Γ) (var 0)
      (eqT star (wk 1 (wk 2 W)) (pull (wk 1 (wk 2 E)) (wk 1 (wk 2 S))
        (wk 1 (wk 2 X)) (wk 1 (wk 2 p)) (wk 1 (wk 2 d)))))) in comparison.
    now rewrite !wk_add in comparison.
  - apply into_pull_typed; try assumption.
    + exact (variable_derivable Σ _ 2 A0 ctx3 eq_refl).
    + pose proof (variable_derivable Σ _ 1 A1 ctx3 eq_refl) as comparison.
      unfold A1 in comparison. unfold wk_ty at 1 in comparison.
      rewrite ren_ty_as_sub, ConeSubstitution.subst_eqT in comparison.
      change (derivable Σ (j_tm (A2 :: A1 :: A0 :: Γ) (var 1)
        (eqT (maps [sub (fun n => var (2 + n)) (wk 1 W)] (sub (fun n => var (2 + n)) (wk 1 X)))
          (sub (fun n => var (2 + n)) (thenm (wk 1 W) (wk 1 E) (wk 1 X) (var 0) (wk 1 p)))
          (sub (fun n => var (2 + n)) (thenm (wk 1 W) (wk 1 S) (wk 1 X) (wk 1 f) (wk 1 d)))))) in comparison.
      rewrite !PasteSubstitution.subst_thenm, <- !ConeSubstitution.ren_as_sub in comparison.
      change (derivable Σ (j_tm (A2 :: A1 :: A0 :: Γ) (var 1)
        (eqT (maps [wk 2 (wk 1 W)] (wk 2 (wk 1 X)))
          (thenm (wk 2 (wk 1 W)) (wk 2 (wk 1 E)) (wk 2 (wk 1 X)) (var 2) (wk 2 (wk 1 p)))
          (thenm (wk 2 (wk 1 W)) (wk 2 (wk 1 S)) (wk 2 (wk 1 X)) (wk 2 (wk 1 f)) (wk 2 (wk 1 d)))))) in comparison.
      rewrite !wk_add in comparison.
      exact comparison.
Qed.

Local Lemma family_ok_after_field es A r N F :
  family_ok es [] None N F ->
  family_ok (field A r :: es) [] None (wk 1 N) (wk_fam 1 F).
Proof.
  intro family. inversion family; subst; [| |contradiction].
  - assert (raise : forall t, over_ctx (total entry_size (es ++ [])) t ->
        over_ctx (total entry_size ((field A r :: es) ++ [])) (wk 1 t)).
    { intros t [t0 <-]. exists t0. now rewrite wk_add. }
    unfold wk_fam. cbn [tr_fam]. apply family_over.
    + now apply raise.
    + apply Forall_map. eapply Forall_impl; eassumption.
    + now rewrite length_map.
  - rewrite app_nil_r in H. apply family_el. rewrite app_nil_r.
    exact (el_of_shifted_present [field A r] es i F H).
Qed.

Local Lemma el_projections_weakened es i F j :
  el_of es i = Some F ->
  fam_total (wk_fam j F) = wk j (fam_total F) /\
  fam_map (wk_fam j F) = wk j (fam_map F).
Proof.
  intro found.
  assert (placed : star_term es [] None (itself (var i) F)) by
    (apply itself_ok, family_el; now rewrite app_nil_r).
  destruct (star_term_weakened_projections _ _ _ _ placed j) as [total [project _]].
  now split.
Qed.

Local Lemma ordinary_family_data es N F :
  family_ok es [] None N F -> exists v s G, F = Fam v s G /\ length G = fib_size.
Proof.
  intro family. inversion family; subst; [now eauto 8| |contradiction].
  unfold el_of in H. destruct (locate (es ++ []) i) as [[[[a e] b] j]|]; [|discriminate].
  destruct a as [|a [|a' rest]], e; try discriminate; destruct a; try discriminate;
    try destruct a'; try discriminate; injection H as <-.
  all: do 3 eexists; split; [reflexivity|unfold vs; now rewrite length_map, length_seq].
Qed.

Local Lemma family_parts_typed Σ Γ es N F :
  family_ok es [] None N F ->
  Forall (derivable Σ) (families_ok Γ (family_data N F)) ->
  derivable Σ (j_tm Γ (fam_total F) star) /\
  derivable Σ (j_tm Γ (fam_map F) (maps [fam_total F] N)).
Proof.
  intros family premises. destruct (ordinary_family_data _ _ _ family) as (v & s & G & -> & _).
  change (Forall (derivable Σ)
    (map (fun i => j_tm Γ (part_of G i) (fib_ty_at v s N G i)) (seq 0 fib_size) ++ [])) in premises.
  rewrite app_nil_r, Forall_map, Forall_forall in premises.
  exact (conj (premises 0 (or_introl eq_refl)) (premises 1 (or_intror (or_introl eq_refl)))).
Qed.

Theorem bundled_family_value_typed Σ Γ es sources N F t :
  definitions_ok Σ -> family_ok es [] None N F ->
  Forall (derivable Σ) (families_ok Γ (family_data N F)) ->
  derivable Σ (j_tm Γ N star) ->
  Forall (fun X => derivable Σ (j_tm Γ X star)) sources ->
  derivable Σ (j_tm Γ t (maps sources N)) ->
  let w := bundled_family_value sources N F t in
  derivable Σ (j_tm Γ (val_source w) star) /\
  derivable Σ (j_tm Γ (val_total w) star) /\
  derivable Σ (j_tm Γ (val_map w) (maps [val_total w] (val_source w))).
Proof.
  intros checked family parts N_type source_types t_type w.
  pose proof (term_context _ _ _ _ N_type) as context.
  pose proof (ordered_tensor_signature_formed Σ Γ sources checked context source_types) as signature.
  pose proof (generated_structure_typed Σ Γ First _ signature) as generated.
  change (derivable Σ (j_args Γ [gen (ordered_tensor_signature sources) 1; val_source w]
    [maps (map (wk 1) sources) (var 0); star])) in generated.
  apply SubstitutionJudgment.arguments_ext_iff in generated as [generated _].
  apply SubstitutionJudgment.arguments_ext_iff in generated as [_ S_type].
  pose proof (bundle_multimap_typed Σ Γ sources N t checked source_types N_type t_type) as bundled.
  destruct (family_parts_typed Σ Γ es N F family parts) as [total_F p_F].
  split; [exact S_type|]. split.
  - exact (pull_typed _ _ _ _ _ _ _ checked total_F S_type N_type p_F bundled).
  - exact (Logic.proj1 (pull_second_projection_and_cell_typed _ _ _ _ _ _ _
      checked total_F S_type N_type p_F bundled)).
Qed.

Local Lemma family_data_after_field Σ Γ es A N F :
  definitions_ok Σ -> family_ok es [] None N F -> derivable Σ (j_ctx (A :: Γ)) ->
  Forall (derivable Σ) (families_ok Γ (family_data N F)) ->
  Forall (derivable Σ) (families_ok (A :: Γ) (family_data (wk 1 N) (wk_fam 1 F))).
Proof.
  intros checked family context premises.
  assert (weaken : forall v s G, length G = fib_size ->
    Forall (derivable Σ) (families_ok Γ [Fibration N v s G]) ->
    Forall (derivable Σ) (families_ok (A :: Γ) [Fibration (wk 1 N) v s (map (wk 1) G)])).
  { intros v s G width old.
    change (Forall (derivable Σ) (map (fun i => j_tm (A :: Γ) (part_of (map (wk 1) G) i)
      (fib_ty_at v s (wk 1 N) (map (wk 1) G) i)) (seq 0 fib_size) ++ [])).
    rewrite app_nil_r. apply Forall_map, Forall_forall. intros i inside.
    assert (typed : derivable Σ (j_tm Γ (part_of G i) (fib_ty_at v s N G i))).
    { eapply Forall_forall; [exact old|].
      change (In (j_tm Γ (part_of G i) (fib_ty_at v s N G i))
        (map (fun i => j_tm Γ (part_of G i) (fib_ty_at v s N G i)) (seq 0 fib_size) ++ [])).
      rewrite app_nil_r. apply in_map_iff. exists i. now split. }
    pose proof (weaken_typed_term_aligned Σ Γ [A] _ _ checked context typed) as weakened.
    change (derivable Σ (j_tm (A :: Γ) (wk 1 (part_of G i)) (wk_ty 1 (fib_ty_at v s N G i)))) in weakened.
    unfold wk_ty in weakened. rewrite ren_ty_as_sub, fib_ty_at_substitution in weakened by exact width.
    rewrite <- !ConeSubstitution.ren_as_sub in weakened.
    assert (parts : sub_args (fun n => var (1 + n)) G = map (wk 1) G).
    { unfold sub_args. apply map_ext. intro t. symmetry. apply wk_as_sub. }
    rewrite parts in weakened.
    assert (same : part_of (map (wk 1) G) i = wk 1 (part_of G i)).
    { unfold part_of. rewrite <- (map_nth (wk 1) G (var 0)), (nth_indep _ (var 0) (wk 1 (var 0)));
      [reflexivity|rewrite length_map; unfold fib_size in width; lia]. }
    now rewrite same. }
  destruct (ordinary_family_data _ _ _ family) as (v & s & G & -> & width).
  now apply weaken.
Qed.

Local Lemma over_value_extends_context Σ Γ es w r i v s G R :
  definitions_ok Σ ->
  declared es = (maps [val_source w] (var i), R, 0) ->
  el_of es i = Some (Fam v s G) -> star_term es [] None w ->
  let Δ := sg_ctx es ++ Γ in
  derivable Σ (j_tm Δ (val_source w) star) ->
  derivable Σ (j_tm Δ (var i) star) ->
  derivable Σ (j_tm Δ (fam_total (Fam v s G)) star) ->
  derivable Σ (j_tm Δ (val_total w) star) ->
  derivable Σ (j_tm Δ (var 0) (maps [val_source w] (var i))) ->
  derivable Σ (j_tm Δ (fam_map (Fam v s G)) (maps [fam_total (Fam v s G)] (var i))) ->
  derivable Σ (j_tm Δ (val_map w) (maps [val_total w] (val_source w))) ->
  derivable Σ (j_ctx (sg_ctx (over_value w r :: es) ++ Γ)).
Proof.
  intros checked declaration found placed Δ source target E W d p f.
  pose proof (sort_operation_context _ _ _ _ _ _ _ _ _ checked source target E W d p f) as formed.
  cbn zeta in formed. unfold Δ in formed.
  cbn [sg_ctx entry_size seq rev map app Nat.add]. cbn [part_ty]. rewrite declaration.
  unfold target_fam. cbn [target_of view output base_of]. rewrite found.
  destruct (star_term_weakened_projections _ _ _ _ placed 0) as [w0 _].
  destruct (star_term_weakened_projections _ _ _ _ placed 1) as (w1 & f1 & s1).
  destruct (star_term_weakened_projections _ _ _ _ placed 2) as (w2 & _ & s2).
  destruct (star_term_weakened_projections _ _ _ _ placed 3) as (w3 & f3 & s3).
  destruct (el_projections_weakened _ _ _ 0 found) as [e0 _].
  destruct (el_projections_weakened _ _ _ 1 found) as [e1 p1].
  destruct (el_projections_weakened _ _ _ 2 found) as [e2 p2].
  destruct (el_projections_weakened _ _ _ 3 found) as [e3 p3].
  rewrite w0, !wk_zero, w1, f1, s1, w2, s2, w3, f3, s3.
  rewrite e0, !wk_zero, e1, p1, e2, p2, e3, p3.
  replace (i + 1) with (1 + i) by lia.
  replace (i + 2) with (2 + i) by lia.
  replace (i + 3) with (3 + i) by lia.
  exact formed.
Qed.

Lemma bundled_family_total_record_at_prefix es sources records i N F t :
  family_ok es [] None N F ->
  let A := maps [ordered_tensor_source sources] (var i) in
  recorded (field A [bundled_cutoff records] :: es)
    (val_total (wkv 1 (bundled_family_value sources N F t))) (Some (length es)).
Proof.
  intros family A.
  assert (placed : star_term es [] None (bundled_family_value sources N F t)) by now apply pulled_ok.
  destruct (star_term_weakened_projections _ _ _ _ placed 1) as [total _].
  rewrite total. split; [cbn; lia|].
  replace (length (field A [bundled_cutoff records] :: es) - length es) with 1 by (cbn [length]; lia).
  now exists (val_total (bundled_family_value sources N F t)).
Qed.

Local Lemma ordinary_el_layout es i F :
  proj_of es i = None -> el_of es i = Some F ->
  exists later earlier v s,
    es = later ++ el v s :: carrier :: earlier /\
    i = total entry_size later + fib_size /\
    F = Fam v s (vs (total entry_size later) fib_size).
Proof.
  intros no_proj found. unfold el_of, proj_of, locate in *.
  destruct (locate_ [] es i) as [[[[a e] b] j]|] eqn:location; [|discriminate].
  destruct a as [|a0 a]; [now destruct e|].
  destruct a0, e; try discriminate found; try discriminate no_proj.
  all: try solve [destruct a as [|head tail]; [discriminate found|destruct head; discriminate found]].
  injection found as <-.
  destruct (locate_decomposition _ _ _ _ _ _ _ location) as (layout & small & width).
  cbn [rev] in layout. cbn [app] in layout. symmetry in layout.
  change (es = (rev a ++ [el v s]) ++ carrier :: b) in layout.
  rewrite <- app_assoc in layout. cbn [app] in layout.
  assert (j = 0) by (cbn [entry_size] in small; lia). subst j.
  set (k := total entry_size (rev a)).
  assert (offset : i = k + fib_size).
  { unfold k. rewrite reversed_entry_width.
    cbn [total entry_size] in width. lia. }
  exists (rev a), b, v, s. repeat split; try assumption.
  rewrite offset. now replace (k + fib_size - fib_size) with k by lia.
Qed.

Local Lemma el_typing_from_signature_context Σ Γ es i F :
  derivable Σ (j_ctx (sg_ctx es ++ Γ)) ->
  proj_of es i = None -> el_of es i = Some F ->
  derivable Σ (j_tm (sg_ctx es ++ Γ) (fam_total F) star) /\
  derivable Σ (j_tm (sg_ctx es ++ Γ) (fam_map F) (maps [fam_total F] (var i))).
Proof.
  intros context no_proj found.
  destruct (ordinary_el_layout es i F no_proj found) as (later & earlier & v & s & layout & -> & ->).
  set (k := total entry_size later).
  assert (suffix : skipn k (sg_ctx es) = sg_ctx (el v s :: carrier :: earlier)).
  { rewrite layout. exact (signature_context_suffix later (el v s :: carrier :: earlier)). }
  assert (lookup : forall j A, nth_error (sg_ctx (el v s :: carrier :: earlier)) j = Some A ->
      nth_error (sg_ctx es ++ Γ) (k+j) = Some A).
  { intros m A located. rewrite nth_error_app1.
    - now rewrite <- nth_error_skipn, suffix.
    - apply nth_error_Some. rewrite <- nth_error_skipn, suffix, located. discriminate. }
  rewrite RelativeElAtCut.el_total_of_indexed_data.
  assert (projection_index : fam_map (Fam v s (vs k fib_size)) = var (k+6)).
  { unfold fam_map, part_of, vs. change (nth 6 (map var (seq k 8)) (var 0) = var (k+6)).
    rewrite map_nth, seq_nth by lia. reflexivity. }
  rewrite projection_index. split.
  + exact (variable_derivable Σ _ (k+7) star context (lookup 7 star eq_refl)).
  + pose proof (variable_derivable Σ _ (k+6) (maps [var 0] (var 1)) context
      (lookup 6 _ eq_refl)) as typed.
    change (derivable Σ (j_tm (sg_ctx es ++ Γ) (var (k+6))
      (maps [var (1 + (k+6) + 0)] (var (1 + (k+6) + 1))))) in typed.
    replace (1 + (k+6) + 0) with (k+7) in typed by lia.
    replace (1 + (k+6) + 1) with (k+fib_size) in typed by (unfold fib_size; lia).
    exact typed.
Qed.

Theorem bundled_family_operation_formed Σ Γ es sources records i N F t v s G total_record :
  definitions_ok Σ ->
  placed FirstOnly [] [] None (Sg First es) ->
  first_signature_over Σ Γ es ->
  Forall (cov es [] None) sources ->
  Forall2 (recorded es) sources records ->
  carrier_at es i -> proj_of es i = None -> el_of es i = Some (Fam v s G) ->
  let Δ := sg_ctx es ++ Γ in
  family_ok es [] None N F -> family_sign F = Some (v, s) ->
  Forall (derivable Σ) (families_ok Δ (family_data N F)) ->
  derivable Σ (j_tm Δ N star) ->
  Forall (fun X => derivable Σ (j_tm Δ X star)) sources ->
  derivable Σ (j_tm Δ t (maps sources N)) ->
  let A := maps [ordered_tensor_source sources] (var i) in
  recorded (field A [bundled_cutoff records] :: es)
    (val_total (wkv 1 (bundled_family_value sources N F t))) total_record ->
  first_signature_over Σ Γ (bundled_family_operation es sources records i N F t total_record).
Proof.
  intros checked ordinary prefix places records_ok carrier no_proj el Δ family sign
    family_parts N_type source_types t_type A total_record_ok.
  inversion prefix as [? _ premises]; subst. clear prefix.
  inversion ordinary as [m vis hid bz P entries full closed_prefix]; subst.
  set (S := ordered_tensor_source sources) in *.
  set (r := bundled_cutoff records) in *.
  set (prefix := field A [r] :: es) in *.
  set (w := bundled_family_value sources N F t) in *.
  set (entry_w := wkv 1 w) in *.
  destruct (el_typing_from_signature_context Σ Γ es i (Fam v s G) (Forall_inv premises) no_proj el)
    as [E_type p_type].
  assert (target_type : derivable Σ (j_tm Δ (var i) star)).
  { apply (variable_derivable Σ Δ i star); [exact (Forall_inv premises)|].
    unfold Δ. rewrite nth_error_app1.
    - now apply AmbientOperationFormation.signature_carrier_binding.
    - apply nth_error_Some. now rewrite AmbientOperationFormation.signature_carrier_binding. }
  destruct (bundled_family_value_typed Σ Δ es sources N F t checked family family_parts
    N_type source_types t_type) as (S_type & total_w & map_w).
  assert (field_context : derivable Σ (j_ctx (A :: Δ))) by
    (apply reflexivity_context_extend, unary_type; assumption).
  assert (el_shift : el_of prefix (1 + i) = Some (wk_fam 1 (Fam v s G))).
  { exact (el_of_shifted_present [field A [r]] es i (Fam v s G) el). }
  assert (raised : family_ok prefix [] None (wk 1 N) (wk_fam 1 F)).
  { now apply family_ok_after_field. }
  assert (entry_value_ok : star_term prefix [] None entry_w).
  { change (star_term prefix [] None
      (pulled (wk 1 S) (wk 1 (bundle_multimap sources N t)) (wk 1 N) (wk_fam 1 F))).
    now apply pulled_ok. }
  assert (declared_shape : declared prefix = (maps [val_source entry_w] (var (1 + i)), [r], 0)) by reflexivity.
  assert (field_ok : entry_ok FirstOnly [] [] None es (field A [r])).
  { apply ok_field; [exact closed_prefix|exact I| | |now intros _].
    - constructor; [now apply ordered_tensor_source_recorded|constructor].
    - apply between_first; [reflexivity|rewrite app_nil_r|exact carrier].
      constructor; [now apply ordered_tensor_source_covariant|constructor]. }
  assert (over_ok : entry_ok FirstOnly [] [] None prefix (over_value entry_w total_record)).
  { eapply ok_over_value with (X := 1 + i) (v := v) (s := s) (G := map (wk 1) G).
    - discriminate.
    - now exists w.
    - exact no_proj.
    - rewrite declared_shape. split; [reflexivity|exact el_shift].
    - now rewrite app_nil_r.
    - right. unfold entry_w, wkv, w. cbn [bundled_family_value wk_value tr_value value_sign].
      change (family_sign (wk_fam 1 F) = Some (v, s)).
      destruct (ordinary_family_data _ _ _ family) as (v' & s' & J & -> & _).
      exact sign.
    - exact total_record_ok. }
  constructor.
  - apply ordinary_signature, placed_sg.
    + exact (more_entries _ _ _ _ _ _ (more_entries _ _ _ _ _ _ entries field_ok) over_ok).
    + now repeat constructor.
    + exact I.
  - change (Forall (derivable Σ)
      (j_ctx (sg_ctx (over_value entry_w total_record :: prefix) ++ Γ) ::
        families_ok (A :: Δ) (family_data (wk 1 N) (wk_fam 1 F)) ++ entry_premises Γ es)).
    constructor.
    2: apply Forall_app; split; [now apply (family_data_after_field Σ Δ es A)|exact (Forall_inv_tail premises)].
    assert (placed_w : star_term es [] None w) by now apply pulled_ok.
    destruct (star_term_weakened_projections _ _ _ _ placed_w 1) as (total_w_shift & map_w_shift & _).
    destruct (el_projections_weakened _ _ _ 1 el) as [total_E_shift map_E_shift].
    eapply (over_value_extends_context Σ Γ prefix entry_w total_record (1 + i) v s (map (wk 1) G) [r]);
      [exact checked|exact declared_shape|exact el_shift|exact entry_value_ok| | | | | | |].
    + exact (weaken_typed_term_aligned Σ Δ [A] _ _ checked field_context S_type).
    + exact (weaken_typed_term_aligned Σ Δ [A] _ _ checked field_context target_type).
    + change (derivable Σ (j_tm (A :: Δ) (fam_total (wk_fam 1 (Fam v s G))) star)).
      rewrite total_E_shift. exact (weaken_typed_term_aligned Σ Δ [A] _ _ checked field_context E_type).
    + change (derivable Σ (j_tm (A :: Δ) (val_total (wkv 1 w)) star)).
      rewrite total_w_shift. exact (weaken_typed_term_aligned Σ Δ [A] _ _ checked field_context total_w).
    + exact (variable_derivable Σ (A :: Δ) 0 A field_context eq_refl).
    + change (derivable Σ (j_tm (A :: Δ) (fam_map (wk_fam 1 (Fam v s G)))
        (maps [fam_total (wk_fam 1 (Fam v s G))] (var (1+i))))).
      rewrite total_E_shift, map_E_shift.
      exact (weaken_typed_term_aligned Σ Δ [A] _ _ checked field_context p_type).
    + change (derivable Σ (j_tm (A :: Δ) (val_map (wkv 1 w))
        (maps [val_total (wkv 1 w)] (wk 1 S)))).
      rewrite total_w_shift, map_w_shift.
      exact (weaken_typed_term_aligned Σ Δ [A] _ _ checked field_context map_w).
Qed.
