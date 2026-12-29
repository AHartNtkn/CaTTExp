(* A displayed ambient map fixes an exact demand. A raw placement
   witness can still claim it without any recorded fibration evidence. *)
From CaTTExp.Checker Require Import Check SliceWitnesses RecursiveSliceWitnesses.
From CaTTExp.Facts Require Import CoreFormation DemandedProjectionProvenance Equality PlaceChecks Presupposition ProductProjectionTyping
  SignatureScope SliceWitnesses SourceMap SourceSubstitution StructureSourceWeakening TypedRenaming.
From CaTTExp.Facts Require Import PlacesAmbientOrdinaryComma PullbackOriginComplete PullbackWitnesses
  SliceProjectionSteps.
From CaTTExp.Kernel Require Import Rules.

Local Definition ambient := [maps [var 1] (core (var 0)); star; star].
Local Definition A := var 2.
Local Definition Z := var 1.
Local Definition h := var 0.
Local Definition C := core Z.
Local Definition prefix := [proj (wk 1 C); carrier].
Local Lemma prefix_carrier : carrier_at prefix 1.
Proof. exact (carrier_at_prefix [proj (wk 1 C)] []). Qed.

Local Definition field_type := maps [wk 2 A] (var 1).
Local Definition body := [over (wk 3 h); field field_type [None]] ++ prefix.
Local Definition Psi := Sg First body.
Local Definition value_over_core := structure Z Psi.

Local Lemma placement bz : placed FirstOnly [] [] bz Psi.
Proof.
  apply placed_sg.
  - unfold Psi, body, prefix.
    apply more_entries.
    + apply more_entries.
      * apply more_entries.
        -- apply more_entries; [constructor|constructor; exact I].
        -- apply ok_proj; [discriminate|].
           apply fixed_over. exists C. reflexivity.
      * apply ok_field.
        -- exact I.
        -- exact I.
        -- constructor; [|constructor].
           exists A. reflexivity.
        -- apply between_first; [reflexivity| |exact prefix_carrier].
           constructor; [|constructor].
           apply cov_fixed, fixed_over. exists A. reflexivity.
        -- intros _. split; [exact I|reflexivity].
    + apply ok_over; [discriminate|discriminate|apply over_last_sound; reflexivity].
  - repeat constructor.
  - reflexivity.
Qed.

Local Lemma ambient_raw_value_projection Z0 vis S_ q :
  let k := total entry_size vis in
  lies_over [] Z0 vis (wk k S_) (wk k q).
Proof.
  apply (lies_value [] Z0 vis
    (itself (core Z0) (Fam Cocart After [S_; S_; S_; S_; S_; S_; q; S_]))).
  - apply itself_ok, family_over.
    + exists (core Z0). apply wk_zero.
    + assert (fixed : forall t, over_ctx 0 t) by (intros t; exists t; apply wk_zero).
      repeat (first [apply Forall_cons; [apply fixed|] | apply Forall_nil]).
    + reflexivity.
  - reflexivity.
Qed.

Local Lemma ambient_source_and_projection : lies_over [] Z prefix (wk 2 A) (wk 2 h).
Proof. exact (ambient_raw_value_projection Z prefix A h). Qed.

Example an_ambient_map_has_raw_placement_without_checked_provenance :
  lies_over [] Z prefix (wk 2 A) (wk 2 h) /\
  recursive_demanded_projection 4 (checks_at 8) [] Z prefix (wk 2 A) (wk 2 h) = false.
Proof. split; [exact ambient_source_and_projection|vm_compute; reflexivity]. Qed.

Theorem source_only_projection_cannot_be_complete (project : tm -> option tm) :
  ~ (forall S_ q, lies_over [] Z [] S_ q -> project S_ = Some q).
Proof.
  intro complete.
  pose proof (ambient_raw_value_projection Z [] A (var 0)) as first.
  pose proof (ambient_raw_value_projection Z [] A (var 1)) as second.
  change (lies_over [] Z [] (wk 0 A) (wk 0 (var 0))) in first.
  change (lies_over [] Z [] (wk 0 A) (wk 0 (var 1))) in second.
  rewrite !wk_zero in first, second.
  specialize (complete _ _ first) as first_result.
  specialize (complete _ _ second) as second_result.
  rewrite first_result in second_result. discriminate second_result.
Qed.

Local Lemma lies_over_carrier : lies_over [] Z prefix (var 1) (var 0).
Proof.
  refine (lies_carrier [] Z prefix 0 (maps [var 0] (wk 1 C)) prefix_carrier eq_refl _).
  change (maps [var 1] (wk 1 (wk 1 C)) = maps [var 1] (wk 2 C)).
  now rewrite wk_add.
Qed.

Local Lemma slice_condition : sliced [] Z [] body.
Proof.
  unfold body. change (sliced [] Z [] (over (wk 3 h) :: field field_type [None] :: prefix)).
  apply sliced_first with (Xs := [wk 2 A]) (i := 1) (q := wk 2 h) (q' := var 0).
  - unfold prefix. apply sliced_carrier; [constructor|]. now left.
  - reflexivity.
  - exact prefix_carrier.
  - rewrite app_nil_r. apply over_one, ambient_source_and_projection.
  - rewrite app_nil_r. apply lies_over_carrier.
  - change (wk 3 h = wk 1 (wk 2 h)). now rewrite wk_add.
Qed.

Theorem raw_ambient_comparison_recovers_projection previous :
  first_comparison_b (displayed_list_projection_b (raw_demanded_projection previous))
    [] Z [] prefix field_type (wk 3 h) = true.
Proof.
  apply (recover_raw_ambient_unary_comparison previous [] Z [] prefix field_type
    (wk 3 h) (wk 2 A) 1 (wk 2 h) (var 0)).
  - reflexivity.
  - exact prefix_carrier.
  - rewrite app_nil_r. exact lies_over_carrier.
  - change (wk 3 h = wk 1 (wk 2 h)). now rewrite wk_add.
  - exists C. apply wk_zero.
  - exists A. reflexivity.
  - exists h. reflexivity.
Qed.

Example ambient_slice_checker_requires_a_recorded_projection :
  sliced_b 3 [] Z [] body = false.
Proof. vm_compute. reflexivity. Qed.

Theorem ambient_projection_raw_term : star_term [] [] None value_over_core.
Proof.
  unfold value_over_core. apply structure_ok with (m := FirstOnly).
  - reflexivity.
  - left. apply cov_fixed, fixed_over. exists Z. apply wk_zero.
  - exact (placement (Some Z)).
  - reflexivity.
  - exact slice_condition.
Qed.

Local Lemma ambient_source_has_no_decoded_projection fuel :
  lies_b fuel [] Z prefix (wk 2 A) = None.
Proof. now destruct fuel. Qed.

Example ambient_projection_checker_requires_a_recorded_value :
  term_b 5 [] [] None value_over_core = false /\
  term_b 7 [] [] None value_over_core = false.
Proof. vm_compute. now split. Qed.

Local Definition empty_signature := Sg First [].
Local Definition motive := eqT star (gen Psi 0) (gen Psi 0).

Local Definition motive_data_over_core :=
  let w := motive_direct value_over_core in
  displayed_families [C] None w w.

Local Lemma ambient_motive_value_ok :
  motive_value_ok [] C (motive_direct value_over_core).
Proof.
  split; [exact ambient_projection_raw_term|].
  change (unwk 1 (wk 1 C) = C). apply unwk_wk.
Qed.

Theorem ambient_projection_raw_naturality :
  derivable [] (j_tm ambient C star) ->
  derivable [] (j_tm ambient (gen Psi 0) star) ->
  derivable [] (j_natural ambient empty_signature motive motive_data_over_core).
Proof.
  intros base total. eapply derive; [apply r_natural|].
  - apply displayed_values.
    + constructor; [exists C; apply wk_zero|constructor].
    + exact ambient_motive_value_ok.
    + exact ambient_motive_value_ok.
    + exact I.
    + exact I.
    + exact I.
    + left. reflexivity.
  - change (Forall (derivable [])
      [j_tm ambient C star; j_tm ambient (gen Psi 0) star; j_tm ambient (gen Psi 0) star]).
    constructor; [exact base|].
    constructor; [exact total|].
    now constructor.
Qed.

(* Formation of the actual types only uses the ordinary projection h and
   the entries of Ψ. No fibration witness from slicing occurs in [sg_ok]. *)
Theorem ambient_projection_formation_when_context_forms :
  derivable [] (j_ctx (sg_ctx (entries Psi) ++ ambient)) ->
  derivable [] (j_tm ambient (gen Psi 0) star).
Proof.
  intros context. eapply derive.
  - apply r_tm. reflexivity.
  - constructor.
    + eapply derive; [apply r_side|constructor].
      apply ordinary_signature. exact (placement None).
    + constructor; [exact context|constructor].
Qed.

Theorem displayed_projection_has_its_type :
  derivable [] (j_ctx ambient) ->
  derivable [] (j_tm ambient h (maps [A] C)).
Proof.
  intros context. eapply (derive [] _ [j_ctx ambient]).
  - apply r_tm.
    change (Some ([j_ctx ambient], maps [A] (wk 1 (core (var 0)))) =
      Some ([j_ctx ambient], maps [A] C)).
    now rewrite StructureSourceWeakening.core_weakening.
  - now constructor.
Qed.

Example ambient_projection_requires_evidence_in_the_naturality_side_check :
  natural_b 20 empty_signature motive motive_data_over_core = false.
Proof. vm_compute. reflexivity. Qed.

Theorem ambient_projection_motive_forms_when_context_forms :
  derivable [] (j_ctx (sg_ctx (entries Psi) ++ ambient)) ->
  derivable [] (j_ty ambient motive).
Proof.
  intro context.
  pose proof (ambient_projection_formation_when_context_forms context) as object_typed.
  pose proof (context_suffix [] _ _ context) as ambient_context.
  change (derivable [] (j_ty ambient (cell Eq 0 star (gen Psi 0) (gen Psi 0)))).
  eapply derive; [apply r_cell|].
  constructor.
  - eapply derive; [apply r_star|now constructor].
  - constructor; [exact object_typed|].
    constructor; [exact object_typed|].
    constructor; [|constructor].
    eapply derive; [apply r_side|constructor].
    split; [discriminate|now split].
Qed.

Example el_total_is_a_place_but_only_the_carrier_is_at_index_eight :
  is_place [el Cocart After; carrier] 7 /\
  ~ carrier_at [el Cocart After; carrier] 7 /\
  carrier_at [el Cocart After; carrier] 8.
Proof.
  split; [discriminate|]. split.
  - intro located. apply is_carrier_iff in located. discriminate.
  - exact (carrier_at_prefix [el Cocart After] []).
Qed.

Local Lemma extend_context Gamma T :
  derivable [] (j_ty Gamma T) -> derivable [] (j_ctx (T :: Gamma)).
Proof. intro typed. eapply derive; [apply r_ext|now constructor]. Qed.

Local Lemma fresh_object_type Gamma :
  derivable [] (j_ctx Gamma) -> derivable [] (j_ctx (star :: Gamma)).
Proof.
  intro formed. apply extend_context. eapply derive; [apply r_star|now constructor].
Qed.

Local Lemma unary_map_type Gamma S_ T :
  derivable [] (j_ctx Gamma) ->
  derivable [] (j_tm Gamma S_ star) ->
  derivable [] (j_tm Gamma T star) ->
  derivable [] (j_ty Gamma (maps [S_] T)).
Proof.
  intros formed source target.
  eapply derive; [apply r_maps|].
  constructor; [exact formed|].
  constructor; [exact target|].
  constructor; [exact source|constructor].
Qed.

Local Lemma ambient_context_forms : derivable [] (j_ctx ambient).
Proof.
  assert (objects : derivable [] (j_ctx [star; star])).
  { do 2 apply fresh_object_type. eapply derive; [apply r_empty|constructor]. }
  apply extend_context, unary_map_type; [exact objects| |].
  - now apply (variable_derivable [] _ 1 star).
  - apply core_typed; [constructor|]. now apply (variable_derivable [] _ 0 star).
Qed.

Local Lemma ambient_core_forms : derivable [] (j_tm ambient C star).
Proof.
  apply core_typed; [constructor|].
  apply (variable_derivable [] _ 1 star); [exact ambient_context_forms|reflexivity].
Qed.

Local Lemma ambient_full_context_forms :
  derivable [] (j_ctx (sg_ctx (entries Psi) ++ ambient)).
Proof.
  set (under_p := maps [var 0] (wk 1 C) :: star :: ambient).
  set (under_d := field_type :: under_p).
  assert (carrier_context : derivable [] (j_ctx (star :: ambient))).
  { now apply fresh_object_type, ambient_context_forms. }
  assert (projection_context : derivable [] (j_ctx under_p)).
  { apply extend_context, unary_map_type; [exact carrier_context| |].
    - now apply (variable_derivable [] _ 0 star).
    - unfold C. rewrite StructureSourceWeakening.core_weakening. apply core_typed; [constructor|].
      now apply (variable_derivable [] _ 2 star). }
  assert (operation_context : derivable [] (j_ctx under_d)).
  { apply extend_context, unary_map_type; [exact projection_context| |].
    - now apply (variable_derivable [] _ 4 star).
    - now apply (variable_derivable [] _ 1 star). }
  assert (source : derivable [] (j_tm under_d (wk 3 A) star)).
  { now apply (variable_derivable [] _ 5 star). }
  assert (target : derivable [] (j_tm under_d (wk 3 C) star)).
  { unfold C. rewrite StructureSourceWeakening.core_weakening. apply core_typed; [constructor|].
    now apply (variable_derivable [] _ 4 star). }
  assert (carrier : derivable [] (j_tm under_d (var 2) star)).
  { now apply (variable_derivable [] _ 2 star). }
  assert (operation : derivable [] (j_tm under_d (var 0) (maps [wk 3 A] (var 2)))).
  { apply (variable_derivable [] _ 0 field_type); [exact operation_context|reflexivity]. }
  pose proof (wk_add 2 1 C) as weaken_projection.
  change (wk 2 (wk 1 C) = wk 3 C) in weaken_projection.
  assert (projection : derivable [] (j_tm under_d (var 1) (maps [var 2] (wk 3 C)))).
  { rewrite <- weaken_projection.
    apply (variable_derivable [] _ 1 (maps [var 0] (wk 1 C))); [exact operation_context|reflexivity]. }
  assert (displayed : derivable [] (j_tm under_d (wk 3 h) (maps [wk 3 A] (wk 3 C)))).
  { assert (same : wk 3 C = wk 4 (core (var 0))).
    { unfold C. transitivity (core (var 4)).
      - exact (StructureSourceWeakening.core_weakening 3 (var 1)).
      - symmetry. exact (StructureSourceWeakening.core_weakening 4 (var 0)). }
    rewrite same. apply (variable_derivable [] _ 3 (maps [var 1] (core (var 0))));
      [exact operation_context|reflexivity]. }
  assert (composite : derivable [] (j_tm under_d
    (thenm (wk 3 A) (var 2) (wk 3 C) (var 0) (var 1)) (maps [wk 3 A] (wk 3 C)))).
  { now apply thenm_typed. }
  change (derivable [] (j_ctx (cell Eq 1 (maps [wk 3 A] (wk 2 (wk 1 C)))
    (thenm (wk 3 A) (var 2) (wk 2 (wk 1 C)) (var 0) (var 1)) (wk 3 h) :: under_d))).
  rewrite weaken_projection.
  apply extend_context. eapply derive; [apply r_cell|].
  constructor; [now apply unary_map_type|].
  constructor; [exact composite|].
  constructor; [exact displayed|].
  constructor; [|constructor].
  eapply derive; [apply r_side|constructor].
  split; [discriminate|now repeat constructor].
Qed.

Definition ambient_projection_naturality_judgment :=
  j_natural ambient empty_signature motive motive_data_over_core.

Theorem ambient_projection_naturality_derivable :
  derivable [] ambient_projection_naturality_judgment.
Proof.
  apply ambient_projection_raw_naturality; [apply ambient_core_forms|].
  now apply ambient_projection_formation_when_context_forms, ambient_full_context_forms.
Qed.

(* Keep a full naturality comparison whose ambient projection is the
   canonical projection of the core. The bare map above has the same
   guards but no recorded family. *)
Definition canonical_projection_naturality_judgment :=
  let es := over (wk 3 (id_ob C)) :: field (maps [wk 2 C] (var 1)) [None] :: prefix in
  let P := Sg First es in
  let W := gen P 0 in
  let w := motive_direct (structure Z P) in
  j_natural ambient empty_signature (eqT star W W) (displayed_families [C] None w w).

(* The two descriptions have identical entries, but their projections use
   distinct generators. The canonical core gives a known projection, while a
   bare ambient object and map do not. *)
Local Definition symmetric_family := Fam Cocart After (repeat (var 0) fib_size).
Local Definition symmetric_star_comma_at S_ :=
  star_comma_sg false S_ S_ symmetric_family None S_ symmetric_family (Some 1).
Local Definition symmetric_demand_at S_ p flip :=
  let P := symmetric_star_comma_at S_ in
  thenm (gen P 0) S_ (core_at prefix Z) (gen P (comma_leg flip)) p.
Local Definition symmetric_object := core_at prefix Z.
Local Definition symmetric_star_comma := symmetric_star_comma_at symmetric_object.
Local Definition symmetric_demand := symmetric_demand_at symmetric_object (id_ob symmetric_object).

Example recursive_star_comma_does_not_supply_an_ambient_family flip :
  let S_ := wk (total entry_size prefix) A in
  let q := wk (total entry_size prefix) h in
  recursive_demanded_projection 1 no_signature_checks [] Z prefix
    (gen (symmetric_star_comma_at S_) 0) (symmetric_demand_at S_ q flip) = false.
Proof. destruct flip; vm_compute; reflexivity. Qed.

Example old_star_comma_decoder_chooses_the_first_leg :
  star_comma_args symmetric_star_comma symmetric_object =
    Some (false, symmetric_object, symmetric_family, None, symmetric_object, symmetric_family).
Proof. vm_compute. reflexivity. Qed.

Example recursive_demand_needs_the_star_comma_step flip :
  recursive_demanded_projection 0 no_signature_checks [] Z prefix (gen symmetric_star_comma 0)
    (symmetric_demand flip) = false.
Proof. destruct flip; vm_compute; reflexivity. Qed.

Example the_first_star_comma_leg_does_not_match_the_other_demand :
  displayed_star_comma_projection_b (recursive_demanded_projection 0 no_signature_checks)
    [] Z prefix false symmetric_star_comma (symmetric_demand true) = false.
Proof. vm_compute. reflexivity. Qed.

Example recursive_demand_checks_both_star_comma_legs flip :
  recursive_demanded_projection 1 no_signature_checks [] Z prefix (gen symmetric_star_comma 0)
    (symmetric_demand flip) = true.
Proof. destruct flip; vm_compute; reflexivity. Qed.

Example standalone_disk_reads_the_lifted_projection flip :
  let source := with_disk flip (var 1) 0 in
  let projection := disk_proj flip (var 1) 0 (core_at prefix Z) (var 0) in
  recursive_demanded_projection 0 no_signature_checks [] Z prefix source projection = false /\
  recursive_demanded_projection 1 no_signature_checks [] Z prefix source projection = true.
Proof. destruct flip; vm_compute; now split. Qed.

Example an_undisplayed_disk_list_projection_is_constructed :
  select_list_projection
    (select_carrier_source_projection (recursive_demanded_projection 0 no_signature_checks) [] Z prefix)
    Z prefix [var 1; disk 0] = Some (list_proj false (var 1) 0 (core_at prefix Z) (var 0)).
Proof. vm_compute. reflexivity. Qed.

Local Definition hidden_pull_entries := [el Cocart After; carrier].
Local Definition hidden_pull_carrier := var fib_size.
Local Definition hidden_pull_family :=
  match el_of hidden_pull_entries fib_size with
  | Some F => F
  | None => Fam Cocart After []
  end.
Local Definition inner_pull :=
  pulled (core hidden_pull_carrier) (Core.incl hidden_pull_carrier) hidden_pull_carrier hidden_pull_family.
Local Definition outer_pull :=
  pulled (core hidden_pull_carrier) (id_ob (core hidden_pull_carrier)) (core hidden_pull_carrier) (Val inner_pull).

Local Lemma same_term_b t : eqtm t t = true.
Proof. now apply eqtm_eq. Qed.

Local Lemma different_terms_b t u : t <> u -> eqtm t u = false.
Proof.
  intro different. destruct (eqtm t u) eqn:same; [|reflexivity].
  now apply eqtm_eq in same.
Qed.

Local Lemma unwk_zero_here t : unwk 0 t = t.
Proof. pose proof (unwk_wk 0 t) as same. now rewrite wk_zero in same. Qed.

Local Lemma no_family_at_hidden_core E p :
  displayed_family_origin hidden_pull_entries (core hidden_pull_carrier) E p = None.
Proof. reflexivity. Qed.

Local Lemma no_structure_at_pull_projection previous P :
  displayed_structure_origin previous hidden_pull_entries hidden_pull_carrier
    (core hidden_pull_carrier) (gen P 0) (gen P 2) = None.
Proof.
  unfold displayed_structure_origin. rewrite PullbackOriginComplete.core_arg_complete.
  unfold exact_value_origin.
  assert (different : eqtm (gen P 2) (gen P 1) = false)
    by (apply different_terms_b; discriminate).
  cbn [val_map]. now rewrite different, andb_false_r.
Qed.

Local Lemma hidden_el_projection_is_found :
  displayed_family_origin hidden_pull_entries hidden_pull_carrier
    (fam_total hidden_pull_family) (fam_map hidden_pull_family) = Some hidden_pull_family.
Proof.
  unfold displayed_family_origin, hidden_pull_carrier.
  assert (known : el_of hidden_pull_entries fib_size = Some hidden_pull_family) by reflexivity.
  now rewrite known, !same_term_b.
Qed.

(* Expose one search step using the displayed pullback arguments. *)
Local Lemma hidden_core_pullback_step fuel f N F :
  let X := core hidden_pull_carrier in
  let w := pulled X f N F in
  recover_value_origin (S fuel) no_signature_checks hidden_pull_entries hidden_pull_carrier
    (val_source w) (val_total w) (val_map w) =
  match recover_family_origin (recover_value_origin fuel no_signature_checks)
    hidden_pull_entries hidden_pull_carrier N (fam_total F) (fam_map F) with
  | Some G => exact_value_origin X (val_total w) (val_map w) (pulled X f N G)
  | None => None
  end.
Proof.
  intros X w.
  set (P := pull_sg (fam_total F) X N (fam_map F) f).
  change (recover_value_origin (S fuel) no_signature_checks hidden_pull_entries hidden_pull_carrier
    X (gen P 0) (gen P 2) =
    match recover_family_origin (recover_value_origin fuel no_signature_checks)
      hidden_pull_entries hidden_pull_carrier N (fam_total F) (fam_map F) with
    | Some G => exact_value_origin X (gen P 0) (gen P 2) (pulled X f N G)
    | None => None
    end).
  cbn [recover_value_origin]. unfold X.
  rewrite no_family_at_hidden_core, no_structure_at_pull_projection.
  subst P. now rewrite PullbackOriginComplete.displayed_pullback_args_complete, !same_term_b.
Qed.

Local Lemma hidden_core_pullback_at_zero P :
  recover_value_origin 0 no_signature_checks hidden_pull_entries hidden_pull_carrier
    (core hidden_pull_carrier) (gen P 0) (gen P 2) = None.
Proof.
  cbn [recover_value_origin].
  now rewrite no_family_at_hidden_core, no_structure_at_pull_projection.
Qed.

Local Lemma inner_pull_origin_at_fuel fuel :
  recover_value_origin fuel no_signature_checks hidden_pull_entries hidden_pull_carrier
    (val_source inner_pull) (val_total inner_pull) (val_map inner_pull) =
    match fuel with 0 => None | S _ => Some inner_pull end.
Proof.
  unfold inner_pull. destruct fuel as [|fuel].
  - apply hidden_core_pullback_at_zero.
  - rewrite hidden_core_pullback_step.
    unfold recover_family_origin. rewrite hidden_el_projection_is_found.
    apply PullbackWitnesses.exact_value_origin_complete; reflexivity.
Qed.

Local Lemma outer_pull_origin_after_inner fuel :
  recover_value_origin (S fuel) no_signature_checks hidden_pull_entries hidden_pull_carrier
    (val_source outer_pull) (val_total outer_pull) (val_map outer_pull) =
    match fuel with 0 => None | S _ => Some outer_pull end.
Proof.
  unfold outer_pull. rewrite hidden_core_pullback_step.
  unfold recover_family_origin. rewrite no_family_at_hidden_core.
  cbn [fam_total fam_map].
  replace (recover_value_origin fuel no_signature_checks hidden_pull_entries hidden_pull_carrier
    (core hidden_pull_carrier) (val_total inner_pull) (val_map inner_pull))
    with (match fuel with 0 => None | S _ => Some inner_pull end)
    by (symmetry; exact (inner_pull_origin_at_fuel fuel)).
  destruct fuel; [reflexivity|].
  apply PullbackWitnesses.exact_value_origin_complete; reflexivity.
Qed.

Example pulled_val_projection_uses_the_displayed_inner_pull :
  recursive_demanded_projection 1 no_signature_checks hidden_pull_entries hidden_pull_carrier []
    (val_total outer_pull) (val_map outer_pull) = false /\
  recursive_demanded_projection 2 no_signature_checks hidden_pull_entries hidden_pull_carrier []
    (val_total outer_pull) (val_map outer_pull) = true.
Proof.
  split.
  - assert (direct : direct_demanded_projection no_signature_checks hidden_pull_entries hidden_pull_carrier []
        (val_total outer_pull) (val_map outer_pull) = false).
    { set (P := pull_sg (fam_total (Val inner_pull)) (core hidden_pull_carrier)
        (core hidden_pull_carrier) (fam_map (Val inner_pull)) (id_ob (core hidden_pull_carrier))).
      change (direct_demanded_projection no_signature_checks hidden_pull_entries hidden_pull_carrier []
        (gen P 0) (gen P 2) = false).
      unfold direct_demanded_projection, demanded_projection, core_at.
      cbn [app total].
      rewrite wk_zero.
      assert (different_total : eqtm (gen P 0) (core hidden_pull_carrier) = false).
      { apply different_terms_b. intro same.
        apply (f_equal (fun t => match t with gen Q _ => length (entries Q) | _ => 0 end)) in same.
        discriminate same. }
      assert (different_leg : eqtm (gen P 2) (gen P 1) = false).
      { apply different_terms_b. intro same.
        apply (f_equal (fun t => match t with gen _ j => j | _ => 0 end)) in same.
        discriminate same. }
      now rewrite different_total, different_leg. }
    assert (value : demanded_value_projection_b 1 no_signature_checks hidden_pull_entries hidden_pull_carrier []
        (val_total outer_pull) (val_map outer_pull) = false).
    { unfold demanded_value_projection_b. cbn [total]. rewrite !unwk_zero_here.
      change ((match recover_value_origin 1 no_signature_checks hidden_pull_entries hidden_pull_carrier
        (val_source outer_pull) (val_total outer_pull) (val_map outer_pull) with
        | Some w => eqtm (val_total outer_pull) (wk 0 (val_total w)) &&
                    eqtm (val_map outer_pull) (wk 0 (val_map w))
        | None => false
        end) = false).
      now rewrite outer_pull_origin_after_inner. }
    cbn [recursive_demanded_projection]. rewrite direct, value. reflexivity.
  - cbn [recursive_demanded_projection]. apply orb_true_iff. right.
    apply orb_true_iff. left.
    unfold demanded_value_projection_b. cbn [total]. rewrite !unwk_zero_here.
    change ((match recover_value_origin 2 no_signature_checks hidden_pull_entries hidden_pull_carrier
      (val_source outer_pull) (val_total outer_pull) (val_map outer_pull) with
      | Some w => eqtm (val_total outer_pull) (wk 0 (val_total w)) &&
                  eqtm (val_map outer_pull) (wk 0 (val_map w))
      | None => false
      end) = true).
    now rewrite outer_pull_origin_after_inner, !wk_zero, !same_term_b.
Qed.

Example nested_pullback_recovers_an_actual_value :
  recover_value_origin 2 no_signature_checks hidden_pull_entries hidden_pull_carrier
    (core hidden_pull_carrier) (val_total outer_pull) (val_map outer_pull) = Some outer_pull.
Proof. exact (outer_pull_origin_after_inner 1). Qed.

(* This signature admits its structural generator and a distinct comma
   projection. A visible map keeps it out of the ambient projection case. *)
Local Definition overlapping_base := core top.
Local Definition overlapping_visible := [field (maps [overlapping_base] top) [None]].
Local Definition overlapping_structure :=
  comma_ob_sg false 1 overlapping_base overlapping_base top (bang overlapping_base) (var 0).
Local Definition overlapping_comma_projection :=
  thenm (gen overlapping_structure 0) overlapping_base overlapping_base
    (gen overlapping_structure (comma_leg false)) (id_ob overlapping_base).

Local Lemma overlap_core_at :
  core_at overlapping_visible top = overlapping_base.
Proof.
  change (wk 1 (core top) = core top).
  rewrite StructureSourceWeakening.core_weakening. reflexivity.
Qed.

Local Lemma overlap_different_from_core :
  eqtm (gen overlapping_structure 0) overlapping_base = false.
Proof.
  apply different_terms_b. intro same.
  apply (f_equal (fun t => match t with gen P _ => length (entries P) | _ => 0 end)) in same.
  discriminate same.
Qed.

(* Changing the visible comma map would leave an ambient signature fixed. *)
Local Lemma overlap_uses_visible_map : ~ over_ctx 1 (gen overlapping_structure 0).
Proof.
  intro ambient.
  set (f := fun i => var (S (i - 1))).
  pose proof (PlacesAmbientOrdinaryComma.sub_over_ctx_unchanged 1 f _
    ltac:(intros [|i] bound; [inversion bound|]; unfold f; simpl; now rewrite Nat.sub_0_r)
    ambient) as same.
  unfold overlapping_structure in same. rewrite comma_gen_substitution in same.
  pose proof (f_equal (fun t => match t with gen P _ => P | _ => Sg First [] end) same) as shapes.
  cbn beta iota in shapes.
  destruct (PlacesAmbientOrdinaryComma.comma_ob_sg_same_orientation
    _ _ _ _ _ _ _ _ _ _ _ _ _ shapes) as (_ & _ & _ & _ & _ & arrow).
  change (f 0 = var 0) in arrow. discriminate arrow.
Qed.

Local Lemma overlap_not_ambient : over_last 1 (gen overlapping_structure 0) = false.
Proof.
  destruct (over_last _ _) eqn:ambient; [|reflexivity].
  apply over_last_iff in ambient. now apply overlap_uses_visible_map in ambient.
Qed.

Local Lemma overlap_closed_data :
  fixed_in_b overlapping_visible [] overlapping_base = true /\
  fixed_in_b overlapping_visible [] top = true /\
  fixed_in_b overlapping_visible [] (bang overlapping_base) = true.
Proof.
  split; [|split]; apply over_last_iff.
  - exists overlapping_base. exact overlap_core_at.
  - now exists top.
  - exists (bang overlapping_base).
    change (lft top_sg [wk 1 overlapping_base] 0 = lft top_sg [overlapping_base] 0).
    pose proof overlap_core_at as stable.
    change (wk 1 overlapping_base = overlapping_base) in stable.
    now rewrite stable.
Qed.

Local Lemma first_comma_selected previous hid Z vis P q :
  eqtm (gen P 0) (core_at vis Z) = false ->
  over_last (total entry_size vis) (gen P 0) = false ->
  lies_comma_test previous hid Z vis P (gen P 0) false = Some q ->
  lies_step previous hid Z vis (gen P 0) = Some q.
Proof.
  intros different visible selected. unfold lies_step.
  now rewrite different, visible, selected.
Qed.

Example first_projection_prefers_the_comma_on_an_overlapping_structure :
  lies_b 20 [] top overlapping_visible (gen overlapping_structure 0) =
    Some overlapping_comma_projection /\
  eqtm overlapping_comma_projection (gen overlapping_structure 1) = false.
Proof.
  split; [|apply different_terms_b; discriminate].
  assert (previous_core : check_lies (checks_at 19) [] top overlapping_visible overlapping_base =
    Some (id_ob overlapping_base)).
  { change (lies_step (checks_at 18) [] top overlapping_visible overlapping_base = Some (id_ob overlapping_base)).
    unfold lies_step. now rewrite overlap_core_at, same_term_b. }
  assert (comma_found : lies_comma_test (checks_at 19) [] top overlapping_visible
    overlapping_structure (gen overlapping_structure 0) false = Some overlapping_comma_projection).
  { unfold lies_comma_test.
    assert (decoded : comma_args false overlapping_structure =
      Some (1, overlapping_base, overlapping_base, top, bang overlapping_base, var 0))
      by apply SliceWitnesses.comma_args_complete.
    rewrite decoded. cbn [forallb].
    destruct overlap_closed_data as (fixed_core & fixed_top & fixed_bang).
    rewrite fixed_core, fixed_top, fixed_bang. cbn [andb orb].
    unfold lies_leg, overlapping_comma_projection. now rewrite previous_core, overlap_core_at. }
  change (lies_step (checks_at 19) [] top overlapping_visible (gen overlapping_structure 0) =
    Some overlapping_comma_projection).
  apply first_comma_selected.
  - rewrite overlap_core_at. apply overlap_different_from_core.
  - exact overlap_not_ambient.
  - exact comma_found.
Qed.

(* The recovered total must agree after the visible prefix is restored. *)
Local Lemma visible_total_has_no_value_projection fuel previous hid Z vis E p :
  ~ over_ctx (total entry_size vis) E ->
  demanded_value_projection_b fuel previous hid Z vis E p = false.
Proof.
  intro visible. unfold demanded_value_projection_b.
  destruct (recover_value_origin fuel previous hid Z (core Z)
    (unwk (total entry_size vis) E) (unwk (total entry_size vis) p)) as [w|]; [|reflexivity].
  assert (different : eqtm E (wk (total entry_size vis) (val_total w)) = false).
  { apply different_terms_b. intro same.
    apply visible. exists (val_total w). now symmetry. }
  now rewrite different.
Qed.

Local Lemma structural_demand_needs_placement Z vis P :
  ~ over_ctx (total entry_size vis) (gen P 0) ->
  eqtm (gen P 0) (core_at vis Z) = false ->
  recursive_demanded_projection 0 no_signature_checks [] Z vis (gen P 0) (gen P 1) = false.
Proof.
  intros visible different. cbn [recursive_demanded_projection].
  rewrite visible_total_has_no_value_projection by exact visible.
  unfold direct_demanded_projection, demanded_projection.
  cbn [andb orb check_lies no_signature_checks].
  rewrite different. unfold structure_projection_b.
  cbn [check_placed check_sliced no_signature_checks].
  now rewrite !andb_false_r.
Qed.

Example exact_structure_projection_uses_the_current_slice_checks :
  recursive_demanded_projection 0 no_signature_checks [] top overlapping_visible
    (gen overlapping_structure 0) (gen overlapping_structure 1) = false /\
  recursive_demanded_projection 0 (checks_at 20) [] top overlapping_visible
    (gen overlapping_structure 0) (gen overlapping_structure 1) = true.
Proof.
  split.
  - apply structural_demand_needs_placement.
    + exact overlap_uses_visible_map.
    + rewrite overlap_core_at. apply overlap_different_from_core.
  - apply recursive_demanded_projection_recovers_structure.
    + reflexivity.
    + vm_compute. reflexivity.
    + vm_compute. reflexivity.
Qed.

Local Lemma nested_pullback_is_a_value :
  star_term [] hidden_pull_entries (Some hidden_pull_carrier) outer_pull.
Proof.
  apply pulled_ok.
  assert (inner_placed : star_term [] hidden_pull_entries (Some hidden_pull_carrier) inner_pull).
  { apply pulled_ok, family_el. reflexivity. }
  pose proof (family_value [] hidden_pull_entries (Some hidden_pull_carrier) inner_pull
    ltac:(discriminate) inner_placed) as family.
  cbn [total] in family.
  now rewrite wk_zero, SignatureScope.wk_value_zero in family.
Qed.

Local Lemma nested_pullback_total_is_fixed :
  fixed [] hidden_pull_entries (Some hidden_pull_carrier) (val_total outer_pull).
Proof.
  pose proof (fixed_total [] hidden_pull_entries (Some hidden_pull_carrier) outer_pull
    ltac:(discriminate) nested_pullback_is_a_value) as placed.
  cbn [total] in placed. now rewrite wk_zero in placed.
Qed.

Local Definition nested_value_carrier_prefix :=
  [proj (wk 1 (core hidden_pull_carrier)); carrier].
Local Definition nested_value_comma_with_map flip q :=
  comma_ob_sg flip 1 (wk 2 (val_total outer_pull)) (var 1)
    (wk 2 (val_source outer_pull)) q (var 0).
Local Definition nested_value_comma flip :=
  nested_value_comma_with_map flip (wk 2 (val_map outer_pull)).

Local Lemma nested_value_comma_is_a_carrier_source flip :
  from_carrier [] hidden_pull_entries (Some hidden_pull_carrier)
    nested_value_carrier_prefix (gen (nested_value_comma flip) 0).
Proof.
  unfold nested_value_comma, nested_value_comma_with_map. apply from_XN.
  - exact (carrier_at_prefix [proj (wk 1 (core hidden_pull_carrier))] []).
  - apply Nat.le_refl.
  - exact (fixed_total nested_value_carrier_prefix hidden_pull_entries (Some hidden_pull_carrier)
      outer_pull ltac:(discriminate) nested_pullback_is_a_value).
  - exact (fixed_core nested_value_carrier_prefix hidden_pull_entries hidden_pull_carrier).
  - exact (fixed_map_total nested_value_carrier_prefix hidden_pull_entries (Some hidden_pull_carrier)
      outer_pull ltac:(discriminate) nested_pullback_is_a_value).
Qed.

Local Lemma nested_pullback_is_eventually_fixed vis :
  exists bound, forall fuel, bound <= fuel ->
    fixed_b fuel vis hidden_pull_entries (Some hidden_pull_carrier)
      (wk (total entry_size vis) (val_total outer_pull)) = true.
Proof.
  apply (fixed_b_eventually_recovers_pullback hidden_pull_entries hidden_pull_carrier vis
    (core hidden_pull_carrier) (id_ob (core hidden_pull_carrier))
    (core hidden_pull_carrier) (Val inner_pull)).
  - exact nested_pullback_is_a_value.
  - exists 0. intros fuel _. exists hidden_pull_family. exact hidden_el_projection_is_found.
Qed.

Example nested_value_comma_is_eventually_checked flip :
  exists bound, forall fuel, bound <= fuel ->
    from_b fuel [] hidden_pull_entries (Some hidden_pull_carrier)
      nested_value_carrier_prefix (gen (nested_value_comma flip) 0) = true.
Proof.
  unfold nested_value_comma, nested_value_comma_with_map.
  apply (ordinary_from_b_eventually_recovers_value hidden_pull_entries hidden_pull_carrier
    [] nested_value_carrier_prefix outer_pull flip 1 1 (var 0)).
  - exact (carrier_at_prefix [proj (wk 1 (core hidden_pull_carrier))] []).
  - apply Nat.le_refl.
  - exact nested_pullback_is_a_value.
  - exists 0. intros fuel _. exists hidden_pull_family. exact hidden_el_projection_is_found.
  - apply nested_pullback_is_eventually_fixed.
  - exists 1. intros [|fuel] enough; [now inversion enough|].
    change (fixed_step (checks_at fuel) fuel nested_value_carrier_prefix hidden_pull_entries
      (Some hidden_pull_carrier) (wk 2 (core hidden_pull_carrier)) = true).
    unfold fixed_step. apply orb_true_iff. right. apply andb_true_iff. split.
    + apply over_last_iff. now exists (core hidden_pull_carrier).
    + rewrite unwk_wk. apply orb_true_iff. left. now apply eqtm_eq.
Qed.

(* A point of the hidden El carrier keeps the executable pullback fixture
   small while the outer family still depends on a displayed inner pull. *)
Local Definition hidden_point_entries :=
  field (maps [top] hidden_pull_carrier) [None] :: hidden_pull_entries.
Local Definition hidden_point_carrier := var (S fib_size).
Local Definition hidden_point_family := wk_fam 1 hidden_pull_family.
Local Definition inner_point_pull :=
  pulled top (var 0) hidden_point_carrier hidden_point_family.
Local Definition outer_point_pull :=
  pulled top (id_ob top) top (Val inner_point_pull).
Local Definition point_pull_comma flip q :=
  comma_ob_sg flip 1 (wk 1 (val_total outer_point_pull)) (var 0)
    top q (bang (var 0)).

Example nested_pullback_requires_the_recursive_total_path :
  value_of_total hidden_point_entries (val_total outer_point_pull) = None /\
  fixed_b 2 [] hidden_point_entries (Some hidden_point_carrier) (val_total outer_point_pull) = false /\
  fixed_b 3 [] hidden_point_entries (Some hidden_point_carrier) (val_total outer_point_pull) = true.
Proof. vm_compute. now repeat split. Qed.

Example nested_value_comma_uses_the_displayed_fixed_map flip :
  let P := point_pull_comma flip (wk 1 (val_map outer_point_pull)) in
  from_b 3 [] hidden_point_entries (Some hidden_point_carrier) [carrier] (gen P 0) = false /\
  from_b 4 [] hidden_point_entries (Some hidden_point_carrier) [carrier] (gen P 0) = true.
Proof. destruct flip; vm_compute; now split. Qed.

Example nested_value_comma_rejects_a_different_map :
  let P := point_pull_comma false (wk 1 (fam_map hidden_point_family)) in
  from_b 4 [] hidden_point_entries (Some hidden_point_carrier) [carrier] (gen P 0) = false.
Proof. vm_compute. reflexivity. Qed.

(* The base family has no recorded origin. Recognizing the outer pullback
   also needs the family witness, even when its two displayed maps are fixed. *)
Local Definition unrecorded_total := wk (total entry_size hidden_pull_entries) (var 0).
Local Definition unrecorded_projection := bang unrecorded_total.
Local Definition unrecorded_family :=
  Fam Cocart After [unrecorded_total; unrecorded_total; unrecorded_total;
    unrecorded_total; unrecorded_total; unrecorded_total;
    unrecorded_projection; unrecorded_total].
Local Definition unrecorded_pull :=
  pulled (core hidden_pull_carrier) (bang (core hidden_pull_carrier)) top unrecorded_family.

Example unrecorded_pull_still_has_a_raw_projection :
  lies_over hidden_pull_entries hidden_pull_carrier []
    (val_total unrecorded_pull) (val_map unrecorded_pull).
Proof.
  rewrite <- (wk_zero (val_total unrecorded_pull)), <- (wk_zero (val_map unrecorded_pull)).
  apply (lies_value hidden_pull_entries hidden_pull_carrier [] unrecorded_pull).
  - apply pulled_ok, family_over.
    + apply over_last_iff. vm_compute. reflexivity.
    + assert (total_fixed : over_ctx (total entry_size ([] ++ hidden_pull_entries)) unrecorded_total)
        by now exists (var 0).
      assert (map_fixed : over_ctx (total entry_size ([] ++ hidden_pull_entries)) unrecorded_projection)
        by (apply over_last_iff; vm_compute; reflexivity).
      repeat (constructor; [assumption|]). constructor.
    + reflexivity.
  - reflexivity.
Qed.

Local Lemma unrecorded_family_origin_is_absent fuel previous :
  recover_value_origin fuel previous hidden_pull_entries hidden_pull_carrier top unrecorded_total
    unrecorded_projection = None.
Proof. destruct fuel; reflexivity. Qed.

Example unrecorded_pull_never_has_a_recovered_value fuel previous :
  recover_value_origin fuel previous hidden_pull_entries hidden_pull_carrier
    (val_source unrecorded_pull) (val_total unrecorded_pull) (val_map unrecorded_pull) = None.
Proof.
  unfold unrecorded_pull at 1 2 3.
  cbn [val_source val_total val_map].
  change (recover_value_origin fuel previous hidden_pull_entries hidden_pull_carrier
    (core hidden_pull_carrier)
    (gen (pull_sg unrecorded_total (core hidden_pull_carrier) top unrecorded_projection
      (bang (core hidden_pull_carrier))) 0)
    (gen (pull_sg unrecorded_total (core hidden_pull_carrier) top unrecorded_projection
      (bang (core hidden_pull_carrier))) 2) = None).
  destruct fuel; cbn [recover_value_origin].
  all: rewrite no_family_at_hidden_core, no_structure_at_pull_projection.
  - reflexivity.
  - rewrite PullbackOriginComplete.displayed_pullback_args_complete, !same_term_b.
    unfold recover_family_origin.
    now rewrite unrecorded_family_origin_is_absent.
Qed.

Example unrecorded_pull_is_refused_as_a_value_and_as_fixed :
  demanded_value_projection_b 4 no_signature_checks hidden_pull_entries hidden_pull_carrier []
    (val_total unrecorded_pull) (val_map unrecorded_pull) = false /\
  fixed_b 6 [] hidden_pull_entries (Some hidden_pull_carrier) (val_total unrecorded_pull) = false.
Proof. vm_compute. now split. Qed.
