(* A slice whose source is an ambient object with a displayed ambient map to
   the core. The raw grammar can witness the source with an unrecorded Fam.
   The checker can recover only an El or a structure from a total object. *)
From CaTTExp.Checker Require Import Check.
From CaTTExp.Facts Require Import PlaceChecks Presupposition SourceMap SourceSubstitution StructureSourceWeakening.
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

Local Lemma ambient_source_and_projection : lies_over [] Z prefix (wk 2 A) (wk 2 h).
Proof.
  apply (lies_value [] Z prefix (itself C (Fam Cocart After [A; A; A; A; A; A; h; A]))).
  - apply itself_ok, family_over.
    + exists C. apply wk_zero.
    + assert (fixed : forall t, over_ctx 0 t) by (intros t; exists t; apply wk_zero).
      repeat constructor; apply fixed.
    + reflexivity.
  - reflexivity.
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

Local Lemma ambient_slice_checker_rejects fuel :
  sliced_b fuel [] Z [] body = false.
Proof.
  destruct fuel as [|fuel]; [reflexivity|].
  change ((match lies_b fuel [] Z prefix (wk 2 A), lies_b fuel [] Z prefix (var 1) with
    | Some q, Some q' => eqtm (wk 3 h) (wk 1 q)
    | _, _ => false
    end) && sliced_b fuel [] Z [] prefix = false).
  now rewrite ambient_source_has_no_decoded_projection.
Qed.

Theorem ambient_projection_checker_rejects fuel :
  term_b fuel [] [] None value_over_core = false.
Proof.
  destruct fuel as [|fuel]; [reflexivity|].
  change ((cov_b fuel [] [] None Z || false) && placed_b fuel FirstOnly [] [] (Some Z) Psi
    && over_core_b Z body && sliced_b fuel [] Z [] body = false).
  now rewrite ambient_slice_checker_rejects, andb_false_r.
Qed.

Local Definition empty_signature := Sg First [].
Local Definition motive := eqT star (gen Psi 0) (gen Psi 0).

Theorem ambient_projection_raw_naturality :
  derivable [] (j_natural ambient empty_signature motive).
Proof.
  eapply derive; [eapply (r_natural [] _ _ _ ([] ++ []))|constructor].
  eapply (natural_values _ (val_source value_over_core) (val_total value_over_core)
    (val_total value_over_core) None None [] []); [reflexivity| | |exact I].
  all: apply (value_itself _ value_over_core); [exact ambient_projection_raw_term|].
  all: exists (val_source value_over_core); apply wk_zero.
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
      exact (placement None).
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

Local Lemma ambient_projection_only_candidate :
  value_witnesses [] ambient (gen Psi 0) = [direct_value value_over_core].
Proof. vm_compute. reflexivity. Qed.

Theorem ambient_projection_no_naturality_premises fuel :
  natural_premises_from fuel ambient empty_signature motive
    (fun vis => value_witnesses vis ambient) = [].
Proof.
  assert (failed : witness_at fuel [] (gen Psi 0) (direct_value value_over_core) = None).
  {
    unfold witness_at. rewrite ambient_projection_checker_rejects, andb_false_r.
    reflexivity.
  }
  unfold natural_premises_from.
  cbn [empty_signature sg_mor entries total dummies repeat app base_type
       motive eqT last_gap eq_ view base_of faces gap_of set_gap inputs length ty_of fold_left base_ty of_maps_b andb equality_of].
  rewrite ambient_projection_only_candidate. cbn [flat_map].
  now rewrite failed.
Qed.

Theorem ambient_projection_naturality_refused fuel :
  run [] (S fuel) [] (j_natural ambient empty_signature motive) =
  side_fails (j_natural ambient empty_signature motive).
Proof.
  cbn [run]. unfold natural_premises.
  now rewrite ambient_projection_no_naturality_premises.
Qed.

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
