(* Tensor sources in a last signature are notation for ordered inputs. *)
From Stdlib Require Import List Lia.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ContractionReflexivityTyping JudgmentPresentations
  LastCommaCovariance OrderedTensorBeta OrderedTensorSources PartSourceArity
  PlaceChecks PlacesAmbientSyntax PlacesSound Presupposition SimultaneousWhiskArguments
  SimultaneousWhiskDiskSyntax SimultaneousWhiskTyping SourceSubstitution TypedSliceProjectionSources.
Import ListNotations.

Local Definition tensor_source_plug sources := [Some (sources, ordered_tensor_generator sources)].

Definition flatten_tensor_source sources A t :=
  whisk (tensor_source_plug sources) None (Cel (view A) t).

Definition flatten_tensor_type sources A :=
  ty_of (hom_of (flatten_tensor_source sources A (var 0))).

(* The records on the flattened list are those supplied for its individual slots. *)
Definition flatten_last_tensor_field sources A records :=
  field (flatten_tensor_type sources A) records.

Lemma flatten_tensor_type_boundary sources A Z :
  of_maps A -> base_type A = ([ordered_tensor_source sources], Z) ->
  of_maps (flatten_tensor_type sources A) /\
  base_type (flatten_tensor_type sources A) = (sources, Z).
Proof.
  intros maps_type boundary.
  pose proof (map_type_base A maps_type) as base.
  rewrite boundary in base.
  unfold flatten_tensor_type, flatten_tensor_source.
  destruct (view A) as [B g fs]. cbn [base_of] in base. subst B.
  pose proof (simultaneous_whisk_base [ordered_tensor_source sources] Z g fs
    (tensor_source_plug sources) (var 0)) as (maps_flat & flat).
  cbn [tensor_source_plug flat_ins] in flat. now rewrite app_nil_r in flat.
Qed.

Lemma flatten_tensor_source_gap sources A Z t :
  of_maps A -> base_type A = ([ordered_tensor_source sources], Z) ->
  gap_of (hom_of (flatten_tensor_source sources A t)) =
    match faces (view A), gap_of (view A) with
    | [], _ | _, 0 => 0
    | _, S _ => length sources
    end.
Proof.
  intros maps_type boundary.
  pose proof (map_type_base A maps_type) as base. rewrite boundary in base.
  unfold flatten_tensor_source. destruct (view A) as [B g fs]. cbn [base_of] in base. subst B.
  rewrite whisk_disk_exact by reflexivity.
  destruct fs as [|f rest], g as [|[|g]]; try reflexivity;
    change (length (sources ++ []) = length sources); now rewrite app_nil_r.
Qed.

Local Lemma flatten_tensor_type_instance sources A t :
  of_maps A -> ty_of (hom_of (flatten_tensor_source sources A t)) = flatten_tensor_type sources A.
Proof.
  intro maps_type. pose proof (map_type_base A maps_type) as base.
  unfold flatten_tensor_type, flatten_tensor_source.
  destruct (view A) as [B g fs]. cbn [base_of] in base. subst B.
  destruct (base_type A). now rewrite !whisk_disk_exact by reflexivity.
Qed.

Local Lemma typed_tensor_source_plug Σ Γ sources :
  definitions_ok Σ -> derivable Σ (j_ctx Γ) ->
  Forall (fun S_ => derivable Σ (j_tm Γ S_ star)) sources ->
  typed_input_plugs Σ Γ [ordered_tensor_source sources] (tensor_source_plug sources).
Proof.
  intros checked context typed. unfold tensor_source_plug. constructor.
  - exact typed.
  - now apply ordered_tensor_generator_typed.
  - constructor.
Qed.

Theorem flatten_tensor_type_formed Σ Γ sources A Z :
  definitions_ok Σ -> of_maps A -> base_type A = ([ordered_tensor_source sources], Z) ->
  Forall (fun S_ => derivable Σ (j_tm Γ S_ star)) sources ->
  derivable Σ (j_ty Γ A) -> derivable Σ (j_ty Γ (flatten_tensor_type sources A)).
Proof.
  intros checked maps_type boundary typed formed.
  pose proof (map_type_base A maps_type) as base. rewrite boundary in base.
  pose proof (SimultaneousWhiskTyping.formed_type_view Σ Γ A formed) as view_type.
  pose proof (SimultaneousWhiskTyping.formed_view_gap Σ Γ A formed) as gap.
  pose proof (typed_tensor_source_plug Σ Γ sources checked (type_context Σ Γ A formed) typed) as plugs.
  unfold flatten_tensor_type, flatten_tensor_source. rewrite <- view_type in formed.
  destruct (view A) as [B g fs]. cbn [base_of] in base. subst B.
  exact (simultaneous_whisk_type_formed Σ Γ _ Z g fs _ _ checked gap plugs formed).
Qed.

Theorem flatten_tensor_source_typed Σ Γ sources A Z t :
  definitions_ok Σ -> of_maps A -> base_type A = ([ordered_tensor_source sources], Z) ->
  Forall (fun S_ => derivable Σ (j_tm Γ S_ star)) sources ->
  derivable Σ (j_ty Γ A) -> derivable Σ (j_tm Γ t A) ->
  derivable Σ (j_tm Γ (term (flatten_tensor_source sources A t)) (flatten_tensor_type sources A)).
Proof.
  intros checked maps_type boundary typed formed term_typed.
  pose proof (map_type_base A maps_type) as base. rewrite boundary in base.
  pose proof (SimultaneousWhiskTyping.formed_type_view Σ Γ A formed) as view_type.
  pose proof (SimultaneousWhiskTyping.formed_view_gap Σ Γ A formed) as gap.
  pose proof (typed_tensor_source_plug Σ Γ sources checked (type_context Σ Γ A formed) typed) as plugs.
  rewrite <- (flatten_tensor_type_instance sources A t maps_type).
  unfold flatten_tensor_source. rewrite <- view_type in formed, term_typed.
  destruct (view A) as [B g fs]. cbn [base_of] in base. subst B.
  exact (Logic.proj2 (simultaneous_whisk_typed Σ Γ _ Z g fs _ t checked gap plugs formed term_typed)).
Qed.

Theorem flatten_last_tensor_field_placed vis hid bz es Ks Y Ks' A Z records :
  let sources := Ks ++ Y :: Ks' in
  closed es -> of_maps A -> base_type A = ([ordered_tensor_source sources], Z) ->
  Forall (fixed (es ++ vis) hid bz) Ks -> from_carrier vis hid bz es Y ->
  Forall (fixed (es ++ vis) hid bz) Ks' -> cov (es ++ vis) hid bz Z -> not_total es Z ->
  Forall2 (recorded es) sources records ->
  (el_of es (target_of (flatten_tensor_type sources A)) <> None ->
    star_type (flatten_tensor_type sources A) /\ length sources = 1) ->
  entry_ok LastOnly vis hid bz es (flatten_last_tensor_field sources A records).
Proof.
  intros sources closed_prefix maps_type boundary before varying after target ordinary records_ok family.
  destruct (flatten_tensor_type_boundary sources A Z maps_type boundary) as [maps_flat flat].
  unfold flatten_last_tensor_field. apply ok_field; [exact closed_prefix|exact maps_flat| | |].
  - now rewrite flat.
  - rewrite flat. cbn [fst snd]. now apply between_last.
  - now rewrite flat.
Qed.

Theorem flatten_last_tensor_signature_formed Σ Γ es Ks Y Ks' A Z records :
  let sources := Ks ++ Y :: Ks' in
  let Δ := sg_ctx es ++ Γ in
  definitions_ok Σ -> placed LastOnly [] [] None (Sg Last es) ->
  Forall (derivable Σ) (sg_ok Γ (Sg Last es)) ->
  of_maps A -> base_type A = ([ordered_tensor_source sources], Z) ->
  Forall (fixed (es ++ []) [] None) Ks -> from_carrier [] [] None es Y ->
  Forall (fixed (es ++ []) [] None) Ks' -> cov (es ++ []) [] None Z -> not_total es Z ->
  Forall2 (recorded es) sources records ->
  Forall (fun S_ => derivable Σ (j_tm Δ S_ star)) sources -> derivable Σ (j_ty Δ A) ->
  last_signature_over Σ Γ (flatten_last_tensor_field sources A records :: es).
Proof.
  intros sources Δ checked prefix premises maps_type boundary before varying after target allowed
    records_ok typed formed.
  inversion prefix as [m vis hid bz P entries_ok full closed_prefix]; subst.
  pose proof (last_prefix_has_no_base _ _ _ _ _ entries_ok eq_refl) as unbased.
  assert (head : entry_ok LastOnly [] [] None es (flatten_last_tensor_field sources A records)).
  { apply (flatten_last_tensor_field_placed [] [] None es Ks Y Ks' A Z records); try assumption.
    intro based. exfalso. apply based. exact (Logic.proj2 (no_base_lookups _ _ unbased)). }
  constructor.
  - apply ordinary_signature, placed_sg.
    + now apply more_entries.
    + now constructor.
    + cbn [entries flatten_last_tensor_field closed]. now apply no_base_lookups.
  - change (Forall (derivable Σ)
      (j_ctx (flatten_tensor_type sources A :: Δ) :: entry_premises Γ es)).
    constructor; [|exact (Forall_inv_tail premises)]. apply reflexivity_context_extend.
    exact (flatten_tensor_type_formed Σ Δ sources A Z checked maps_type boundary typed formed).
Qed.

(* Even in a slice, a fixed factor is weakened past every visible entry. *)
Local Lemma fixed_over_visible vis hid bz S_ :
  fixed vis hid bz S_ -> over_ctx (total entry_size vis) S_.
Proof.
  destruct 1 as [vis hid bz S_ [X <-]|vis hid Z N E p origin|vis hid Z].
  - rewrite total_entry_size_app. exists (wk (total entry_size hid) X). apply wk_add.
  - now exists E.
  - now exists (core Z).
Qed.

Local Lemma varying_source_test_fixed vis hid bz X :
  fixed vis hid bz X -> negb (over_last (total entry_size vis) X) = false.
Proof.
  intro placed. apply fixed_over_visible in placed. apply over_last_iff in placed. now rewrite placed.
Qed.

Local Lemma varying_source_test_carrier vis hid bz es Y :
  from_carrier vis hid bz es Y -> negb (over_last (total entry_size (es ++ vis)) Y) = true.
Proof.
  intro carrier. apply negb_true_iff. destruct (over_last _ _) eqn:fixed_test; [|reflexivity].
  apply over_last_iff in fixed_test. exfalso.
  exact (from_carrier_not_weakened_from_ambient _ _ _ _ _ carrier fixed_test).
Qed.

(* Reading the ordered list of a last entry always finds precisely one varying slot. *)
Theorem last_between_single_varying_source vis hid bz es sources Z :
  between LastOnly vis hid bz es sources Z ->
  exists Y, from_carrier vis hid bz es Y /\
    filter (fun S_ => negb (over_last (total entry_size (es ++ vis)) S_)) sources = [Y].
Proof.
  intro placed. inversion placed as [| |m visible hidden base prefix Ks Y Ks' target mode before varying after target_ok allowed];
    subst; try discriminate.
  exists Y. split; [exact varying|]. rewrite filter_app. cbn [filter].
  rewrite (varying_source_test_carrier _ _ _ _ _ varying).
  assert (erase : forall factors, Forall (fixed (es ++ vis) hid bz) factors ->
    filter (fun S_ => negb (over_last (total entry_size (es ++ vis)) S_)) factors = []).
  { induction 1 as [|X tail fixed_X _ IH]; [reflexivity|].
    cbn [filter]. now rewrite (varying_source_test_fixed _ _ _ _ fixed_X), IH. }
  now rewrite !erase.
Qed.

Theorem last_between_refuses_two_varying_sources vis hid bz es left middle right Y Y' Z :
  from_carrier vis hid bz es Y -> from_carrier vis hid bz es Y' ->
  ~ between LastOnly vis hid bz es (left ++ Y :: middle ++ Y' :: right) Z.
Proof.
  intros first second placed.
  destruct (last_between_single_varying_source _ _ _ _ _ _ placed) as [X [_ one]].
  rewrite filter_app in one. cbn [filter] in one.
  rewrite (varying_source_test_carrier _ _ _ _ _ first), filter_app in one. cbn [filter] in one.
  rewrite (varying_source_test_carrier _ _ _ _ _ second) in one.
  apply (f_equal (@length tm)) in one.
  repeat (cbn [length] in one; rewrite length_app in one). cbn [length] in one. lia.
Qed.

Theorem flatten_last_tensor_field_refuses_two_varying_sources vis hid bz es left middle right Y Y' A Z records :
  let sources := left ++ Y :: middle ++ Y' :: right in
  of_maps A -> base_type A = ([ordered_tensor_source sources], Z) ->
  from_carrier vis hid bz es Y -> from_carrier vis hid bz es Y' ->
  ~ entry_ok LastOnly vis hid bz es (flatten_last_tensor_field sources A records).
Proof.
  intros sources maps_type boundary first second placed.
  destruct (flatten_tensor_type_boundary sources A Z maps_type boundary) as [_ flat].
  unfold flatten_last_tensor_field in placed. inversion placed; subst.
  match goal with
  | allowed : between LastOnly _ _ _ _ _ _ |- _ =>
    rewrite flat in allowed; exact (last_between_refuses_two_varying_sources _ _ _ _ _ _ _ _ _ _ first second allowed)
  end.
Qed.

Corollary check_flattened_last_tensor_refuses_two_varying_sources fuel vis hid bz es
  left middle right Y Y' A Z records :
  let sources := left ++ Y :: middle ++ Y' :: right in
  of_maps A -> base_type A = ([ordered_tensor_source sources], Z) ->
  from_carrier vis hid bz es Y -> from_carrier vis hid bz es Y' ->
  entry_b fuel LastOnly vis hid bz es (flatten_last_tensor_field sources A records) = false.
Proof.
  intros sources maps_type boundary first second.
  destruct (entry_b fuel LastOnly vis hid bz es (flatten_last_tensor_field sources A records))
    eqn:accepted; [|reflexivity]. exfalso.
  apply (flatten_last_tensor_field_refuses_two_varying_sources vis hid bz es left middle right
    Y Y' A Z records maps_type boundary first second).
  exact (check_entry_sound _ (checks_at_sound fuel) _ _ _ _ _ _ accepted).
Qed.
