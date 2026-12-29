(* Formation of the kernel's simultaneous input whiskering at a multimap. *)
From CaTTExp.Kernel Require Import Rules.
From CaTTExp.Facts Require Import ContractionReflexivityTyping MorphismWhiskScope ResidualFormation SimultaneousWhiskArguments
  SimultaneousWhiskCoherence SimultaneousWhiskTemplate WhiskScope.
Import ListNotations.

Lemma flat_inputs_without_plugs Xs ps : trivial ps None = true -> flat_ins Xs ps = Xs.
Proof.
  revert Xs. induction ps as [|[[Ws f]|] ps IH]; intros [|X Xs] triviality; try reflexivity.
  - discriminate.
  - cbn [flat_ins]. f_equal. now apply IH.
Qed.

Local Lemma whisk_hom_map up ps Xs Z g :
  whisk_hom up ps None (Hom (Some (Xs, Z)) g []) =
  Hom (Some (flat_ins Xs ps, Z)) 0 [].
Proof. reflexivity. Qed.

Local Lemma whisk_map_formula Xs Z ps t :
  trivial ps None = false ->
  whisk ps None (map_cel Xs Z t) =
  map_cel (flat_ins Xs ps) Z
    (coh (whisk_map_context (length Xs) ps) (whisk_map_result (length Xs) ps)
      (rev (whisk_map_arguments Xs Z ps t))).
Proof.
  intro active.
  change (whisk ps None (map_cel Xs Z t)) with (whisk_ (S 1) ps None (Cel (Hom (Some (Xs,Z)) 0 []) t)).
  rewrite (MorphismWhiskScope.no_post_whisk_step 1 (Hom (Some (Xs,Z)) 0 []) t ps
    _ _ _ _ _ _ active (plug_obs_numbered (S (length Xs)) ps)
    (plug_maps_numbered (S (length Xs)) (S (length Xs) + plug_object_count ps) 0 ps)).
  cbn [map_cel hom_of inputs output base_of faces dim length seq numbered_types numbered_hom
    generic gap_of face_args flat_map combine map].
  rewrite !whisk_hom_map.
  cbn [ty_of faces base_of base_ty fold_left].
  unfold gencoh, whisk_map_context, whisk_map_levels, whisk_map_prefix, whisk_map_result, whisk_map_arguments.
  unfold whisk_map_levels, whisk_map_prefix.
  cbn [app]. rewrite ?app_nil_r, ?repeat_app, <- !app_assoc. reflexivity.
Qed.

Local Lemma whisk_map_trivial Xs Z ps t : trivial ps None = true ->
  whisk ps None (map_cel Xs Z t) = map_cel Xs Z t.
Proof.
  intro skipped. unfold whisk.
  cbn [map_cel hom_of dim faces length Nat.add whisk_].
  now rewrite skipped.
Qed.

Theorem simultaneous_whisk_map_typed Σ Γ Xs Z ps t :
  derivable Σ (j_ty Γ (maps Xs Z)) ->
  derivable Σ (j_tm Γ t (maps Xs Z)) ->
  typed_input_plugs Σ Γ Xs ps ->
  derivable Σ (j_tm Γ
    (term (whisk ps None (map_cel Xs Z t))) (maps (flat_ins Xs ps) Z)).
Proof.
  intros formed typed plugs.
  destruct (trivial ps None) eqn:triviality.
  - rewrite whisk_map_trivial, flat_inputs_without_plugs by exact triviality.
    exact typed.
  - rewrite whisk_map_formula by exact triviality.
    cbn [map_cel term].
    destruct (whisk_map_instantiation _ _ _ _ _ _ formed typed plugs) as [args <-].
    pose proof (typed_plugs_fit _ _ _ _ plugs) as width.
    apply reflexivity_apply_coherence; [now apply whisk_map_result_formed|now apply whisk_map_coherent|exact args].
Qed.

Local Lemma typed_flat_inputs Σ Γ Xs ps :
  typed_input_plugs Σ Γ Xs ps ->
  Forall (fun X => derivable Σ (j_tm Γ X star)) Xs ->
  Forall (fun X => derivable Σ (j_tm Γ X star)) (flat_ins Xs ps).
Proof.
  induction 1 as [Xs|X Xs ps _ IH|X Xs Ws f ps dom _ _ IH]; intro inputs;
    cbn [flat_ins]; [now destruct Xs| |].
  - apply Forall_cons_iff in inputs as [head tail]. constructor; [exact head|now apply IH].
  - apply Forall_cons_iff in inputs as [_ tail]. apply Forall_app. split; [exact dom|now apply IH].
Qed.

Theorem simultaneous_whisk_map_formation Σ Γ Xs Z ps t :
  derivable Σ (j_ty Γ (maps Xs Z)) ->
  derivable Σ (j_tm Γ t (maps Xs Z)) ->
  typed_input_plugs Σ Γ Xs ps ->
  let R := whisk ps None (map_cel Xs Z t) in
  ty_of (hom_of R) = maps (flat_ins Xs ps) Z /\
  derivable Σ (j_ty Γ (ty_of (hom_of R))) /\
  derivable Σ (j_tm Γ (term R) (ty_of (hom_of R))).
Proof.
  intros formed typed plugs R.
  assert (shape : ty_of (hom_of R) = maps (flat_ins Xs ps) Z).
  { unfold R. destruct (trivial ps None) eqn:triviality.
    - now rewrite whisk_map_trivial, flat_inputs_without_plugs by exact triviality.
    - now rewrite whisk_map_formula by exact triviality. }
  rewrite shape. split; [reflexivity|]. split.
  - apply ResidualFormation.maps_formation_iff in formed as (context & target & inputs).
    apply ResidualFormation.maps_formation_iff. split; [exact context|]. split; [exact target|].
    now apply typed_flat_inputs.
  - now apply simultaneous_whisk_map_typed.
Qed.

Corollary ordinary_operation_along_formation Σ Γ self d es Xs Z srcs σ τ h ones t :
  derivable Σ (j_ty Γ (maps (map (sub (at_ τ)) Xs) (sub (at_ τ) Z))) ->
  derivable Σ (j_tm Γ t (maps (map (sub (at_ τ)) Xs) (sub (at_ τ) Z))) ->
  typed_input_plugs Σ Γ (map (sub (at_ τ)) Xs) (map (source_map self d es σ τ h ones) srcs) ->
  let R := along self d es (Atom (maps Xs Z) srcs) σ τ h ones t in
  derivable Σ (j_ty Γ (ty_of (hom_of R))) /\
  derivable Σ (j_tm Γ (term R) (ty_of (hom_of R))).
Proof.
  intros formed typed plugs R.
  exact (Logic.proj2 (simultaneous_whisk_map_formation Σ Γ _ _ _ _ formed typed plugs)).
Qed.
