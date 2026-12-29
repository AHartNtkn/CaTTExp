(* Substitution of the stored sources for an ordinary component at its cut. *)
From CaTTExp.Kernel Require Import Rules.
From CaTTExp.Facts Require Import ConeSubstitution LiftAtomSubstitution LiftComponentSubstitution
  LiftSignatureSubstitution LiftRenaming PlacesAmbientSyntax PlacesAmbientTransportInputs
  SignaturePlacedContextSubstitution SignatureStarPartsSubstitution SourceSubstitution
  StructureSourceSubstitution WhiskSubstitution RenamingInduction PlacesAmbientPlacement.
From Stdlib Require Import Lia.

Local Lemma with_records_substitution f inputs records :
  with_records (sub_args f inputs) records =
  map (substitute_source f) (with_records inputs records).
Proof.
  revert records. induction inputs as [|t inputs IH]; intros [|r records]; try reflexivity.
  unfold with_records, sub_args in *. cbn [map combine substitute_source]. f_equal. apply IH.
Qed.

Local Lemma weakened_args_substitution f j k xs :
  sub_args (up_sub (j + k) f) (map (wk j) xs) =
  map (wk j) (sub_args (up_sub k f) xs).
Proof.
  unfold sub_args. rewrite !map_map. apply map_ext. intros t. apply sub_wk_across.
Qed.

Local Lemma field_sources_substitution f es A records :
  part_sources (substitute_entries f es) (sub_entry (up_sub (total entry_size es) f) (field A records)) 0 =
  map (substitute_source (up_sub (0 + total entry_size es) f)) (part_sources es (field A records) 0).
Proof.
  cbn [sub_entry tr_entry part_sources]. fold sub_ty.
  rewrite view_substitution, subst_hom_inputs. apply with_records_substitution.
Qed.

Local Lemma over_sources_substitution f es w :
  part_sources (substitute_entries f es) (sub_entry (up_sub (total entry_size es) f) (over w)) 0 =
  map (substitute_source (up_sub (0 + total entry_size es) f)) (part_sources es (over w) 0).
Proof.
  cbn [sub_entry tr_entry part_sources]. rewrite declared_substituted_entries.
  destruct (declared es) as [[A records] place]; cbn beta iota zeta.
  rewrite view_substitution, subst_hom_inputs. apply with_records_substitution.
Qed.

Local Lemma over_cell_sources_substitution f es j records k g B t u v s G :
  fst (fst (declared es)) = cell k g B t u ->
  el_of es (target_of B) = Some (Fam v s G) ->
  with_records (map (wk j) (inputs (view (pT (cell_transport (substitute_entries f es)))))) [records] =
  map (substitute_source (up_sub (j + total entry_size es) f))
    (with_records (map (wk j) (inputs (view (pT (cell_transport es))))) [records]).
Proof.
  intros shape family. destruct (declared es) as [[A r] o] eqn:declaration.
  cbn [fst] in shape.
  pose proof (cell_transport_inputs_substitution f es A r o k g B t u v s G declaration shape family) as inputs.
  rewrite inputs.
  rewrite <- weakened_args_substitution. apply with_records_substitution.
Qed.

Local Lemma one_value_source_substitution f k j w records :
  [of_value (wkv j (sub_value (up_sub k f) w)) records] =
  map (substitute_source (up_sub (j + k) f)) [of_value (wkv j w) records].
Proof. cbn [map substitute_source]. now rewrite sub_weakened_value. Qed.

Local Lemma star_sources_substitution f k j F G records :
  [of_value (wkv j (fst (star_ends (sub_value (up_sub k f) F) (sub_value (up_sub k f) G)))) records] =
  map (substitute_source (up_sub (j + k) f)) [of_value (wkv j (fst (star_ends F G))) records].
Proof.
  rewrite star_ends_substitution. destruct (star_ends F G) as [W V].
  cbn [fst]. apply one_value_source_substitution.
Qed.

Theorem placed_entry_sources_substitution f m vis hid bz es e j :
  entry_ok m vis hid bz es e -> j < mor_size e ->
  part_sources (substitute_entries f es) (sub_entry (up_sub (total entry_size es) f) e) j =
  map (substitute_source (up_sub (j + total entry_size es) f)) (part_sources es e j).
Proof.
  intros checked index. destruct e.
  - reflexivity.
  - assert (j = 0) by (cbn [mor_size] in index; lia). subst j.
    assert (nonempty : 0 < total entry_size es).
    { inversion checked; subst. cbn [total entry_size]. lia. }
    cbn [sub_entry tr_entry part_sources map substitute_source].
    rewrite substitute_entries_length.
    change ([of_ty (var 0) (Some (length es))] =
      [of_ty (up_sub (total entry_size es) f 0) (Some (length es))]).
    now rewrite up_sub_keeps.
  - reflexivity.
  - assert (j = 0) by (cbn [mor_size] in index; lia). subst j. apply field_sources_substitution.
  - assert (j = 0) by (cbn [mor_size] in index; lia). subst j. apply over_sources_substitution.
  - apply one_value_source_substitution.
  - inversion checked; subst. cbn [sub_entry tr_entry part_sources].
    eapply over_cell_sources_substitution; eassumption.
  - apply star_sources_substitution.
  - apply one_value_source_substitution.
  - inversion checked; subst. cbn [sub_entry tr_entry part_sources].
    eapply over_cell_sources_substitution; eassumption.
  - apply star_sources_substitution.
Qed.

Local Lemma placed_suffix m vis hid bz T es :
  all_entries m vis hid bz (T ++ es) -> all_entries m vis hid bz es.
Proof.
  induction T as [|e T IH]; [exact (fun checked => checked)|].
  cbn [app]. intros checked. inversion checked; subst. now apply IH.
Qed.

Theorem placed_signature_cut_atoms_substitution f (d : dir) m vis hid bz es :
  all_entries m vis hid bz es -> signature_cut_atoms_substitution f es.
Proof.
  intros placed. apply (signature_cut_atoms_from_parts_and_sources f d es).
  - intros prefix e tail ->.
    pose proof (placed_suffix _ _ _ _ prefix _ placed) as suffix.
    inversion suffix; subst. eapply placed_entry_parts_substitution; eassumption.
  - intros prefix e tail j -> noncarrier ordinary valid.
    pose proof (placed_suffix _ _ _ _ prefix _ placed) as suffix.
    inversion suffix; subst. eapply placed_entry_sources_substitution; eassumption.
Qed.

Theorem rename_lift_aligned (slices : aligned_slice_ambient_transport) Σ Ω P s i A ps :
  definitions_ok Σ -> rule_tm Σ Ω (lft P s i) = Some (ps, A) ->
  Forall (derivable Σ) ps -> Forall (renaming_preserves_at Σ) ps ->
  renaming_preserves_at Σ (j_tm Ω (lft P s i) A).
Proof.
  destruct P as [d es]. intros defined row premises IH.
  assert (placement : first_or_last (Sg d es)).
  { rewrite LiftRenaming.lift_row in row. destruct (i <? sg_mor (Sg d es)); [|discriminate].
    injection row as <- _.
    exact (derivable_side_holds Σ (s_signature (Sg d es)) (Forall_inv premises)). }
  assert (entries_ok : all_entries (match d with First => FirstOnly | Last => LastOnly end) [] [] None es).
  { unfold first_or_last in placement. now inversion placement. }
  apply (rename_lift_from_checked_signature Σ Ω d es s i A ps); try assumption.
  - intros ρ prefix e tail ->.
    pose proof (placed_suffix _ _ _ _ prefix _ entries_ok) as suffix.
    inversion suffix; subst. eapply placed_entry_parts_substitution; eassumption.
  - intros ρ. eapply (placed_signature_cut_atoms_substitution _ d). exact entries_ok.
  - intros ρ placed. now apply first_or_last_ambient_substitution.
Qed.
