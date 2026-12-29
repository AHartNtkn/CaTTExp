(* Substitution in the displayed context of any placed list of entries. *)
From Stdlib Require Import List Lia.
From CaTTExp.Kernel Require Import Rules.
From CaTTExp.Facts Require Import SignatureContextSubstitution SignatureFamilyPremises
  SignaturePremiseRenaming SignatureStarPartsSubstitution SignatureOverValuePartsSubstitution
  SignatureOverCellPartsSubstitution ProjectionSubstitution PostcompositionSubstitution
  PlacesAmbientSyntax SignatureScope ConeSubstitution StructureSourceSubstitution.
Import ListNotations.

Local Lemma projected_type_has_base es A p B :
  proj_of es (target_of A) = Some (p, B) -> base_of (view A) <> None.
Proof.
  intros found missing. unfold target_of, output in found.
  rewrite missing, projection_of_zero in found. discriminate.
Qed.

Local Lemma plain_over_parts_substitution f d es A records w :
  proj_of es (target_of A) <> None ->
  entry_parts_substitution f d (over w) (field A records :: es).
Proof.
  intros projected j bound.
  assert (zero : j = 0) by (cbn [entry_size] in bound; lia).
  subst j.
  set (tail := field A records :: es).
  set (g := up_sub (total entry_size tail) f).
  change (part_ty (substitute_entries f tail) (over (sub g w)) 0 =
    sub_ty (up_sub 0 g) (part_ty tail (over w) 0)).
  rewrite (sub_ty_agree_globally (up_sub 0 g) g _
    (SignatureContextSubstitution.up_sub_zero g)).
  set (D := wk_ty 1 A).
  pose proof (projection_shift A records es projected) as exists_projection.
  fold tail D in exists_projection.
  destruct (proj_of tail (target_of D)) as [[q B]|] eqn:projection; [|contradiction].
  clear exists_projection.
  pose proof (target_projection_substitution f tail D q B projection) as shifted.
  cbv zeta in shifted. fold g in shifted.
  cbn [part_ty]. rewrite declared_substituted_entries.
  change (declared tail) with (D, records, 0).
  cbv beta iota zeta. fold g. rewrite projection, shifted, view_substitution.
  assert (bound_zero : g 0 = var 0).
  { apply up_sub_keeps. cbn [tail total entry_size]. lia. }
  assert (commute : sub_cel g (postc (Cel (view D) (var 0)) B q) =
    postc (Cel (sub_hom g (view D)) (var 0)) (sub g B) (sub g q)).
  { rewrite postc_substitution by (eapply projected_type_has_base; exact projection).
    change (sub g (var 0)) with (g 0). now rewrite bound_zero. }
  rewrite <- commute, subst_eqT.
  unfold sub_cel. cbn [hom_of term]. now rewrite ty_of_substitution.
Qed.

Lemma placed_entry_parts_substitution f d m vis hid bz es e :
  all_entries m vis hid bz es -> entry_ok m vis hid bz es e ->
  entry_parts_substitution f d e es.
Proof.
  intros tail entry.
  destruct e.
  - apply carrier_parts_substitution.
  - apply projection_parts_substitution. inversion entry; subst. cbn [total entry_size]. lia.
  - eapply checked_el_parts_substitution; eassumption.
  - apply field_parts_substitution.
  - inversion entry; subst. now apply plain_over_parts_substitution.
  - eapply over_value_parts_substitution; exact entry.
  - eapply over_cell_parts_substitution; exact entry.
  - eapply star_cell_parts_substitution; exact entry.
  - eapply over_value_first_parts_substitution; exact entry.
  - eapply over_cell_first_parts_substitution; exact entry.
  - eapply star_cell_first_parts_substitution; exact entry.
Qed.

Local Lemma all_entries_suffix m vis hid bz prefix es :
  all_entries m vis hid bz (prefix ++ es) -> all_entries m vis hid bz es.
Proof.
  induction prefix as [|e prefix IH]; [exact (fun p => p)|].
  cbn [app]. intros placed. inversion placed; subst. now apply IH.
Qed.

Lemma placed_signature_context_action f d m vis hid bz es :
  all_entries m vis hid bz es -> signature_context_action f d es.
Proof.
  intros placed prefix tail ->.
  apply signature_context_substitution_from_parts.
  intros more e es ->.
  rewrite app_assoc in placed.
  pose proof (all_entries_suffix _ _ _ _ (prefix ++ more) _ placed) as suffix.
  inversion suffix; subst. eapply placed_entry_parts_substitution; eassumption.
Qed.
