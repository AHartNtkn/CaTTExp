(* For an actual term of star, an ambient projection forces its source
   and total object to be ambient as well. *)
From CaTTExp.Kernel Require Import Places.
From CaTTExp.Facts Require Import NaturalityAmbient PlacesAmbientCommaShape PlacesAmbientFamilies
  PlacesAmbientProjectionSupport PlacesAmbientSyntax
  RenamingSyntax SourceSubstitution StructureSourceWeakening.

Local Lemma structure_value_source Z P :
  over_core Z (entries P) -> val_source (structure Z P) = core Z.
Proof.
  destruct P as [d es]. cbn [entries]. unfold over_core.
  destruct (rev es) as [|e [|g tail]] eqn:ends; try contradiction; try (destruct e; contradiction).
  destruct e; try contradiction. intro core_P.
  cbn [val_source entries]. rewrite ends.
  destruct g as [|B| |A r| | | | | | |]; try contradiction; rewrite core_P;
    cbn [nth_error]; apply unwk_wk.
Qed.

Lemma over_ctx_shifted a b t :
  over_ctx (a + b) (wk a t) <-> over_ctx b t.
Proof.
  split.
  - intros [u same]. exists u. rewrite <- wk_add in same.
    apply (f_equal (unwk a)) in same. now rewrite !unwk_wk in same.
  - intros [u <-]. exists u. now rewrite wk_add.
Qed.

Local Lemma star_weakened_projections vis hid bz w a :
  star_term vis hid bz w ->
  val_total (wkv a w) = wk a (val_total w) /\ val_map (wkv a w) = wk a (val_map w).
Proof.
  intro valid. unfold wkv, wk_value. rewrite ren_value_as_sub, !wk_as_sub.
  now apply (star_term_projections_substitution _ _ _ _ valid).
Qed.

Local Definition ambient_value_support vis hid w := forall f,
  let k := total entry_size (vis ++ hid) in
  let s := up_sub k f in
  over_ctx k (sub s (val_map w)) ->
  over_ctx k (sub s (val_total w)) /\ over_ctx k (sub s (val_source w)).

Local Definition ambient_family_support vis hid N F := forall f,
  let k := total entry_size (vis ++ hid) in
  let s := up_sub k f in
  over_ctx k (sub s (fam_map F)) ->
  over_ctx k (sub s (fam_total F)) /\ over_ctx k (sub s N).

Theorem star_term_ambient_projection_support vis hid bz w :
  star_term vis hid bz w -> ambient_value_support vis hid w.
Proof.
  revert vis hid bz w.
  fix Values 5 with (Families (vis hid : list entry) (bz : option tm) (N : tm) (F : family)
    (family : family_ok vis hid bz N F) {struct family} : ambient_family_support vis hid N F).
  - intros vis hid bz w term; destruct term as
      [vis hid bz X u N F family|vis hid bz N F family|vis hid bz Z P m dir source placed over slice].
    + intros f k s ambient.
      change (over_ctx k (sub s (gen (pull_sg (fam_total F) X N (fam_map F) u) 2))) in ambient.
      rewrite subst_pull_part in ambient. split.
      * change (over_ctx k (sub s (gen (pull_sg (fam_total F) X N (fam_map F) u) 0))).
        rewrite subst_pull_part. now apply (ambient_generated_index_support _ _ _ _ ambient).
      * now apply (ambient_pull_source _ _ _ _ _ _ _ ambient).
    + exact (Families _ _ _ _ _ family).
    + intros f k s ambient.
      change (over_ctx k (gen (sub_sg s P) 1)) in ambient. split.
      * change (over_ctx k (gen (sub_sg s P) 0)). now apply (ambient_generated_index_support _ _ _ _ ambient).
      * rewrite structure_value_source by exact over. rewrite core_ambient_substitution.
        assert (over' : over_core (sub s Z) (entries (sub_sg s P))).
        { rewrite substitute_entries_direction. now apply over_core_substituted_entries. }
        exact (ambient_generated_over_core_support _ _ _ _ over' ambient).
  - intros vis hid bz N F family; destruct family as
      [vis hid bz N v side G base data width|vis hid bz i F found|vis hid bz w some term].
    + intros f k s ambient. split; apply over_ctx_ambient_substitution; [|exact base].
      apply Forall_forall with (x := part_of G 0) in data; [exact data|].
      unfold part_of. apply nth_In. unfold fib_size in width. lia.
    + intros f k s ambient. exfalso.
      destruct (PlacesAmbientFamilies.protected_el_parts _ _ _ found) as (v & side & a & -> & width & index).
      change (over_ctx k (s (6 + a))) in ambient. unfold s in ambient.
      assert (protected : 6 + a < k) by (unfold fib_size in width; unfold k; lia).
      rewrite up_sub_keeps in ambient by exact protected.
      eapply (PlacesAmbientCommaShape.protected_variable_not_fixed vis hid (6 + a)); [|exact ambient].
      exact protected.
    + intros f width s ambient. cbn [fam_map fam_total] in ambient |- *.
      destruct (star_weakened_projections _ _ _ _ (total entry_size vis) term) as [total_eq map_eq].
      unfold k in ambient |- *. rewrite map_eq in ambient. rewrite total_eq. unfold s, width in ambient |- *.
      rewrite total_entry_size_app, sub_wk_across in ambient. apply over_ctx_shifted in ambient.
      pose proof (Values _ _ _ _ term f ambient) as [total_ok source_ok].
      rewrite total_entry_size_app, !sub_wk_across. split; now apply over_ctx_shifted.
Qed.
