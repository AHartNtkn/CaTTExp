(* Ambientness of the transported projection implies ambientness of the
   transported object and base. The old projection derivation supplies the
   shape, without assuming that the derivation itself has been transported. *)
From CaTTExp.Kernel Require Import Places.
From CaTTExp.Facts Require Import DiskProjectionSubstitution PasteSubstitution PlacesAmbientCommaShape
  PlacesAmbientProjectionSupport PlacesAmbientSyntax PlacesAmbientValueSupport
  SourceSubstitution StructureSourceWeakening.

Theorem lies_over_ambient_projection_support f hid Z vis S_ q :
  lies_over hid Z vis S_ q ->
  let k := total entry_size (vis ++ hid) in
  let s := up_sub k f in
  over_ctx k (sub s q) -> over_ctx k (sub s S_) /\ over_ctx k (sub s (core_at vis Z)).
Proof.
  intro valid. destruct valid as
    [hid Z vis
    |hid Z vis i A carrier declared declaration
    |hid Z vis i F q family source
    |hid Z vis w term base
    |hid Z vis flip S k q source
    |hid Z vis P over slice
    |hid Z vis flip g N X P n x q source side
    |hid Z vis flip N X F x M G r q source fixed]; intros width s ambient.
  - rewrite subst_identity in ambient. apply ambient_identity_object in ambient. now split.
  - exfalso. assert (inside : i < width).
    { unfold width. rewrite total_entry_size_app. pose proof (is_carrier_inside _ _ carrier). lia. }
    change (over_ctx width (up_sub width f i)) in ambient. rewrite up_sub_keeps in ambient by exact inside.
    exact (PlacesAmbientCommaShape.protected_variable_not_fixed vis hid i inside ambient).
  - rewrite subst_thenm in ambient. exact (ambient_composite_support _ _ _ _ _ _ ambient).
  - unfold s, width in ambient |- *. unfold core_at. rewrite <- base.
    rewrite total_entry_size_app, sub_wk_across in ambient.
    apply over_ctx_shifted in ambient.
    pose proof (star_term_ambient_projection_support _ _ _ _ term f ambient) as [total_ok source_ok].
    rewrite total_entry_size_app, !sub_wk_across. split; now apply over_ctx_shifted.
  - rewrite disk_proj_substitution in ambient. rewrite with_disk_substitution.
    destruct flip; cbn [disk_proj with_disk tensor] in ambient |- *.
    all: refine (ambient_lift_support _ _ _ _ _ _ ambient); now right; left.
  - change (over_ctx width (gen (sub_sg s P) 1)) in ambient. split.
    + change (over_ctx width (gen (sub_sg s P) 0)). now apply (ambient_generated_index_support _ _ _ _ ambient).
    + unfold core_at. rewrite StructureSourceWeakening.core_weakening, core_ambient_substitution.
      assert (over' : over_core (sub s (wk (total entry_size vis) Z)) (entries (sub_sg s P))).
      { rewrite substitute_entries_direction. now apply over_core_substituted_entries. }
      exact (ambient_generated_over_core_support _ _ _ _ over' ambient).
  - rewrite subst_thenm in ambient. exact (ambient_composite_support _ _ _ _ _ _ ambient).
  - rewrite subst_thenm in ambient. exact (ambient_composite_support _ _ _ _ _ _ ambient).
Qed.
