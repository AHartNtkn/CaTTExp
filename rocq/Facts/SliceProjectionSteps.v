(* Ambient action on existing disk and comma projection witnesses. *)
From CaTTExp.Kernel Require Import Places.
From CaTTExp.Facts Require Import DiskProjectionSubstitution PlacesAmbientComma
  PlacesAmbientFrame PlacesAmbientSyntax PasteSubstitution SourceSubstitution
  StructureSourceSubstitution.

Definition substituted_lies_over f hid Z vis S_ q : Prop :=
  lies_over (place_hidden f hid) (sub (up_sub (total entry_size hid) f) Z)
    (place_visible f vis hid)
    (sub (place_visible_sub f vis hid) S_) (sub (place_visible_sub f vis hid) q).

Definition substituted_list_over f hid Z vis Xs q : Prop :=
  list_over (place_hidden f hid) (sub (up_sub (total entry_size hid) f) Z)
    (place_visible f vis hid)
    (sub_args (place_visible_sub f vis hid) Xs) (sub (place_visible_sub f vis hid) q).

Lemma place_projection_core f hid Z vis :
  sub (place_visible_sub f vis hid) (core_at vis Z) =
  core_at (place_visible f vis hid) (sub (up_sub (total entry_size hid) f) Z).
Proof.
  unfold place_visible_sub, place_visible.
  rewrite <- core_at_substituted_entries.
  apply SourceSubstitution.sub_agree. intro i. rewrite total_entry_size_app.
  symmetry. apply up_sub_nested.
Qed.

Lemma lies_disk_substitution_step f hid Z vis flip S_ k q :
  substituted_lies_over f hid Z vis S_ q ->
  substituted_lies_over f hid Z vis (with_disk flip S_ k) (disk_proj flip S_ k (core_at vis Z) q).
Proof.
  unfold substituted_lies_over.
  rewrite with_disk_substitution, disk_proj_substitution, place_projection_core.
  apply lies_disk.
Qed.

Lemma over_one_substitution_step f hid Z vis S_ q :
  substituted_lies_over f hid Z vis S_ q ->
  substituted_list_over f hid Z vis [S_] q.
Proof.
  unfold substituted_list_over. cbn [sub_args map]. apply over_one.
Qed.

Lemma over_disk_substitution_step f hid Z vis flip S_ k q :
  substituted_lies_over f hid Z vis S_ q ->
  substituted_list_over f hid Z vis (on_disk flip S_ k) (list_proj flip S_ k (core_at vis Z) q).
Proof.
  unfold substituted_list_over.
  rewrite on_disk_substitution, list_proj_substitution, place_projection_core. apply over_disk.
Qed.

Lemma comma_gen_substitution f flip g N X C n x i :
  sub f (gen (comma_ob_sg flip g N X C n x) i) =
  gen (comma_ob_sg flip g (sub f N) (sub f X) (sub f C) (sub f n) (sub f x)) i.
Proof. cbn [sub tr_tm]. fold sub_sg. now rewrite comma_ob_sg_ambient_substitution. Qed.

Lemma star_comma_gen_substitution f flip N X F x M G r i :
  sub f (gen (star_comma_sg flip N X F x M G r) i) =
  gen (star_comma_sg flip (sub f N) (sub f X) (sub_fam f F) (option_map (sub f) x)
    (sub f M) (sub_fam f G) r) i.
Proof. cbn [sub tr_tm]. fold sub_sg. now rewrite star_comma_sg_ambient_substitution. Qed.

Lemma lies_comma_substitution_from_fibre f hid Z vis flip g N X C n x q :
  substituted_lies_over f hid Z vis X q ->
  (fixed_in vis hid N /\ fixed_in vis hid C /\ fixed_in vis hid n) \/
    (C = core_at vis Z /\ x = q /\ substituted_lies_over f hid Z vis N n) ->
  let P := comma_ob_sg flip g N X C n x in
  substituted_lies_over f hid Z vis (gen P 0)
    (thenm (gen P 0) X (core_at vis Z) (gen P (comma_leg flip)) q).
Proof.
  intros source data P. unfold P, substituted_lies_over in *.
  rewrite subst_thenm, !comma_gen_substitution, place_projection_core.
  apply lies_comma; [exact source|].
  destruct data as [(base & target & map)|[base [same fibre]]].
  - left. repeat split; now apply fixed_in_substituted_entries.
  - right. subst C x.
    rewrite place_projection_core. now split; [reflexivity|split].
Qed.

Lemma lies_star_comma_substitution_step f hid Z vis flip N X F x M G r q :
  substituted_lies_over f hid Z vis X q -> fixed_in vis hid N ->
  let P := star_comma_sg flip N X F x M G r in
  substituted_lies_over f hid Z vis (gen P 0)
    (thenm (gen P 0) X (core_at vis Z) (gen P (comma_leg flip)) q).
Proof.
  intros source fixed P. unfold P, substituted_lies_over in *.
  rewrite subst_thenm, !star_comma_gen_substitution, place_projection_core.
  apply lies_star_comma; [exact source|]. now apply fixed_in_substituted_entries.
Qed.
