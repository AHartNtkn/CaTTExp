(* Fixed objects and maps see only the source, total object and projection
   of a value. The lift data still belong to the judgments for the value. *)
From Stdlib Require Import List Lia.
From CaTTExp.Kernel Require Import Places.
From CaTTExp.Facts Require Import PlacesAmbientSyntax SignatureScope SourceSubstitution.
Import ListNotations.

Scheme value_origin_star_ind := Induction for star_term Sort Prop
  with value_origin_family_ind := Induction for family_ok Sort Prop.
Combined Scheme value_origin_ind from value_origin_star_ind, value_origin_family_ind.

Local Definition origin_or_ambient hid Z N E p :=
  slice_value_origin hid Z N E p \/
  (over_ctx (total entry_size hid) N /\ over_ctx (total entry_size hid) E /\
    over_ctx (total entry_size hid) p).

Local Lemma classified_value_and_family :
  (forall vis hid bz w, star_term vis hid bz w -> vis = [] ->
    forall Z, bz = Some Z -> origin_or_ambient hid Z (val_source w) (val_total w) (val_map w)) /\
  (forall vis hid bz N F, family_ok vis hid bz N F -> vis = [] ->
    forall Z, bz = Some Z -> origin_or_ambient hid Z N (fam_total F) (fam_map F)).
Proof.
  apply value_origin_ind.
  - intros vis hid bz X t N F valid IH empty Z base.
    left. now apply slice_origin_pull, (IH empty Z base).
  - intros vis hid bz N F valid IH empty Z base. exact (IH empty Z base).
  - intros vis hid bz B P m mode base placed over slice -> Z ->.
    left. apply slice_origin_structure. now apply structure_ok with (m := m).
  - intros vis hid bz N v s G source components width -> Z _.
    right. cbn [app] in source, components. unfold fam_total, fam_map, part_of.
    split; [exact source|].
    rewrite Forall_forall in components.
    split; apply components; apply nth_In; unfold fib_size in width; lia.
  - intros vis hid bz i F found -> Z _. left. now apply slice_origin_el.
  - intros vis hid bz w present valid IH. cbv zeta.
    intros -> Z ->. cbn [total]. rewrite wk_zero, SignatureScope.wk_value_zero.
    exact (IH eq_refl Z eq_refl).
Qed.

Lemma star_term_origin hid Z w :
  star_term [] hid (Some Z) w ->
  slice_value_origin hid Z (val_source w) (val_total w) (val_map w) \/
  (over_ctx (total entry_size hid) (val_source w) /\
    over_ctx (total entry_size hid) (val_total w) /\
    over_ctx (total entry_size hid) (val_map w)).
Proof. intro placed. exact (Logic.proj1 classified_value_and_family [] hid (Some Z) w placed eq_refl Z eq_refl). Qed.

Local Lemma visible_weakening_over_ctx vis hid t :
  over_ctx (total entry_size hid) t ->
  over_ctx (total entry_size (vis ++ hid)) (wk (total entry_size vis) t).
Proof.
  intros (u & <-). exists u. now rewrite total_entry_size_app, wk_add.
Qed.

Lemma fixed_value_total vis hid Z w :
  star_term [] hid (Some Z) w ->
  fixed vis hid (Some Z) (wk (total entry_size vis) (val_total w)).
Proof.
  intros [origin|(_ & ambient & _)]%star_term_origin.
  - exact (fixed_total vis hid Z _ _ _ origin).
  - now apply fixed_over, visible_weakening_over_ctx.
Qed.

Lemma fixed_value_map vis hid Z w :
  star_term [] hid (Some Z) w ->
  let k := total entry_size vis in
  fixed_map vis hid (Some Z) (wk k (val_total w)) (wk k (val_source w)) (wk k (val_map w)).
Proof.
  intros [origin|(_ & _ & ambient)]%star_term_origin k.
  - exact (fixed_map_total vis hid Z _ _ _ origin).
  - now apply fixed_map_over, visible_weakening_over_ctx.
Qed.
