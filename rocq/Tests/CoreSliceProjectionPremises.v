(* Declarative side judgments for the projection fixtures in CoreSliceMorphisms. *)
From Stdlib Require Import Lia.
From CaTTExp.Tests Require Import Common CoreSliceMorphisms.
From CaTTExp.Facts Require Import MorphismSourceWeakening PasteSubstitution
  PlacesAmbientSyntax SourceSubstitution StructureSourceSubstitution Substitution.

Local Notation around := CoreSliceMorphisms.around.
Local Notation base := CoreSliceMorphisms.base.
Local Notation point_value := CoreSliceMorphisms.point_value.
Local Notation point_signature := CoreSliceMorphisms.point_signature.
Local Notation point_over_core_with := CoreSliceMorphisms.point_over_core_with.
Local Notation carrier_over_core := CoreSliceMorphisms.carrier_over_core.
Local Notation width := (S (S fib_size)).
Local Notation prefix v s := (carrier_over_core v s base).

Local Lemma local_carrier v s : carrier_at (prefix v s) (S fib_size).
Proof. exact (carrier_at_prefix [el v s; proj (wk 1 base)] []). Qed.

Local Lemma companion_lies_over v s :
  lies_over [] around (prefix v s) (var (S fib_size)) (var fib_size).
Proof.
  apply lies_carrier with (A := maps [var 0] (wk 1 base)).
  - apply local_carrier.
  - reflexivity.
  - change (maps [var (S fib_size)] (wk (S fib_size) (wk 1 base)) =
      maps [var (S fib_size)] (wk width base)).
    now rewrite wk_add.
Qed.

Local Lemma ambient_lies_over v s q :
  lies_over [] around (prefix v s) (wk width base) (wk width q).
Proof.
  apply lies_fixed.
  - exists base. apply wk_zero.
  - now exists base.
  - now exists q.
Qed.

Local Lemma core_prefix_entries v s :
  all_entries FirstOnly [] [] (Some around) (prefix v s).
Proof.
  apply more_entries; [|apply ok_el; discriminate].
  apply more_entries.
  - apply more_entries; [constructor|apply ok_carrier; exact I].
  - apply ok_proj; [discriminate|].
    apply fixed_over. exists base. reflexivity.
Qed.

Local Lemma core_projection_placement v s projection :
  placed FirstOnly [] [] (Some around) (point_signature v s projection).
Proof.
  unfold point_signature, point_over_core_with.
  apply placed_sg.
  - apply more_entries.
    + apply more_entries.
      * apply more_entries; [apply core_prefix_entries|].
        apply ok_field.
        -- exact I.
        -- exact I.
        -- constructor; [|constructor]. exists base. reflexivity.
        -- apply between_first; [reflexivity| |apply local_carrier].
           constructor; [|constructor].
           apply cov_fixed, fixed_over. exists base. reflexivity.
        -- intros _. split; [exact I|reflexivity].
      * apply ok_over; [discriminate|discriminate|]. eexists; reflexivity.
    + eapply ok_over_value with (X := S width) (v := v) (s := s).
      * discriminate.
      * change (value_over_ctx 2 (wkv (2 + width) (point_value v s))).
        exists (wkv width (point_value v s)).
        unfold wkv, wk_value. rewrite !ren_value_as_sub.
        apply StructureSourceSubstitution.sub_value_comp. reflexivity.
      * exact I.
      * split.
        -- change (maps [wk 2 (wk width base)] (var (S width)) =
             maps [wk (2 + width) base] (var (S width))).
           now rewrite wk_add.
        -- reflexivity.
      * apply pulled_ok, family_over.
        -- exists around. reflexivity.
        -- change (Forall (over_ctx (2 + width)) (map (wk (2 + width)) (vs 0 fib_size))).
           apply Forall_forall. intros t member.
           apply in_map_iff in member as (u & <- & _). now exists u.
        -- reflexivity.
      * now right.
      * change (over_ctx (2 + width) (val_total (wkv (2 + width) (point_value v s)))).
        exists (val_total (point_value v s)).
        symmetry. apply value_total_renaming.
        constructor; [reflexivity|constructor].
  - repeat constructor.
  - reflexivity.
Qed.

(* The side rule checks scope. Full formation checks the type of the displayed map. *)
Local Lemma ambient_projection_signature v s q :
  first_or_last (point_signature v s (fun _ => wk width q)).
Proof.
  apply core_slice_signature with (Z := around).
  - apply core_projection_placement.
  - reflexivity.
  - unfold point_signature, point_over_core_with.
    apply sliced_star; [exact I|].
    apply sliced_first with (Xs := [wk width base])
      (i := S fib_size) (q := wk width q) (q' := var fib_size).
    + apply sliced_star; [exact I|].
      apply sliced_carrier; [constructor|]. now left.
    + reflexivity.
    + apply local_carrier.
    + apply over_one, ambient_lies_over.
    + apply companion_lies_over.
    + reflexivity.
Qed.

Lemma composite_projection_passes_signature_side_rule v s :
  side_holds (s_signature (core_slice_composite v s)).
Proof.
  unfold core_slice_composite.
  change (first_or_last (point_signature v s
    (fun _ => thenm (wk width base) (wk width base) (wk width base)
      (id_ob (wk width base)) (id_ob (wk width base))))).
  assert (weakened : wk width (thenm base base base (id_ob base) (id_ob base)) =
    thenm (wk width base) (wk width base) (wk width base)
      (id_ob (wk width base)) (id_ob (wk width base))).
  { rewrite !wk_as_sub. now rewrite subst_thenm, !subst_identity. }
  rewrite <- weakened. apply ambient_projection_signature.
Qed.

Lemma object_in_map_position_passes_signature_side_rule v s :
  side_holds (s_signature (core_slice_object_in_map_position v s)).
Proof. exact (ambient_projection_signature v s base). Qed.

(* A map given by a visible variable can project a carrier, but cannot
   be the projection of the generated core object in the same prefix. *)
Local Lemma visible_projection_source hid Z vis S_ q i :
  lies_over hid Z vis S_ q -> q = var i -> i < total entry_size vis ->
  exists j, S_ = var j.
Proof.
  intros origin. destruct origin; intros written inside; try discriminate written.
  - match goal with
    | fixed : fixed_in _ _ ?q, written : ?q = var _ |- _ =>
        unfold fixed_in in fixed; rewrite written in fixed;
        destruct fixed as [p equation]; destruct p; try discriminate equation
    end.
    change (var (total entry_size (vis ++ hid) + n) = var i) in equation.
    rewrite total_entry_size_app in equation. injection equation. lia.
  - eauto.
  - destruct p; try discriminate written.
    change (var (total entry_size vis + n) = var i) in written.
    injection written. lia.
Qed.

Local Lemma wrong_companion_cannot_slice v s Z :
  ~ sliced [] Z [] (entries (core_slice_wrong_source v s)).
Proof.
  unfold core_slice_wrong_source, point_signature, point_over_core_with.
  intro slice. inversion slice; subst.
  match goal with
  | tail : sliced [] Z [] (over _ :: field _ _ :: _) |- _ =>
      inversion tail; subst; try contradiction
  end.
  match goal with
  | bounds : base_type (maps _ _) = _ |- _ => injection bounds as <- <-
  end.
  match goal with
  | right : right_base (maps _ _) _ _ ?q (wk 1 (var fib_size)) |- _ =>
      change (wk 1 (var fib_size) = wk 1 q) in right;
      apply (f_equal (unwk 1)) in right; rewrite !unwk_wk in right; subst q
  end.
  match goal with
  | projects : list_over _ _ _ [_] (var fib_size) |- _ => inversion projects; subst
  end.
  assert (origin : lies_over [] Z (prefix v s ++ []) (wk width base) (var fib_size))
    by assumption.
  assert (inside : fib_size < total entry_size (prefix v s ++ [])).
  { change (fib_size < width). lia. }
  destruct (@visible_projection_source [] Z (prefix v s ++ [])
    (wk width base) (var fib_size) fib_size origin eq_refl inside) as (j & impossible).
  unfold CoreSliceMorphisms.base, core in impossible. discriminate impossible.
Qed.

Lemma companion_with_wrong_source_fails_signature_side_rule v s :
  ~ side_holds (s_signature (core_slice_wrong_source v s)).
Proof.
  intros [ordinary|Z placement base_shape slice].
  - inversion ordinary as [m vis hid bz P all complete closed]; subst.
    unfold core_slice_wrong_source, point_signature, point_over_core_with,
      carrier_over_core in all.
    cbn [entries] in all.
    repeat match goal with
    | H : all_entries _ _ _ _ (_ :: _) |- _ => inversion H; subst; clear H
    end.
    match goal with
    | H : entry_ok _ _ _ None _ (el _ _) |- _ => inversion H; subst; contradiction
    end.
  - exact (wrong_companion_cannot_slice v s Z slice).
Qed.
