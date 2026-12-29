(* The projection selected by a sliced last field starts from the
   carrier-dependent source required by the ordinary placement rules. *)
From CaTTExp.Kernel Require Import Places.
From CaTTExp.Facts Require Import PlacesAmbientCommaShape PlacesAmbientSyntax.

Lemma disk_not_from_carrier vis hid bz es k : ~ from_carrier vis hid bz es (disk k).
Proof.
  intro source. remember (disk k) as S_ eqn:displayed in source.
  destruct source; discriminate displayed.
Qed.

Local Lemma last_field_has_carrier_source vis hid Z es A r Xs T :
  entry_ok LastOnly vis hid (Some Z) es (field A r) -> base_type A = (Xs, T) ->
  exists S_, from_carrier vis hid (Some Z) es S_ /\ In S_ Xs.
Proof.
  intros valid base. inversion valid; subst.
  match goal with
  | sources : between LastOnly _ _ _ _ _ _ |- _ => rewrite base in sources; cbn in sources;
    inversion sources; subst; try discriminate
  end.
  match goal with
  | from : from_carrier _ _ _ _ ?S_ |- _ => exists S_; split; [exact from|]
  end.
  apply in_or_app. right. now left.
Qed.

Lemma fixed_slice_field_is_last m hid Z vis es A r Xs T :
  m <> AnySignature -> entry_ok m vis hid (Some Z) es (field A r) ->
  base_type A = (Xs, T) -> fixed_in (es ++ vis) hid T -> m = LastOnly.
Proof.
  intros directional valid base fixed. destruct m; [|reflexivity|contradiction].
  inversion valid; subst.
  match goal with
  | sources : between FirstOnly _ _ _ _ _ _ |- _ =>
    rewrite base in sources; cbn [fst snd] in sources; inversion sources; subst; try discriminate
  end.
  match goal with
  | local : is_carrier _ ?i = true |- _ =>
    exfalso; eapply (protected_variable_not_fixed (es ++ vis) hid i); [|exact fixed];
    pose proof (is_carrier_inside _ _ local); rewrite !total_entry_size_app; lia
  end.
Qed.

Lemma last_field_carrier_input hid Z vis es A r Xs T S_ :
  entry_ok LastOnly vis hid (Some Z) es (field A r) -> base_type A = (Xs, T) ->
  (Xs = [S_] \/ exists flip k, Xs = on_disk flip S_ k) -> from_carrier vis hid (Some Z) es S_.
Proof.
  intros valid base shape.
  destruct (last_field_has_carrier_source _ _ _ _ _ _ _ _ valid base) as (X & carrier & part).
  destruct shape as [->|(flip & k & ->)].
  - destruct part as [->|[]]. exact carrier.
  - assert (same : X = S_).
    { destruct flip; cbn [on_disk In] in part;
      destruct part as [same|[same|[]]]; try congruence;
      exfalso; subst X; exact (disk_not_from_carrier _ _ _ _ _ carrier). }
    now subst X.
Qed.

Theorem last_field_projection_uses_carrier_source hid Z vis es A r Xs T q :
  entry_ok LastOnly vis hid (Some Z) es (field A r) -> base_type A = (Xs, T) ->
  list_over hid Z (es ++ vis) Xs q ->
  exists S_ p, from_carrier vis hid (Some Z) es S_ /\ lies_over hid Z (es ++ vis) S_ p /\
    ((Xs = [S_] /\ q = p) \/
      exists flip k, Xs = on_disk flip S_ k /\ q = list_proj flip S_ k (core_at (es ++ vis) Z) p).
Proof.
  intros valid base list_projection.
  remember (es ++ vis) as scope eqn:scope_eq in list_projection.
  destruct list_projection as [hid' Z' scope X p projection|hid' Z' scope flip X k p projection];
    subst scope.
  - exists X, p. split.
    + exact (last_field_carrier_input _ _ _ _ _ _ _ _ _ valid base (or_introl eq_refl)).
    + now split; [|left].
  - exists X, p. split.
    + exact (last_field_carrier_input _ _ _ _ _ _ _ _ _ valid base (or_intror (ex_intro _ flip (ex_intro _ k eq_refl)))).
    + split; [exact projection|].
      right. now exists flip, k.
Qed.
