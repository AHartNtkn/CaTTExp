(* The projection selected by a sliced last field starts from the
   carrier-dependent source required by the ordinary placement rules. *)
From CaTTExp.Kernel Require Import Places.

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

Theorem last_field_projection_uses_carrier_source hid Z vis es A r Xs T q :
  entry_ok LastOnly vis hid (Some Z) es (field A r) -> base_type A = (Xs, T) ->
  list_over hid Z (es ++ vis) Xs q ->
  exists S_ p, from_carrier vis hid (Some Z) es S_ /\ lies_over hid Z (es ++ vis) S_ p /\
    ((Xs = [S_] /\ q = p) \/
      exists flip k, Xs = on_disk flip S_ k /\ q = list_proj flip S_ k (core_at (es ++ vis) Z) p).
Proof.
  intros valid base list_projection.
  destruct (last_field_has_carrier_source _ _ _ _ _ _ _ _ valid base) as (S_ & carrier & part).
  remember (es ++ vis) as scope eqn:scope_eq in list_projection.
  destruct list_projection as [hid' Z' scope X p projection|hid' Z' scope flip X k p projection];
    subst scope.
  - destruct part as [->|[]]. exists S_, p. now repeat split; try left.
  - assert (same : S_ = X).
    { destruct flip; cbn [on_disk In] in part;
      destruct part as [same|[same|[]]]; try congruence;
      exfalso; subst S_; exact (disk_not_from_carrier _ _ _ _ _ carrier). }
    subst X. exists S_, p. split; [exact carrier|]. split; [exact projection|].
    right. now exists flip, k.
Qed.
