From CaTTExp Require Import Syntax DagTable DagIndexed DagFreeVars DagSchedule DagQueryEq Pure CattSide.

Definition catt_hint count (index : @indexed Empty_set) :=
  let cache := fv_index index count in
  fun c A => catt_head_hint index cache c A.

Lemma catt_hint_sound count index c A D B t u :
  indexed_sound index -> ctx_at (decoded index) c = Some D ->
  eval_rty (decoded index) A = Some (arr B t u) ->
  catt_hint count index c A = true -> catt_side D B t u = true.
Proof.
  intros consistent. unfold catt_hint.
  exact (catt_head_hint_sound index (fv_index index count) c D A B t u
    (fv_index_sound index consistent count)).
Qed.

Definition check_scheduled_catt := check_scheduled_with pure catt_side catt_hint.
Definition check_scheduled_catt_sound :=
  check_scheduled_with_sound pure catt_side catt_hint catt_hint_sound.

Definition check_external_catt := check_external_with pure catt_side catt_hint.
Definition check_external_catt_sound :=
  check_external_with_sound pure catt_side catt_hint catt_hint_sound.
