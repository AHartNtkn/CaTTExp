(* Append a field with its base comparison to an ordinary first signature. *)
From CaTTExp.Kernel Require Import Judgments.
Import ListNotations.

Theorem first_signature_append_field_over Sigma Gamma es A record w :
  signature_over Sigma Gamma First es ->
  placed FirstOnly [] [] None (Sg First es) ->
  entry_ok FirstOnly [] [] None es (field A record) ->
  entry_ok FirstOnly [] [] None (field A record :: es) (over w) ->
  closed (over w :: field A record :: es) ->
  derivable Sigma (j_ctx (sg_ctx (over w :: field A record :: es) ++ Gamma)) ->
  first_signature_over Sigma Gamma (over w :: field A record :: es).
Proof.
  intros formed placed_prefix field_place over_place closed_appended context.
  inversion formed as [es' mode premises]; subst es'.
  inversion placed_prefix; subst.
  apply signature_formation.
  - apply ordinary_signature, placed_sg.
    + apply more_entries; [apply more_entries; assumption | exact over_place].
    + constructor; [constructor|]. constructor; [constructor|assumption].
    + exact closed_appended.
  - change (Forall (derivable Sigma)
      (j_ctx (sg_ctx (over w :: field A record :: es) ++ Gamma) :: entry_premises Gamma es)).
    inversion premises as [|head tail old_context remaining]; subst.
    exact (Forall_cons _ context remaining).
Qed.
