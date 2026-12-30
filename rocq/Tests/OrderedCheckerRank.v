From CaTTExp.Checker Require Import Check.
From CaTTExp.Facts Require Import OrderedChecker OrderedDecision RunSound TypingRuleRank.
Import ListNotations.

(* The existing rank ties on the motive type of a two-carrier (mor) row,
   after a derivable prefix. This example needs no reflection hypotheses. *)
Local Definition two_carrier_context := [maps [var 0] (var 0); star].
Local Definition two_carrier_signature := Sg First [carrier; carrier].
Local Definition two_carrier_motive := maps [var 5] (var 5).
Local Definition two_carrier_beta :=
  conb (eMor two_carrier_signature [var 1; var 1]) two_carrier_motive (var 0).
Local Definition two_carrier_result :=
  match rule_tm [] two_carrier_context two_carrier_beta with Some (_, A) => A | None => star end.
Local Definition two_carrier_motive_context :=
  maps [var 4] (var 1) :: maps [var 3] (var 1) :: star :: star :: two_carrier_context.

Example raw_typing_rank_morphism_tie first_last_b any_b displayed_b :
  exists parent child, ordered_call [] first_last_b any_b displayed_b child parent /\
    raw_typing_rank [] parent = 21 /\ raw_typing_rank [] child = 21.
Proof.
  exists (j_tm two_carrier_context two_carrier_beta two_carrier_result),
    (j_ty two_carrier_motive_context two_carrier_motive).
  split; [|split; vm_compute; reflexivity].
  exists [j_side (s_any two_carrier_signature); j_ctx (star :: star :: two_carrier_context);
          j_tm two_carrier_context (var 1) star; j_tm two_carrier_context (var 1) star;
          j_ctx two_carrier_context],
    [j_natural two_carrier_motive_context two_carrier_signature two_carrier_motive no_families;
     j_tm two_carrier_context (var 0) (maps [var 1] (var 1))].
  split; [vm_compute; reflexivity|].
  assert (empty : derivable [] (j_ctx [])) by (eapply derive; [apply r_empty|constructor]).
  apply Forall_forall. intros J listed.
  cbn [In] in listed. destruct listed as [<-|[<-|[<-|[<-|[<-|[]]]]]].
  all: eapply (run_at_sound [] 8 8 []); [exact empty|vm_compute; reflexivity].
Qed.

Example two_carrier_beta_derivable :
  derivable [] (j_tm two_carrier_context two_carrier_beta two_carrier_result).
Proof.
  eapply (run_at_sound [] 8 12 []).
  - eapply derive; [apply r_empty|constructor].
  - vm_compute. reflexivity.
Qed.

Example raw_typing_rank_blocks_the_motive_type :
  check_ranked [] (first_or_last_b 8) (any_signature_b 8) (natural_b 8) (raw_typing_rank [])
    (j_tm two_carrier_context two_carrier_beta two_carrier_result) =
  rank_blocked (j_tm two_carrier_context two_carrier_beta two_carrier_result)
    (j_ty two_carrier_motive_context two_carrier_motive).
Proof. vm_compute. reflexivity. Qed.

Local Definition check := check_ordered [] (first_or_last_b 8) (any_signature_b 8) (natural_b 8).
Local Definition infer := infer_ordered [] (first_or_last_b 8) (any_signature_b 8) (natural_b 8).

Example scheduled_check_accepts_two_carrier_beta :
  check (j_tm two_carrier_context two_carrier_beta two_carrier_result) = fine.
Proof. vm_compute. reflexivity. Qed.

Example scheduled_inference_accepts_two_carrier_beta :
  infer two_carrier_context two_carrier_beta = inl two_carrier_result.
Proof. vm_compute. reflexivity. Qed.

Example scheduled_inference_rejects_an_invalid_prefix :
  let bad := conb (eMor two_carrier_signature [var 1; var 2]) two_carrier_motive (var 0) in
  infer two_carrier_context bad = inr (no_rule (j_tm two_carrier_context (var 2) star)).
Proof. vm_compute. reflexivity. Qed.

Example scheduled_inference_rejects_an_invalid_motive :
  let bad := conb (eMor two_carrier_signature [var 1; var 1]) (maps [var 6] (var 6)) (var 0) in
  infer two_carrier_context bad = inr (no_rule (j_tm two_carrier_motive_context (var 6) star)).
Proof. vm_compute. reflexivity. Qed.

Example scheduled_standalone_naturality_checks_only_its_premises :
  let Γ := [maps [var 0] (var 0)] in
  check (j_natural Γ (Sg First []) (maps [var 0] (var 0)) no_families) = fine /\
  check (j_ctx Γ) = no_rule (j_tm [] (var 0) star).
Proof. vm_compute. split; reflexivity. Qed.
