(* Standalone contractions keep the displayed telescope and its point. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import JudgmentPresentations.
Import ListNotations.

Local Lemma empty_context : derivable [] (j_ctx []).
Proof. eapply derive; [apply r_empty|constructor]. Qed.

Local Lemma object_context Γ :
  derivable [] (j_ctx Γ) -> derivable [] (j_ctx (star :: Γ)).
Proof.
  intros context. eapply derive; [apply r_ext|]. constructor; [|constructor].
  eapply derive; [apply r_star|now constructor].
Qed.

Local Lemma object_type : derivable [] (j_ty [star] star).
Proof. eapply derive; [apply r_star|]. constructor; [apply object_context, empty_context|constructor]. Qed.

Local Lemma object_variable : derivable [] (j_tm [star] (var 0) star).
Proof.
  eapply derive; [apply r_tm; reflexivity|].
  constructor; [apply object_context, empty_context|constructor].
Qed.

Local Lemma equality_premises :
  Forall (derivable []) [j_ty [star] star; j_tm [star] (var 0) star; j_side (s_gap Eq 0 star)].
Proof.
  constructor; [exact object_type|].
  constructor; [exact object_variable|].
  constructor; [|constructor].
  eapply derive; [apply r_side|constructor].
  cbn [side_holds]. split; [discriminate|now split].
Qed.

Example equality_contraction_source :
  telescope_contracts [] [star] (ePt true 0 star (var 0))
    [cell Eq 0 star (var 1) (var 0); star] [refl (view star) (var 0); var 0].
Proof.
  apply telescope_contracts_iff. eexists. split; [reflexivity|].
  repeat split. exact equality_premises.
Qed.

Example equality_contraction_target :
  telescope_contracts [] [star] (ePt false 0 star (var 0))
    [cell Eq 0 star (var 0) (var 1); star] [refl (view star) (var 0); var 0].
Proof.
  apply telescope_contracts_iff. eexists. split; [reflexivity|].
  repeat split. exact equality_premises.
Qed.

Example equality_contraction_refuses_another_point :
  ~ telescope_contracts [] [star] (ePt true 0 star (var 0))
     [cell Eq 0 star (var 1) (var 0); star] [var 0; var 0].
Proof.
  intros wrong. destruct (telescope_contracts_unique _ _ _ _ _ _ _
    equality_contraction_source wrong) as [_ impossible]. discriminate.
Qed.

Local Lemma placed_carrier d : first_or_last (Sg d [carrier]).
Proof.
  destruct d; apply ordinary_signature; constructor.
  all: try solve [constructor; [constructor|apply ok_carrier; exact I]].
  all: try solve [repeat constructor].
Qed.

Local Lemma carrier_signature d : signature_over [] [star] d [carrier].
Proof.
  constructor; [apply placed_carrier|].
  constructor; [apply object_context, object_context, empty_context|constructor].
Qed.

Example first_carrier_over_object : first_signature_over [] [star] [carrier].
Proof. apply carrier_signature. Qed.

Example last_carrier_over_object : last_signature_over [] [star] [carrier].
Proof. apply carrier_signature. Qed.

Local Lemma lift_premises d :
  Forall (derivable [])
    ([j_side (s_signature (Sg d [carrier]))] ++ sg_ok [star] (Sg d [carrier]) ++
       [j_tm [star] (var 0) star; j_ctx [star]]).
Proof.
  apply Forall_app. split.
  - constructor; [|constructor].
    eapply derive; [apply r_side; apply placed_carrier|constructor].
  - apply Forall_app. split.
    + destruct (carrier_signature d). assumption.
    + constructor; [exact object_variable|].
      constructor; [apply object_context, empty_context|constructor].
Qed.

Example first_lift_contraction :
  telescope_contracts [] [star] (eLift (Sg First [carrier]) [var 0])
    [maps [gen (Sg First [carrier]) 0] (var 0)]
    [lft (Sg First [carrier]) [var 0] 0].
Proof.
  apply telescope_contracts_iff. eexists. split; [reflexivity|].
  repeat split. exact (lift_premises First).
Qed.

Example last_lift_contraction :
  telescope_contracts [] [star] (eLift (Sg Last [carrier]) [var 0])
    [maps [var 0] (gen (Sg Last [carrier]) 0)]
    [lft (Sg Last [carrier]) [var 0] 0].
Proof.
  apply telescope_contracts_iff. eexists. split; [reflexivity|].
  repeat split. exact (lift_premises Last).
Qed.

Example morphism_contraction_at_identity :
  telescope_contracts [] [star] (eMor (Sg First [carrier]) [var 0])
    [maps [var 1] (var 0); star]
    [id_ob (var 0); var 0].
Proof.
  apply telescope_contracts_iff. eexists. split; [reflexivity|].
  split; [reflexivity|]. split; [reflexivity|].
  change (Forall (derivable []) [j_side (s_any (Sg First [carrier])); j_ctx [star; star];
    j_tm [star] (var 0) star; j_ctx [star]]).
  constructor.
  - eapply derive; [apply r_side|constructor].
    cbn [side_holds any_signature entries]. split; [left|constructor].
    constructor; [constructor|apply ok_carrier; exact I].
  - constructor; [apply object_context, object_context, empty_context|].
    constructor; [exact object_variable|].
    constructor; [apply object_context, empty_context|constructor].
Qed.

Example multimap_is_a_term_of_map_type :
  multimap_over [] [maps [var 0] (var 0); star] (var 0) [var 1] (var 1).
Proof.
  eapply derive; [apply r_tm; reflexivity|].
  constructor; [|constructor].
  eapply derive; [apply r_ext|].
  constructor; [|constructor].
  eapply derive; [apply r_maps|].
  constructor; [apply object_context, empty_context|].
  repeat constructor; exact object_variable.
Qed.
