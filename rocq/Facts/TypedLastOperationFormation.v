(* Last placement and displayed typing supply the ordinary operation fragment. *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import AmbientLiftFormation JudgmentPresentations LastCommaCovariance LastOrdinaryTargets
  LiftCarrierFormation Presupposition RecordedSignatureFormation RecordedSignatureSyntax
  TypedLastRecordedSources.
Import ListNotations.

Inductive last_carrier_map_entries : list entry -> Prop :=
| last_carrier_map_empty : last_carrier_map_entries []
| last_carrier_map_carrier es :
    last_carrier_map_entries es -> last_carrier_map_entries (carrier :: es)
| last_carrier_map_field es Xs R i :
    last_carrier_map_entries es -> carrier_at es i ->
    last_carrier_map_entries (field (maps Xs (var i)) R :: es).

Local Lemma last_carrier_map_not_over_core es Z :
  last_carrier_map_entries es -> ~ over_core Z es.
Proof.
  intro simple.
  assert (plain : Forall (fun e => match e with
    | carrier | field (maps _ (var _)) _ => True
    | _ => False
    end) es) by (induction simple; now constructor).
  apply Forall_rev in plain.
  unfold over_core. intro impossible.
  destruct (rev es) as [|e tail]; [exact impossible|].
  destruct e; try exact impossible.
  destruct tail as [|e tail]; [exact impossible|].
  pose proof (Forall_inv (Forall_inv_tail plain)) as valid.
  destruct e; try exact impossible; try contradiction.
  destruct A as [|Xs X|]; try contradiction.
  destruct X; try contradiction. unfold core in impossible. discriminate.
Qed.

Inductive last_plain_map_entries : list entry -> Prop :=
| last_plain_map_empty : last_plain_map_entries []
| last_plain_map_carrier es :
    last_plain_map_entries es -> last_plain_map_entries (carrier :: es)
| last_plain_map_entry es A R :
    last_plain_map_entries es ->
    (ordinary_comma_target es (snd (base_type A)) \/
      from_carrier [] [] None es (snd (base_type A))) ->
    last_plain_map_entries (field A R :: es).

Lemma last_plain_map_field es Xs Z R :
  last_plain_map_entries es ->
  (over_ctx (total entry_size es) Z \/ from_carrier [] [] None es Z) ->
  last_plain_map_entries (field (maps Xs Z) R :: es).
Proof.
  intros layout target. apply last_plain_map_entry; [exact layout|].
  destruct target as [[W <-]|source].
  - left. apply ordinary_target_ambient.
  - now right.
Qed.

Local Lemma last_plain_field_properties es A R :
  entry_ok LastOnly [] [] None es (field A R) ->
  ordinary_comma_target es (snd (base_type A)) \/ from_carrier [] [] None es (snd (base_type A)) ->
  of_maps A /\ operation_target es (snd (base_type A)).
Proof.
  intros placed target.
  inversion placed as [| | |? ? ? ? ? ? ? _ based _ between _| | | | | | |]; subst.
  split; [exact based|]. destruct target as [ordinary|source].
  - now apply operation_ordinary_comma_target.
  - apply operation_from_carrier_target; [exact source|].
    inversion between; subst; try discriminate. now rewrite app_nil_r in *.
Qed.

Theorem formed_last_plain_map_operations Σ Γ es :
  last_plain_map_entries es -> all_entries LastOnly [] [] None es ->
  derivable Σ (j_ctx (sg_ctx es ++ Γ)) -> operation_entries es.
Proof.
  induction 1 as [|es layout IH|es A R layout IH target]; intros placed formed.
  - constructor.
  - inversion placed; subst. constructor. eapply IH; [eassumption|].
    change (derivable Σ (j_ctx ([star] ++ (sg_ctx es ++ Γ)))) in formed.
    now apply (context_suffix Σ [star] _) in formed.
  - inversion placed as [|? ? ? ? ? ? earlier head]; subst.
    destruct (last_plain_field_properties _ _ _ head target) as [based target_ok].
    apply operation_field_at; [|exact based|exact target_ok|].
    + apply IH; [exact earlier|].
      change (derivable Σ (j_ctx ([A] ++ (sg_ctx es ++ Γ)))) in formed.
      now apply (context_suffix Σ [A] _) in formed.
    + eapply typed_last_operation_sources; [|exact head|exact formed].
      exact (last_prefix_has_no_base _ _ _ _ _ earlier eq_refl).
Qed.

Theorem formed_last_carrier_map_operations Σ Γ es :
  last_carrier_map_entries es -> all_entries LastOnly [] [] None es ->
  derivable Σ (j_ctx (sg_ctx es ++ Γ)) -> operation_entries es.
Proof.
  intros layout. apply formed_last_plain_map_operations.
  induction layout.
  - apply last_plain_map_empty.
  - now apply last_plain_map_carrier.
  - apply last_plain_map_field; [assumption|]. right. now apply from_X.
Qed.

Local Lemma last_plain_map_signature_operations Σ Γ es :
  last_plain_map_entries es -> all_entries LastOnly [] [] None es ->
  last_signature_over Σ Γ es -> operation_entries es.
Proof.
  intros layout ordinary signature.
  apply signature_over_iff in signature.
  exact (formed_last_plain_map_operations Σ Γ es layout ordinary
    (Forall_inv (Forall_inv_tail signature))).
Qed.

Theorem last_plain_map_lift_rule_formation Σ Γ es s i A ps :
  definitions_ok Σ -> last_plain_map_entries es -> all_entries LastOnly [] [] None es ->
  rule_tm Σ Γ (lft (Sg Last es) s i) = Some (ps, A) ->
  Forall (derivable Σ) ps -> derivable Σ (j_ty Γ A).
Proof.
  intros checked layout ordinary row premises.
  destruct (lift_rule_inputs _ _ _ _ _ _ _ row premises) as (_ & _ & signature & _).
  exact (operation_lift_rule_formation _ _ _ _ _ _ _ _ checked
    (last_plain_map_signature_operations Σ Γ es layout ordinary signature) row premises).
Qed.

Theorem last_plain_map_lift_contraction_formation Σ Γ es s T δ :
  definitions_ok Σ -> last_plain_map_entries es -> all_entries LastOnly [] [] None es ->
  telescope_contracts Σ Γ (eLift (Sg Last es) s) T δ ->
  derivable Σ (j_ctx (T ++ Γ)) /\ derivable Σ (j_args Γ δ T).
Proof.
  intros checked layout ordinary contract.
  destruct (lift_contraction_inputs _ _ _ _ _ _ _ contract) as (signature & _ & _).
  exact (operation_lift_contraction_formation _ _ _ _ _ _ _ checked
    (last_plain_map_signature_operations Σ Γ es layout ordinary signature) contract).
Qed.

Theorem last_plain_map_mor_rule_formation Σ Γ es s T δ :
  definitions_ok Σ -> last_plain_map_entries es -> all_entries LastOnly [] [] None es ->
  telescope_contracts Σ Γ (eMor (Sg Last es) s) T δ ->
  derivable Σ (j_ctx (T ++ Γ)) /\ derivable Σ (j_args Γ δ T).
Proof.
  intros checked layout ordinary contract.
  destruct (operation_mor_contraction_inputs _ _ _ _ _ _ _ contract) as (display & _).
  exact (operation_mor_rule_formation _ _ _ _ _ _ _ checked
    (formed_last_plain_map_operations Σ Γ es layout ordinary display) contract).
Qed.

Theorem last_signature_carrier_map_operations Σ Γ es :
  last_carrier_map_entries es -> last_signature_over Σ Γ es -> operation_entries es.
Proof.
  intros layout signature. inversion signature as [P placement checked]; subst P.
  eapply (formed_last_carrier_map_operations Σ Γ); [exact layout| |exact (Forall_inv checked)].
  destruct placement as [ordinary|Z sliced core_projection slice].
  - now inversion ordinary.
  - exfalso. exact (last_carrier_map_not_over_core _ _ layout core_projection).
Qed.

Theorem last_carrier_map_lift_rule_formation Σ Γ es s i A ps :
  definitions_ok Σ -> last_carrier_map_entries es ->
  rule_tm Σ Γ (lft (Sg Last es) s i) = Some (ps, A) ->
  Forall (derivable Σ) ps -> derivable Σ (j_ty Γ A).
Proof.
  intros checked layout row premises.
  destruct (lift_rule_inputs _ _ _ _ _ _ _ row premises) as (_ & _ & signature & _).
  exact (operation_lift_rule_formation _ _ _ _ _ _ _ _ checked
    (last_signature_carrier_map_operations Σ Γ es layout signature) row premises).
Qed.

Theorem last_carrier_map_lift_contraction_formation Σ Γ es s T δ :
  definitions_ok Σ -> last_carrier_map_entries es ->
  telescope_contracts Σ Γ (eLift (Sg Last es) s) T δ ->
  derivable Σ (j_ctx (T ++ Γ)) /\ derivable Σ (j_args Γ δ T).
Proof.
  intros checked layout contract.
  destruct (lift_contraction_inputs _ _ _ _ _ _ _ contract) as (signature & _ & _).
  exact (operation_lift_contraction_formation _ _ _ _ _ _ _ checked
    (last_signature_carrier_map_operations Σ Γ es layout signature) contract).
Qed.

Theorem last_carrier_map_mor_rule_formation Σ Γ es s T δ :
  definitions_ok Σ -> last_carrier_map_entries es -> last_signature_over Σ Γ es ->
  telescope_contracts Σ Γ (eMor (Sg Last es) s) T δ ->
  derivable Σ (j_ctx (T ++ Γ)) /\ derivable Σ (j_args Γ δ T).
Proof.
  intros checked layout signature contract.
  exact (operation_mor_rule_formation _ _ _ _ _ _ _ checked
    (last_signature_carrier_map_operations Σ Γ es layout signature) contract).
Qed.
