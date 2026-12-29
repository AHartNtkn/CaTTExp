(* The kernel's Last placement and displayed typing supply the operation fragment. *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import AmbientLiftFormation JudgmentPresentations LastCommaCovariance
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

Theorem formed_last_carrier_map_operations Σ Γ es :
  last_carrier_map_entries es -> all_entries LastOnly [] [] None es ->
  derivable Σ (j_ctx (sg_ctx es ++ Γ)) -> operation_entries es.
Proof.
  induction 1 as [|es layout IH|es Xs R i layout IH carrier]; intros placed formed.
  - constructor.
  - inversion placed; subst. constructor. eapply IH; [eassumption|].
    change (derivable Σ (j_ctx ([star] ++ (sg_ctx es ++ Γ)))) in formed.
    now apply (context_suffix Σ [star] _) in formed.
  - inversion placed as [|? ? ? ? ? ? earlier head]; subst.
    apply operation_field; [|exact carrier|].
    + apply IH; [exact earlier|].
      change (derivable Σ (j_ctx ([maps Xs (var i)] ++ (sg_ctx es ++ Γ)))) in formed.
      now apply (context_suffix Σ [maps Xs (var i)] _) in formed.
    + eapply typed_last_operation_sources; [|exact head|exact formed].
      exact (last_prefix_has_no_base _ _ _ _ _ earlier eq_refl).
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
