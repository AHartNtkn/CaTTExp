(* Formation of checked First operations from recorded source typing. *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import AmbientLiftFormation JudgmentPresentations LastCommaCovariance
  LiftCarrierFormation Presupposition RecordedMotivePlacement RecordedSignatureFormation
  RecordedSignatureSyntax.
Import ListNotations.

(* Recorded inputs of baseless First fields. *)

Lemma first_field_placement es bz A R :
  entry_ok FirstOnly [] [] bz es (field A R) ->
  of_maps A /\
  (exists i, snd (base_type A) = var i /\ carrier_at es i) /\
  Forall (cov es [] bz) (fst (base_type A)) /\
  Forall2 (recorded es) (fst (base_type A)) R.
Proof.
  intro placed.
  inversion placed as [| | |? ? ? ? ? ? ? _ based records boundaries _| | | | | | |]; subst.
  inversion boundaries as [|? ? ? ? ? ? i _ covariant carrier|]; subst; try discriminate.
  rewrite app_nil_r in covariant.
  split; [exact based|]. split; [|now split].
  exists i. split; [congruence|exact carrier].
Qed.

Theorem first_operation_sources es A R :
  entry_ok FirstOnly [] [] None es (field A R) ->
  Forall2 (operation_source es) (fst (base_type A)) R.
Proof.
  intro placed.
  destruct (first_field_placement _ _ _ _ placed) as (_ & _ & covariant & records).
  apply operation_sources_from_recorded; [exact records|].
  intros X r member record. apply operation_source_from_covariance; [|exact record].
  exact (Logic.proj1 (Forall_forall _ _) covariant X member).
Qed.

(* Lift and morphism formation for First carrier and ordinary field signatures. *)

Inductive first_plain_field_entries : list entry -> Prop :=
| first_plain_empty : first_plain_field_entries []
| first_plain_carrier es :
    first_plain_field_entries es -> first_plain_field_entries (carrier :: es)
| first_plain_field es A R :
    first_plain_field_entries es ->
    first_plain_field_entries (field A R :: es).

Theorem formed_first_plain_operations Σ Γ es :
  first_plain_field_entries es -> all_entries FirstOnly [] [] None es ->
  derivable Σ (j_ctx (sg_ctx es ++ Γ)) -> operation_entries es.
Proof.
  induction 1 as [|es layout IH|es A R layout IH]; intros placed formed.
  - constructor.
  - inversion placed; subst. constructor. apply IH; [assumption|].
    change (derivable Σ (j_ctx ([star] ++ (sg_ctx es ++ Γ)))) in formed.
    now apply (context_suffix Σ [star] _) in formed.
  - inversion placed as [|? ? ? ? ? ? earlier head]; subst.
    assert (prefix : operation_entries es).
    { apply IH; [exact earlier|].
      change (derivable Σ (j_ctx ([A] ++ (sg_ctx es ++ Γ)))) in formed.
      now apply (context_suffix Σ [A] _) in formed. }
    destruct (first_field_placement _ _ _ _ head) as (based & (i & target & carrier) & _).
    apply operation_field_at; [exact prefix|exact based|rewrite target; now apply operation_carrier_target|].
    now apply first_operation_sources.
Qed.

Local Lemma first_plain_entries_not_over_core es bz Z :
  first_plain_field_entries es -> all_entries FirstOnly [] [] bz es -> ~ over_core Z es.
Proof.
  intros simple placed.
  assert (plain : Forall (fun e => match e with
    | carrier => True
    | field A _ => exists i, snd (base_type A) = var i
    | _ => False
    end) es).
  { induction simple as [|es simple IH|es A R simple IH]; [constructor| |].
    - inversion placed; subst. constructor; [exact I|now apply IH].
    - inversion placed as [|? ? ? ? ? ? earlier head]; subst.
      constructor; [|exact (IH earlier)].
      destruct (first_field_placement _ _ _ _ head) as (_ & (i & target & _) & _).
      now exists i. }
  apply Forall_rev in plain.
  unfold over_core. intro impossible.
  destruct (rev es) as [|e tail]; [exact impossible|].
  destruct e; try exact impossible.
  destruct tail as [|e tail]; [exact impossible|].
  pose proof (Forall_inv (Forall_inv_tail plain)) as valid.
  destruct e; try exact impossible; try contradiction.
  destruct valid as [i target]. rewrite impossible in target.
  unfold core in target. discriminate.
Qed.

Theorem first_signature_plain_operations Σ Γ es :
  first_plain_field_entries es -> first_signature_over Σ Γ es -> operation_entries es.
Proof.
  intros layout signature. inversion signature as [P placement checked]; subst P.
  eapply (formed_first_plain_operations Σ Γ); [exact layout| |exact (Forall_inv checked)].
  destruct placement as [ordinary|Z slice core_projection sliced].
  - now inversion ordinary.
  - exfalso. apply (first_plain_entries_not_over_core es (Some Z) Z layout); [now inversion slice|exact core_projection].
Qed.

Theorem first_plain_lift_rule_formation Σ Γ es s i A ps :
  definitions_ok Σ -> first_plain_field_entries es ->
  rule_tm Σ Γ (lft (Sg First es) s i) = Some (ps, A) ->
  Forall (derivable Σ) ps -> derivable Σ (j_ty Γ A).
Proof.
  intros checked layout row premises.
  destruct (lift_rule_inputs _ _ _ _ _ _ _ row premises) as (_ & _ & signature & _).
  exact (operation_lift_rule_formation _ _ _ _ _ _ _ _ checked
    (first_signature_plain_operations Σ Γ es layout signature) row premises).
Qed.

Theorem first_plain_lift_contraction_formation Σ Γ es s T δ :
  definitions_ok Σ -> first_plain_field_entries es ->
  telescope_contracts Σ Γ (eLift (Sg First es) s) T δ ->
  derivable Σ (j_ctx (T ++ Γ)) /\ derivable Σ (j_args Γ δ T).
Proof.
  intros checked layout contract.
  destruct (lift_contraction_inputs _ _ _ _ _ _ _ contract) as (signature & _ & _).
  exact (operation_lift_contraction_formation _ _ _ _ _ _ _ checked
    (first_signature_plain_operations Σ Γ es layout signature) contract).
Qed.

Theorem first_plain_mor_rule_formation Σ Γ es s T δ :
  definitions_ok Σ -> first_plain_field_entries es -> all_entries FirstOnly [] [] None es ->
  telescope_contracts Σ Γ (eMor (Sg First es) s) T δ ->
  derivable Σ (j_ctx (T ++ Γ)) /\ derivable Σ (j_args Γ δ T).
Proof.
  intros checked layout ordinary contract.
  destruct (operation_mor_contraction_inputs _ _ _ _ _ _ _ contract) as (display & _).
  exact (operation_mor_rule_formation _ _ _ _ _ _ _ checked
    (formed_first_plain_operations Σ Γ es layout ordinary display) contract).
Qed.
