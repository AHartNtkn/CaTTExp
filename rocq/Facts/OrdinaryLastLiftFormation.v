(* Formation of checked Last operations in the carrier-map and ordinary branches. *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import AmbientLiftFormation BasedSignatureFormation JudgmentPresentations
  LastCommaCovariance LiftCarrierFormation Presupposition RecordedSignatureFormation
  RecordedSignatureSyntax RelativePlacementTransport StructuredLiftFormation
  TypedLastRecordedSources TypedLastStarCovariance.
Import ListNotations.

(* Last placement and displayed typing supply the ordinary operation fragment. *)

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
    last_plain_map_entries es -> last_plain_map_entries (field A R :: es).

Local Lemma last_plain_field_properties es A R :
  entry_ok LastOnly [] [] None es (field A R) ->
  of_maps A /\ operation_target es (snd (base_type A)).
Proof.
  intros placed.
  inversion placed as [| | |? ? ? ? ? ? ? _ based _ between _| | | | | | |]; subst.
  split; [exact based|].
  inversion between; subst; try discriminate.
  constructor; now rewrite app_nil_r in *.
Qed.

Theorem formed_last_plain_map_operations Σ Γ es :
  last_plain_map_entries es -> all_entries LastOnly [] [] None es ->
  derivable Σ (j_ctx (sg_ctx es ++ Γ)) -> operation_entries es.
Proof.
  induction 1 as [|es layout IH|es A R layout IH]; intros placed formed.
  - constructor.
  - inversion placed; subst. constructor. eapply IH; [eassumption|].
    change (derivable Σ (j_ctx ([star] ++ (sg_ctx es ++ Γ)))) in formed.
    now apply (context_suffix Σ [star] _) in formed.
  - inversion placed as [|? ? ? ? ? ? earlier head]; subst.
    destruct (last_plain_field_properties _ _ _ head) as [based target_ok].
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
  - now apply last_plain_map_entry.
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

(* The ordinary Last branch of the checked lift rule supplies Any placement. *)

Theorem formed_baseless_last_star_entry_covariant_source Σ Γ es k F G r bs :
  all_entries LastOnly [] [] None es ->
  star_term es [] None F -> star_term es [] None G -> val_source F = val_source G ->
  from_carrier [] [] None es (val_source F) ->
  derivable Σ (j_ctx (sg_ctx (star_cell k F G r bs :: es) ++ Γ)) ->
  cov es [] None (val_source F).
Proof.
  intros earlier left right same local formed.
  pose proof (last_prefix_has_no_base _ _ _ _ _ earlier eq_refl) as no_base.
  pose proof (formed_star_entry_types_total_target _ _ _ _ _ _ _ _ formed) as typed.
  remember (snd (star_ends F G)) as w eqn:ordered in typed.
  assert (term : star_term es [] None w).
  { rewrite ordered. unfold star_ends. now destruct (star_sign F G). }
  assert (source_eq : val_source w = val_source F).
  { rewrite ordered. unfold star_ends. destruct (star_sign F G); cbn [snd]; congruence. }
  assert (where_from : from_carrier [] [] None es (val_source w)) by now rewrite source_eq.
  rewrite <- source_eq. clear ordered source_eq.
  inversion term as [vis hid b S t N H family|vis hid b N H family|vis hid b Z P m mode base place slice_core sliced]; subst.
  - apply (covariance_after_arbitrary_cut [canonical_first (fam_total H); carrier]).
    eapply (checked_covariance_of_from_carrier_after_prefix Σ
      ([maps [var 0] (wk 1 (fam_total H)); star] ++ sg_ctx es ++ Γ)
      [canonical_first (fam_total H); carrier] es None S).
    + repeat constructor.
    + exact no_base.
    + exact where_from.
    + exact (TypedLastStarCovariance.checked_pull_source_under_prefix _ _ _ _ _ _ _ typed).
  - destruct (family_base_and_total_over_last _ _ _ _ no_base family) as [N_over _].
    apply cov_fixed, fixed_over. now rewrite app_nil_r.
  - exfalso. apply (TypedLastStarCovariance.core_is_not_from_carrier es None Z).
    now rewrite <- (structure_source_is_core Z P slice_core).
Qed.

Local Lemma last_baseless_entry_cases es e :
  entry_ok LastOnly [] [] None es e ->
  e = carrier \/ (exists A R, e = field A R) \/
  (exists k F G r bs, e = star_cell k F G r bs).
Proof.
  intro placed. inversion placed; subst; try contradiction.
  - now left.
  - right; left. now do 2 eexists.
  - right; right. now do 5 eexists.
Qed.

Theorem formed_baseless_last_placement_in_any Σ Γ es :
  all_entries LastOnly [] [] None es ->
  derivable Σ (j_ctx (sg_ctx es ++ Γ)) ->
  all_entries AnySignature [] [] None es.
Proof.
  induction es as [|e es IH]; intros placed formed; [constructor|].
  assert (tail : all_entries LastOnly [] [] None es) by now inversion placed.
  assert (head : entry_ok LastOnly [] [] None es e) by now inversion placed.
  assert (formed_tail : derivable Σ (j_ctx (sg_ctx es ++ Γ))).
  {
    change (derivable Σ (j_ctx ((map (part_ty es e) (rev (seq 0 (entry_size e))) ++ sg_ctx es) ++ Γ))) in formed.
    rewrite <- app_assoc in formed. exact (context_suffix Σ _ (sg_ctx es ++ Γ) formed).
  }
  constructor; [exact (IH tail formed_tail)|].
  destruct (last_baseless_entry_cases es e head) as [-> | [(A & R & ->) | (k & F & G & r & bs & ->)]].
  - inversion head; subst. now apply ok_carrier.
  - destruct (last_plain_field_properties es A R head) as (maps & target).
    pose proof (last_prefix_has_no_base _ _ _ _ _ tail eq_refl) as no_base.
    pose proof (typed_last_operation_sources Σ Γ es A R no_base head formed) as sources.
    eapply StructuredLiftFormation.ordinary_supported_entry_any; [|exact head].
    apply ordinary_head_field; [exact maps|exact sources|exact (operation_target_covariant es _ target)].
  - inversion head; subst. rewrite !app_nil_r in *.
    assert (covariant : cov es [] None (val_source F)).
    {
      eapply formed_baseless_last_star_entry_covariant_source;
        [exact tail|eassumption|eassumption|eassumption| |exact formed].
      match goal with local : LastOnly = LastOnly -> _ |- _ => exact (local eq_refl) end.
    }
    apply ok_star_cell; try rewrite app_nil_r; try solve [assumption|discriminate].
    all: intro mode; first [discriminate mode|exact covariant].
Qed.

Theorem baseless_last_lift_contraction_formation Σ Γ es s T δ :
  definitions_ok Σ -> all_entries LastOnly [] [] None es ->
  telescope_contracts Σ Γ (eLift (Sg Last es) s) T δ ->
  derivable Σ (j_ctx (T ++ Γ)) /\ derivable Σ (j_args Γ δ T).
Proof.
  intros checked placed contract.
  destruct (lift_contraction_inputs _ _ _ _ _ _ _ contract) as (signature & _).
  pose proof (Forall_inv (Forall_inv_tail (Logic.proj1 (signature_over_iff _ _ _ _) signature))) as formed.
  exact (baseless_placed_lift_contraction_formation Σ Γ Last es s T δ
    checked (formed_baseless_last_placement_in_any Σ Γ es placed formed) contract).
Qed.

Theorem baseless_last_lift_rule_formation Σ Γ es s i A ps :
  definitions_ok Σ -> all_entries LastOnly [] [] None es ->
  rule_tm Σ Γ (lft (Sg Last es) s i) = Some (ps, A) ->
  Forall (derivable Σ) ps -> derivable Σ (j_ty Γ A).
Proof.
  intros checked placed rule data.
  destruct (lift_rule_inputs Σ Γ _ s i A ps rule data) as (_ & _ & signature & _).
  pose proof (Forall_inv (Forall_inv_tail (Logic.proj1 (signature_over_iff _ _ _ _) signature))) as formed.
  exact (baseless_placed_lift_rule_formation Σ Γ Last es s i A ps
    checked (formed_baseless_last_placement_in_any Σ Γ es placed formed) rule data).
Qed.
