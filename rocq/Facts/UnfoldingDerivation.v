(* Extend the rule-local unfolding proofs to complete derivations. *)
From CaTTExp.Kernel Require Import Judgments Unfolding.
From CaTTExp.Facts Require Import Presupposition UnfoldingContractionRows UnfoldingInverse
  UnfoldingResidual UnfoldingRules.

Section Derivation.
Context (h : nat) (b : tm).
Local Abbreviation U := (unfold_tm h b).
Local Abbreviation T := (unfold_ty h b).
Local Abbreviation Ctx := (unfold_ctx h b).
Local Abbreviation J' := (unfold_judgment h b).

(* Both lift rows and contractions use data computed from signatures.
   Arrow rows and arrow contractions also use the same computed types. *)
Definition unfolding_indexed_rows : Prop :=
  forall Σ Σ' Γ t A ps,
    (match t with gen _ _ | lft _ _ _ | arr _ _ _ _ _ _ _ _ => True | _ => False end) ->
    rule_tm Σ Γ t = Some (ps, A) ->
    rule_tm Σ' (Ctx Γ) (U t) = Some (map J' ps, T A).

Definition unfolding_remaining_contractions : Prop :=
  forall Γ E,
    (match E with eLift _ _ | eMor _ _ | eArr _ _ _ _ _ _ _ => True | _ => False end) ->
    contraction_computation_unfolds h b Γ E.

Lemma unfold_side_rule Σ s :
  (forall P, first_or_last P -> first_or_last (unfold_sg h b P)) ->
  (forall P, any_signature P -> any_signature (unfold_sg h b P)) ->
  side_holds s -> derivable Σ (J' (j_side s)).
Proof.
  intros first_last any valid. cbn [unfold_judgment].
  eapply derive; [apply r_side|constructor].
  destruct s; cbn [unfold_side] in *.
  - now apply unfold_gap.
  - now apply unfold_coherent.
  - now apply unfold_cells.
  - now apply unfold_maps.
  - now apply first_last.
  - now apply any.
Qed.

Lemma unfold_natural_rule Σ Γ P C D :
  displayed_natural (unfold_sg h b P) (T C) (unfold_natural_data h b D) ->
  natural_data_ok (Ctx Γ) (unfold_natural_data h b D) = map J' (natural_data_ok Γ D) ->
  unfolded_rule_premises h b Σ (natural_data_ok Γ D) ->
  derivable Σ (J' (j_natural Γ P C D)).
Proof.
  intros displayed premises_agree premises. cbn [unfold_judgment].
  eapply derive; [exact (r_natural Σ _ _ _ _ displayed)|].
  rewrite premises_agree. now apply Forall_map.
Qed.

Theorem unfold_derivable_from_rows Σ Σ' :
  definitions_ok Σ' -> unfolding_symbol_action h b Σ Σ' ->
  unfolding_indexed_rows -> unfolding_remaining_contractions ->
  (forall P, first_or_last P -> first_or_last (unfold_sg h b P)) ->
  (forall P, any_signature P -> any_signature (unfold_sg h b P)) ->
  (forall P C D, displayed_natural P C D ->
    displayed_natural (unfold_sg h b P) (T C) (unfold_natural_data h b D)) ->
  (forall Γ D, natural_data_ok (Ctx Γ) (unfold_natural_data h b D) = map J' (natural_data_ok Γ D)) ->
  forall J, derivable Σ J -> derivable Σ' (J' J).
Proof.
  intros checked symbols indexed contraction_data first_last any displayed natural_premises.
  assert (contracts : forall Γ E, contraction_computation_unfolds h b Γ E).
  { intros Γ E. destruct E; try solve [apply unfold_point_contraction | apply unfold_residual_contraction].
    all: now apply contraction_data. }
  apply derivable_induction. intros J ps row _ premises.
  pose proof row as original.
  destruct row; try solve [eapply unfold_ordinary_rule; [exact original|exact I|exact premises]].
  - apply rule_tm_iff in H.
    destruct t; try solve [eapply unfold_variable_rule; eassumption |
      eapply unfold_coherence_rule; eassumption | eapply unfold_operation_rule; eassumption].
    all: apply term_derivation_iff; exists (map J' ps); split; [|now apply Forall_map].
    + eapply (unfold_con_row h b Σ Σ'); [apply contracts|exact H].
    + eapply (unfold_conb_row h b Σ Σ'); [apply contracts|exact H].
    + now eapply (unfold_inverse_row h b Σ Σ').
    + eapply (indexed Σ Σ'); [exact I|exact H].
    + eapply (indexed Σ Σ'); [exact I|exact H].
    + eapply (indexed Σ Σ'); [exact I|exact H].
    + now eapply (unfold_residual_row h b Σ Σ').
  - exact (unfold_side_rule Σ' s first_last any H).
  - eapply unfold_natural_rule; [now apply displayed|apply natural_premises|exact premises].
Qed.
End Derivation.
