(* Choice independence from the source typing derivation. *)
From CaTTExp.Kernel Require Import Rules Scope.
From CaTTExp.Facts Require Import ContractionEndpointClosure ContractionLocalRowSupport
  ContractionNameSupport ContractionRank
  ContractionSignatureResults ContractionSignatureSupport ContractionSignatureTelescopeSupport ContractionSupportInduction
  ContractionTelescopeLocalSupport ContractionTelescopeSupport ContractionTypedSupport
  GeneratorRenaming LiftRenaming RenamingInduction RuleWidths SubstitutionJudgment TypingScope.

Local Lemma checked_telescope_support_from_signatures Σ :
  definitions_ok Σ -> checked_signature_display_support Σ -> checked_telescope_support Σ.
Proof.
  intros checked signatures Γ E K row core IH.
  destruct E as [| | | |].
  - eapply point_telescope_dependency_support; eassumption.
  - eapply (lift_telescope_dependency_support Σ); eassumption.
  - eapply (morphism_telescope_dependency_support Σ); eassumption.
  - eapply arrow_telescope_dependency_support; eassumption.
  - eapply residual_telescope_dependency_support; eassumption.
Qed.

Local Lemma generator_row_support Σ Γ P i A ps :
  checked_signature_display_support Σ ->
  rule_tm Σ Γ (gen P i) = Some (ps, A) ->
  Forall (derivable Σ) ps ->
  Forall derivation_support ps ->
  typed_term_support Γ (gen P i) A.
Proof.
  intros signatures row premises IH.
  cbn [rule_tm] in row. destruct (i <? sg_size P) eqn:within; [|discriminate].
  injection row as <- <-.
  pose proof (derivable_side_holds Σ (s_signature P) (Forall_inv premises)) as placed.
  apply typed_generator_support; [exact placed|now apply Nat.ltb_lt|].
  destruct P as [d es].
  apply (signatures Γ d (match d with First => FirstOnly | Last => LastOnly end)).
  - now inversion placed.
  - exact (Forall_inv_tail premises).
  - exact (Forall_inv_tail IH).
Qed.

Local Lemma lift_row_support Σ Γ P s i A ps :
  definitions_ok Σ ->
  checked_signature_display_support Σ ->
  rule_tm Σ Γ (lft P s i) = Some (ps, A) ->
  Forall (derivable Σ) ps ->
  Forall derivation_support ps ->
  typed_term_support Γ (lft P s i) A.
Proof.
  intros checked signatures row premises IH.
  assert (original : derivable Σ (j_tm Γ (lft P s i) A)).
  { eapply derive; [apply r_tm; exact row|exact premises]. }
  destruct (checked_term_scope Σ checked Γ (lft P s i) A original) as [_ [[scope _] _]].
  rewrite LiftRenaming.lift_row in row.
  destruct (i <? sg_mor P) eqn:within; [|discriminate]. injection row as <- <-.
  pose proof (derivable_side_holds Σ (s_signature P) (Forall_inv premises)) as placed.
  pose proof (Forall_inv_tail premises) as full.
  change (Forall (derivable Σ) (sg_ok Γ P ++ [j_args Γ s (sg_ctx (entries P))])) in full.
  apply Forall_app in full as [signature actual].
  pose proof (Forall_inv_tail IH) as support.
  change (Forall derivation_support (sg_ok Γ P ++ [j_args Γ s (sg_ctx (entries P))])) in support.
  apply Forall_app in support as [signature_support arguments].
  destruct P as [d es].
  pose proof (ContractionSignatureTelescopeSupport.checked_signature_context Σ Γ d es checked signature) as context.
  assert (width : length s = sg_size (Sg d es)).
  { pose proof (arguments_length Σ Γ s _ (Forall_inv actual)) as size.
    now rewrite sg_ctx_length in size. }
  apply typed_lift_support; try assumption.
  - now apply Nat.ltb_lt.
  - apply (signatures Γ d (match d with First => FirstOnly | Last => LastOnly end));
      [now inversion placed|exact signature|exact signature_support].
  - exact (Forall_inv arguments).
Qed.

Theorem other_rows_from_signature_display Σ :
  definitions_ok Σ -> checked_signature_display_support Σ -> other_term_support_rows Σ.
Proof.
  intros checked signatures Γ t A ps supported row premises IH.
  destruct t as [| | |E C p e|E C p| | | | |]; try contradiction.
  - eapply (contraction_row_support Σ); try eassumption.
    now apply checked_telescope_support_from_signatures.
  - eapply (contraction_beta_row_support Σ); try eassumption.
    now apply checked_telescope_support_from_signatures.
  - eapply (inverse_row_support Σ); eassumption.
  - eapply (generator_row_support Σ); eassumption.
  - eapply (lift_row_support Σ); eassumption.
  - eapply (arrow_row_support Σ); eassumption.
  - eapply (residual_row_support Σ); eassumption.
Qed.

Corollary contraction_agreement_from_signature_display Σ D s t :
  definitions_ok Σ -> checked_signature_display_support Σ ->
  derivable Σ (j_ctx D) ->
  ct D s -> ct D t ->
  rest s = rest t /\ forall i, i < length D -> kappa s i = kappa t i.
Proof.
  intros checked signatures formed.
  apply (well_formed_contractions_agree_from_original_endpoints Σ D s t checked formed).
  exact (typed_original_endpoint_closure_from_other_rows Σ D checked
    (other_rows_from_signature_display Σ checked signatures) formed).
Qed.

Theorem checked_signature_display_support_from_typing Σ :
  definitions_ok Σ -> checked_signature_display_support Σ.
Proof.
  intros checked Γ d m es. exact (placed_signature_names_closed Σ Γ d m es checked).
Qed.

Theorem formed_derivation_support Σ J :
  definitions_ok Σ -> derivable Σ J -> derivation_support J.
Proof.
  intros checked typed.
  exact (typed_derivation_support_from_other_rows Σ checked
    (other_rows_from_signature_display Σ checked (checked_signature_display_support_from_typing Σ checked))
    J typed).
Qed.

Lemma formed_original_endpoint_closure Σ D :
  definitions_ok Σ -> derivable Σ (j_ctx D) -> original_endpoint_closure D.
Proof.
  intros checked formed. apply (original_endpoints_closed_from_typed_support Σ D checked formed).
  intros Γ B u _ typed. exact (formed_derivation_support Σ (j_tm Γ u B) checked typed).
Qed.

Theorem formed_contraction_endpoint_closure Σ D :
  definitions_ok Σ -> derivable Σ (j_ctx D) -> ranked_endpoint_closure D.
Proof.
  intros checked formed.
  apply (ranked_closure_from_original_endpoints Σ D checked formed).
  exact (formed_original_endpoint_closure Σ D checked formed).
Qed.

Corollary formed_contraction_image_support_closed Σ D st i :
  definitions_ok Σ ->
  derivable Σ (j_ctx D) ->
  steps D (State var (seq 0 (length D))) st ->
  i < length D ->
  dependency_closed (current_dependencies D st) (endpoint_support D (now D st i) (kappa st i)).
Proof.
  intros checked formed path bound.
  apply (contraction_endpoint_support_closed Σ D st (tyat D i) (var i) checked formed
    (formed_original_endpoint_closure Σ D checked formed) path).
  - exact (tyat_scoped D i (checked_context_scope Σ checked D formed)).
  - exact bound.
  - apply typed_variable_support. exact (formed_derivation_support Σ (j_ctx D) checked formed).
Qed.

Theorem well_formed_contractions_agree Σ D s t :
  definitions_ok Σ ->
  derivable Σ (j_ctx D) ->
  ct D s -> ct D t ->
  rest s = rest t /\ forall i, i < length D -> kappa s i = kappa t i.
Proof.
  intros checked formed.
  exact (contraction_agreement_from_signature_display Σ D s t checked
    (checked_signature_display_support_from_typing Σ checked) formed).
Qed.

Corollary well_formed_contraction_entries_agree Σ D s t :
  definitions_ok Σ ->
  derivable Σ (j_ctx D) ->
  ct D s -> ct D t ->
  rest s = rest t /\
  (forall i, In i (rest s) -> now D s i = now D t i) /\
  (forall i, i < length D -> kappa s i = kappa t i).
Proof.
  intros checked formed first second.
  destruct (well_formed_contractions_agree Σ D s t checked formed first second) as [names images].
  split; [exact names|]. split; [|exact images].
  intros i _. unfold now.
  apply (substitute_agree_on_ty_names (length D)); [|].
  - apply tyat_scoped. exact (checked_context_scope Σ checked D formed).
  - intros x used. apply images. exact (ty_name_bound _ _ _ used).
Qed.
