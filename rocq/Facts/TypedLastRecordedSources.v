(* Recorded sources of formed Last signatures. *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import LastCommaCovariance RecordedMotivePlacement RecordedSignatureSyntax
  SignatureProjectionTyping SourceSubstitution.
Import ListNotations.

Theorem typed_last_operation_covariance Σ Γ es bz A R :
  Forall no_base_entry es ->
  entry_ok LastOnly [] [] bz es (field A R) ->
  derivable Σ (j_ctx (sg_ctx (field A R :: es) ++ Γ)) ->
  Forall (cov es [] bz) (fst (base_type A)).
Proof.
  intros no_base placed formed.
  inversion placed as [| | |? ? ? ? ? ? ? _ based records boundaries _| | | | | | |]; subst.
  pose proof (Forall_inv_tail (displayed_field_objects_typed Σ Γ es A R based formed)) as objects.
  inversion boundaries as [| |m vis hid base tail Ks X Ks' Z mode left principal right target safe]; subst;
    try discriminate.
  rewrite app_nil_r in left, right.
  apply Forall_app. split.
  - eapply Forall_impl; [|exact left]. intros K fixed_K. now apply cov_fixed.
  - constructor.
    + assert (typed : derivable Σ (j_tm (sg_ctx es ++ Γ) X star)).
      {
        apply (Logic.proj1 (Forall_forall _ _) objects).
        match goal with layout : _ = fst (base_type A) |- _ => rewrite <- layout end.
        apply in_or_app. right. now left.
      }
      pose proof (checked_covariance_of_from_carrier_after_prefix Σ (sg_ctx es ++ Γ) [] es bz X
        (Forall_nil _) no_base principal) as placed_X.
      cbn [total app] in placed_X. rewrite wk_zero in placed_X. now apply placed_X.
    + eapply Forall_impl; [|exact right]. intros K fixed_K. now apply cov_fixed.
Qed.

Theorem typed_last_operation_sources Σ Γ es A R :
  Forall no_base_entry es ->
  entry_ok LastOnly [] [] None es (field A R) ->
  derivable Σ (j_ctx (sg_ctx (field A R :: es) ++ Γ)) ->
  Forall2 (operation_source es) (fst (base_type A)) R.
Proof.
  intros no_base placed formed.
  pose proof (typed_last_operation_covariance Σ Γ es None A R no_base placed formed) as objects.
  assert (records : Forall2 (recorded es) (fst (base_type A)) R) by now inversion placed.
  apply operation_sources_from_recorded; [exact records|].
  intros X r member record. apply operation_source_from_covariance; [|exact record].
  exact (Logic.proj1 (Forall_forall _ _) objects X member).
Qed.
