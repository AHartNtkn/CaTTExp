(* Formation of the actual lift row at any carrier of a signature. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import JudgmentPresentations LiftRenaming Presupposition
  ResidualFormation RuleWidths SubstitutionJudgment TermFormation.
Import ListNotations.

Lemma lift_rule_inputs Σ Γ P s i A ps :
  rule_tm Σ Γ (lft P s i) = Some (ps, A) -> Forall (derivable Σ) ps ->
  i < sg_mor P /\ A = lift_result_type P s i /\
  signature_over Σ Γ (dir_of P) (entries P) /\ derivable Σ (j_args Γ s (sg_ctx (entries P))).
Proof.
  rewrite LiftRenaming.lift_row.
  destruct (i <? sg_mor P) eqn:bound; [|discriminate].
  intros [= <- <-] premises. split; [now apply Nat.ltb_lt|]. split; [reflexivity|].
  apply Forall_cons_iff in premises as [placed premises].
  change (Forall (derivable Σ) (sg_ok Γ P ++ [j_args Γ s (sg_ctx (entries P))])) in premises.
  apply Forall_app in premises as [signature arguments]. split.
  - apply signature_over_iff. destruct P. now constructor.
  - exact (Forall_inv arguments).
Qed.

Lemma typed_argument_at Σ Γ T s i A :
  derivable Σ (j_args Γ s T) -> nth_error T i = Some A ->
  derivable Σ (j_tm Γ (nth i s (var 0)) (A[^ skipn (S i) s])).
Proof.
  revert s i. induction T as [|B T IH]; intros s i typed binding.
  - now destruct i.
  - destruct s as [|t s].
    { pose proof (arguments_length Σ Γ [] (B :: T) typed) as length_eq. discriminate. }
    apply arguments_ext_iff in typed as [tail head].
    destruct i; cbn [nth_error nth skipn] in *.
    + now injection binding as <-.
    + now apply IH.
Qed.

Local Lemma carrier_binding later earlier :
  nth_error (sg_ctx (later ++ carrier :: earlier)) (total entry_size later) = Some star.
Proof.
  induction later as [|e later IH]; [reflexivity|].
  cbn [app sg_ctx total]. rewrite nth_error_app2, length_map, length_rev, length_seq.
  - now replace (entry_size e + total entry_size later - entry_size e) with (total entry_size later) by lia.
  - rewrite length_map, length_rev, length_seq. lia.
Qed.

Local Lemma signature_carrier_argument Σ Γ later earlier s :
  derivable Σ (j_args Γ s (sg_ctx (later ++ carrier :: earlier))) ->
  derivable Σ (j_tm Γ (nth (total entry_size later) s (var 0)) star).
Proof. intro typed. exact (typed_argument_at Σ Γ _ s _ star typed (carrier_binding later earlier)). Qed.

Lemma morphism_carrier_type d later earlier σ τ h ones :
  let j := total entry_size later in
  mor_ty d (later ++ carrier :: earlier) (total mor_size earlier) σ τ h ones =
  maps [nth j σ (var 0)] (nth j τ (var 0)).
Proof.
  cbn zeta. revert σ τ ones. induction later as [|e later IH]; intros σ τ ones.
  - cbn [app mor_ty total nth]. now rewrite Nat.leb_refl.
  - change (mor_ty d (e :: later ++ carrier :: earlier) (total mor_size earlier) σ τ h ones =
      maps [nth (entry_size e + total entry_size later) σ (var 0)]
           (nth (entry_size e + total entry_size later) τ (var 0))).
    cbn [mor_ty].
    assert (before : (total mor_size (later ++ carrier :: earlier) <=? total mor_size earlier) = false).
    { apply Nat.leb_gt. clear IH. induction later; cbn [app total mor_size]; lia. }
    rewrite before, IH, !nth_skipn. reflexivity.
Qed.

Theorem morphism_carrier_type_formation Σ Γ d later earlier σ τ h ones :
  derivable Σ (j_args Γ σ (sg_ctx (later ++ carrier :: earlier))) ->
  derivable Σ (j_args Γ τ (sg_ctx (later ++ carrier :: earlier))) ->
  derivable Σ (j_ty Γ (mor_ty d (later ++ carrier :: earlier) (total mor_size earlier) σ τ h ones)).
Proof.
  intros source target. rewrite morphism_carrier_type. apply maps_formation_iff.
  split; [exact (arguments_source Σ Γ _ _ source)|]. split.
  - exact (signature_carrier_argument Σ Γ _ _ _ target).
  - constructor; [exact (signature_carrier_argument Σ Γ _ _ _ source)|constructor].
Qed.

Theorem lift_carrier_rule_formation Σ Γ d later earlier s A ps :
  rule_tm Σ Γ (lft (Sg d (later ++ carrier :: earlier)) s (total mor_size earlier)) = Some (ps, A) ->
  Forall (derivable Σ) ps -> derivable Σ (j_ty Γ A).
Proof.
  intros row premises.
  destruct (lift_rule_inputs _ _ _ _ _ _ _ row premises) as (_ & -> & signature & arguments).
  pose proof (generated_structure_typed Σ Γ d _ signature) as generators.
  unfold lift_result_type. destruct d; cbn [dir_of entries];
    now apply morphism_carrier_type_formation.
Qed.
