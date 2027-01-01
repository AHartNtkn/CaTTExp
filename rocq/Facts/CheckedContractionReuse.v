From Stdlib Require Import Lia.
From CaTTExp.Checker Require Import Check.
From CaTTExp.Facts Require Import CertifiedContractionPoint Equality JudgmentPresentations
  KernelDecidable MorphismContractionComputation NaturalityCheckComplete OrderedFastPath
  PlacementDepthComplete ResultTypeFormation SharedArgumentSubstitution.

Local Lemma argument_component Σ Γ s Δ :
  derivable Σ (j_args Γ s Δ) ->
  forall i, i < length Δ ->
    derivable Σ (j_tm Γ (hd (var 0) (skipn i s))
      (shared_sub_ty (tl (skipn i s)) (nth i Δ star))).
Proof.
  revert s. induction Δ as [|A Δ IH]; intros [|t s] checked i bound;
    try solve [cbn in bound; lia | inversion checked as [J ps rule premises]; inversion rule].
  inversion checked as [J ps rule premises]; subst.
  inversion rule; subst.
  destruct i; cbn [skipn hd tl nth] in *.
  - rewrite shared_sub_ty_eq. exact (Forall_inv (Forall_inv_tail premises)).
  - eapply IH; [exact (Forall_inv premises)|now apply Nat.succ_lt_mono].
Qed.

Definition reuse_stage Σ :=
  check_ordered_stage Σ first_or_last_depth_b any_signature_depth_b displayed_natural_depth_b ordered_fast_depth.

Local Lemma reuse_stage_sound Σ J :
  definitions_ok Σ -> reuse_stage Σ J = fine -> derivable Σ J.
Proof.
  intros definitions success.
  pose proof (check_kernel_correct Σ J definitions) as correct.
  unfold check_kernel, check_ordered_fast, check_ordered_with_fast_depth in correct.
  fold (reuse_stage Σ J) in correct. now rewrite success in correct.
Qed.

Definition prepared_premises_b Σ ps :=
  forallb (fun J => match reuse_stage Σ J with fine => true | _ => false end) ps.

Lemma prepared_premises_sound Σ ps :
  definitions_ok Σ -> prepared_premises_b Σ ps = true -> Forall (derivable Σ) ps.
Proof.
  intros definitions checked. apply Forall_forall. intros J listed.
  apply (Logic.proj1 (forallb_forall _ _) checked) in listed.
  destruct (reuse_stage Σ J) eqn:success; try discriminate.
  now apply reuse_stage_sound.
Qed.

Theorem prepared_contraction_formed Σ Γ E ps width types row suffix :
  definitions_ok Σ ->
  prepare_contraction Γ E = Some (ps, width, types, row, suffix) ->
  Forall (derivable Σ) ps ->
  derivable Σ (j_ctx (force_telescope types ++ Γ)) /\
  forall i, i < width -> derivable Σ (contraction_point_judgment Γ row suffix i).
Proof.
  intros definitions prepared checked.
  pose proof (prepare_contraction_exact Γ E) as exact_views.
  unfold prepared_contraction_spec, prepared_rows_spec in exact_views.
  rewrite prepared, compute_contraction_eq in exact_views.
  destruct (contracts_to Γ E) as [K|] eqn:computed; [|contradiction].
  destruct exact_views as [-> [-> [-> components]]].
  pose proof (Logic.proj2 (computed_telescope_contracts_iff Σ Γ E K computed) checked) as contracted.
  destruct (telescope_formation Σ Γ E (telescope K) (point_ K) definitions contracted)
    as [frame point].
  split; [exact frame|].
  intros i bound. unfold contraction_point_judgment. destruct (components i) as [-> ->].
  now apply argument_component.
Qed.

Theorem kernel_fine_of_derivable Σ J :
  definitions_ok Σ -> derivable Σ J -> check_kernel Σ J = fine.
Proof.
  intros definitions valid.
  apply (Logic.proj2 (check_kernel_b_spec Σ J definitions)) in valid.
  unfold check_kernel_b in valid. now destruct (check_kernel Σ J).
Qed.

CoInductive checked_premises := checked_premises_delay (success : bool).
CoFixpoint delay_checked_premises (compute : unit -> bool) : checked_premises :=
  checked_premises_delay (compute tt).
Definition force_checked_premises (checked : checked_premises) : bool :=
  match checked with checked_premises_delay success => success end.

Record prepared_reuse Σ Γ E ps width types row suffix := PreparedReuse {
  reuse_delay : checked_premises;
  reuse_prepared : prepare_contraction Γ E = Some (ps, width, types, row, suffix);
  reuse_valid : force_checked_premises reuse_delay = true -> Forall (derivable Σ) ps
}.
Arguments reuse_delay {_ _ _ _ _ _ _ _} _.
Arguments reuse_prepared {_ _ _ _ _ _ _ _} _.
Arguments reuse_valid {_ _ _ _ _ _ _ _} _ _.

Definition make_prepared_reuse Σ Γ E ps width types row suffix
    (definitions : definitions_ok Σ)
    (prepared : prepare_contraction Γ E = Some (ps, width, types, row, suffix))
    : prepared_reuse Σ Γ E ps width types row suffix :=
  PreparedReuse Σ Γ E ps width types row suffix
    (delay_checked_premises (fun _ => prepared_premises_b Σ ps)) prepared
    (prepared_premises_sound Σ ps definitions).

Lemma prepared_reuse_formed Σ Γ E ps width types row suffix
    (reuse : prepared_reuse Σ Γ E ps width types row suffix) :
  definitions_ok Σ -> force_checked_premises (reuse_delay reuse) = true ->
  derivable Σ (j_ctx (force_telescope types ++ Γ)) /\
  forall i, i < width -> derivable Σ (contraction_point_judgment Γ row suffix i).
Proof.
  intros definitions success.
  exact (prepared_contraction_formed Σ Γ E ps width types row suffix definitions
    (reuse_prepared reuse) (reuse_valid reuse success)).
Qed.

Definition prepared_subject Γ types row suffix (point_index : option nat) :=
  match point_index with
  | None => j_ctx (force_telescope types ++ Γ)
  | Some i => contraction_point_judgment Γ row suffix i
  end.

Definition checked_prepared_target Σ Γ E ps width types row suffix
    (reuse : prepared_reuse Σ Γ E ps width types row suffix) (target : option nat) :=
  match target with None => true | Some i => i <? width end &&
  force_checked_premises (reuse_delay reuse).

Theorem checked_prepared_target_exact Σ Γ E ps width types row suffix
    (reuse : prepared_reuse Σ Γ E ps width types row suffix) target :
  definitions_ok Σ -> checked_prepared_target Σ Γ E ps width types row suffix reuse target = true ->
  check_kernel Σ (prepared_subject Γ types row suffix target) = fine.
Proof.
  intros definitions checked. unfold checked_prepared_target in checked.
  apply andb_true_iff in checked as [bound successes].
  destruct (prepared_reuse_formed Σ Γ E ps width types row suffix reuse definitions successes)
    as [frame point].
  apply kernel_fine_of_derivable; [exact definitions|].
  destruct target as [i|]; cbn [prepared_subject] in *; [apply point; now apply Nat.ltb_lt | exact frame].
Qed.
