(* Place the two ordinary absolute contraction entries over an existing carrier. *)
From Stdlib Require Import List Lia.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import AbsoluteTruncationContractible CarrierProjectionStep ConeSubstitution CoreCovariance EqualityTelescopeFormation
  NullaryProductFormation PlacesAmbientSyntax Presupposition ProductProjectionTyping
  RelativePlaceLookup RenamingSyntax RuleWidths SourceMap SourceSubstitution SubstitutionJudgment TermFormation TypedRenaming.
Import ListNotations.

Definition append_absolute_contraction es i :=
  let prior := field (absolute_contraction_type (var i)) [None] :: es in
  field (absolute_contraction_equation (var (S i)) (var 0)) [Some (length prior)] :: prior.

Local Lemma absolute_carrier_context Sigma Gamma es i :
  first_signature_over Sigma Gamma es ->
  carrier_at es i ->
  derivable Sigma (j_tm (sg_ctx es ++ Gamma) (var i) star).
Proof.
  intros signature carrier.
  inversion signature as [es' placement premises]; subst es'.
  pose proof (Forall_inv premises) as formed.
  apply (variable_derivable Sigma (sg_ctx es ++ Gamma) i star); [exact formed|].
  inversion carrier as [later earlier]; subst.
  rewrite nth_error_app1.
  - rewrite <- Nat.add_0_r at 1. rewrite CarrierProjectionStep.signature_lookup_after_prefix. reflexivity.
  - rewrite sg_ctx_length. rewrite total_entry_size_app. cbn [total entry_size]. lia.
Qed.

Theorem append_absolute_contraction_arguments_iff Sigma Gamma es i args s e :
  derivable Sigma (j_args Gamma (e :: s :: args) (sg_ctx (append_absolute_contraction es i))) <->
  derivable Sigma (j_args Gamma args (sg_ctx es)) /\
  derivable Sigma (j_tm Gamma s (absolute_contraction_type (at_ args i))) /\
  derivable Sigma (j_tm Gamma e (absolute_contraction_equation (at_ args i) s)).
Proof.
  change (sg_ctx (append_absolute_contraction es i)) with
    (absolute_contraction_equation (var (S i)) (var 0) ::
      absolute_contraction_type (var i) :: sg_ctx es).
  rewrite !arguments_ext_iff, absolute_contraction_type_substitution,
    absolute_contraction_equation_substitution.
  change (at_ (s :: args) (S i)) with (at_ args i).
  tauto.
Qed.

Local Lemma ordinary_field_keeps_unbased es i A R :
  carrier_at es i -> proj_of es i = None -> el_of es i = None ->
  proj_of (field A R :: es) (S i) = None /\
  el_of (field A R :: es) (S i) = None.
Proof.
  intro carrier. apply SourceMap.is_carrier_iff in carrier.
  unfold is_carrier, proj_of, el_of, locate in *.
  change (locate_ [] (field A R :: es) (S i)) with (locate_ [field A R] es (i - 0)).
  rewrite Nat.sub_0_r, (RelativePlaceLookup.locate_accumulated [field A R] es i).
  destruct (locate_ [] es i) as [[[[later e] earlier] j]|]; [|discriminate].
  destruct e; try discriminate.
  destruct later as [|newest later]; [now split|].
  destruct newest; try discriminate; now split.
Qed.

Local Lemma append_plain_absolute_field Sigma Gamma es A R :
  first_signature_over Sigma Gamma es ->
  placed FirstOnly [] [] None (Sg First es) ->
  entry_ok FirstOnly [] [] None es (field A R) ->
  closed (field A R :: es) ->
  derivable Sigma (j_ty (sg_ctx es ++ Gamma) A) ->
  first_signature_over Sigma Gamma (field A R :: es).
Proof.
  intros prior placement field_place closed_after At.
  inversion prior as [old mode premises]; subst old.
  inversion placement; subst.
  apply signature_formation.
  - apply ordinary_signature, placed_sg.
    + now apply more_entries.
    + now constructor.
    + exact closed_after.
  - change (Forall (derivable Sigma)
      (j_ctx (A :: sg_ctx es ++ Gamma) :: entry_premises Gamma es)).
    inversion premises; subst. constructor; [|assumption].
    eapply derive; [apply r_ext|now constructor].
Qed.

Local Lemma absolute_unary_field_placement es A W i records :
  closed es ->
  carrier_at es i ->
  el_of es i = None ->
  of_maps A ->
  base_type A = ([W],var i) ->
  target_of A = i ->
  cov es [] None W ->
  recorded es W records ->
  entry_ok FirstOnly [] [] None es (field A [records]).
Proof.
  intros closed_before carrier no_el maps shape target source recorded_source.
  apply ok_field; try assumption.
  - rewrite shape. repeat constructor; assumption.
  - rewrite shape. cbn [fst snd]. apply between_first; try assumption.
    + reflexivity.
    + rewrite app_nil_r. now constructor.
  - rewrite target. contradiction.
Qed.

Theorem append_absolute_contraction_formed Sigma Gamma es i :
  definitions_ok Sigma ->
  first_signature_over Sigma Gamma es ->
  placed FirstOnly [] [] None (Sg First es) ->
  carrier_at es i ->
  proj_of es i = None ->
  el_of es i = None ->
  first_signature_over Sigma Gamma (append_absolute_contraction es i).
Proof.
  intros checked prior placement carrier no_proj no_el.
  set (A := absolute_contraction_type (var i)).
  set (F := sg_ctx es ++ Gamma).
  pose proof (absolute_carrier_context Sigma Gamma es i prior carrier) as Ct.
  fold F in Ct.
  pose proof (term_context _ _ _ _ Ct) as context.
  pose proof (top_typed Sigma F context) as Tt.
  assert (At : derivable Sigma (j_ty F A)) by (apply NullaryProductFormation.form_maps; try assumption; now constructor).
  set (earlier := field A [None] :: es).
  assert (closed_before : closed es) by (inversion placement; assumption).
  assert (closed_earlier : closed earlier) by exact (conj no_proj no_el).
  assert (source : forall prefix, cov prefix [] None top).
  { intro prefix. apply cov_fixed, fixed_over. rewrite app_nil_r.
    exists top. apply CoreCovariance.wk_top. }
  assert (recorded_source : forall prefix, recorded prefix top None).
  { intro prefix. exists top. apply CoreCovariance.wk_top. }
  assert (field_place : entry_ok FirstOnly [] [] None es (field A [None])).
  { apply (absolute_unary_field_placement es A top i None);
      try assumption; try apply source; try apply recorded_source; reflexivity. }
  assert (earlier_formed : first_signature_over Sigma Gamma earlier).
  { now eapply append_plain_absolute_field. }
  assert (earlier_placed : placed FirstOnly [] [] None (Sg First earlier)).
  { inversion placement; apply placed_sg; [now apply more_entries|now constructor|exact closed_earlier]. }
  pose proof (ordinary_field_keeps_unbased es i A [None] carrier no_proj no_el) as [no_proj' no_el'].
  assert (carrier' : carrier_at earlier (S i)).
  { inversion carrier as [later previous]; subst.
    exact (carrier_at_prefix (field A [None] :: later) previous). }
  assert (Q : derivable Sigma (j_ty (A :: F) (absolute_contraction_equation (var (S i)) (var 0)))).
  { assert (Ct' : derivable Sigma (j_tm (A :: F) (var (S i)) star)).
    { exact (absolute_carrier_context Sigma Gamma earlier (S i) earlier_formed carrier'). }
    pose proof (term_context _ _ _ _ Ct') as context'.
    assert (st : derivable Sigma (j_tm (A :: F) (var 0) (maps [top] (var (S i))))).
    { change (maps [top] (var (S i))) with (wk_ty 1 A).
      apply (variable_derivable Sigma (A :: F) 0 A); [exact context'|]. cbn [nth_error].
      reflexivity. }
    now apply absolute_contraction_equation_formed. }
  apply append_plain_absolute_field with (es := earlier); try assumption.
  - apply (absolute_unary_field_placement _ (absolute_contraction_equation (var (S i)) (var 0))
      (var (S i)) (S i) (Some (length earlier))); try assumption; try reflexivity.
    + apply cov_carrier. now apply RelativePlaceLookup.carrier_is_place.
    + (* The equation uses the carrier itself as its source. *)
      split; [lia|]. rewrite Nat.sub_diag. cbn. exists (var (S i)). apply wk_zero.
  - exact (conj no_proj' no_el').
Qed.

Theorem append_absolute_contraction_iff Sigma Gamma es i args :
  derivable Sigma (j_args Gamma args (sg_ctx es)) ->
  (exists s e, derivable Sigma (j_tm Gamma s (absolute_contraction_type (at_ args i))) /\
    derivable Sigma (j_tm Gamma e (absolute_contraction_equation (at_ args i) s))) <->
  (exists s e, derivable Sigma (j_args Gamma (e :: s :: args)
    (sg_ctx (append_absolute_contraction es i)))).
Proof.
  intro model. split.
  - intros (s & e & st & et). exists s,e.
    apply append_absolute_contraction_arguments_iff. now repeat split.
  - intros (s & e & appended). exists s,e.
    now apply append_absolute_contraction_arguments_iff in appended as [_ fields].
Qed.
