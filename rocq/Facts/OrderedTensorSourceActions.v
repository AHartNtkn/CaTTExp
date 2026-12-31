(* Def 14 (§6). Bundling the individual recorded source actions. *)
From Stdlib Require Import Lia Lists.List.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import BasedSourceActions ContractionReflexivity ContractionReflexivityTyping EqualityTelescopeFormation OrderedTensorBeta OrderedTensorDirectBeta
  OrderedTensorEta OrderedTensorSources PlanarPostcompositionTyping Presupposition ProductProjectionTyping RecordedMotivePlacement RecordedOperationFormation
  RecordedSignatureSyntax RecordedSourceActions ResidualFormation ResultTypeFormation RuleWidths
  SimultaneousWhiskFormation SourceSubstitution Substitution SubstitutionJudgment TermFormation.
Import ListNotations.

Lemma ordered_tensor_operation_source es Xs R :
  Forall2 (operation_source es) Xs R ->
  operation_source es (ordered_tensor_source Xs) (bundled_cutoff R).
Proof.
  intro sources. apply operation_source_from_covariance.
  - apply ordered_tensor_source_covariant.
    induction sources as [|X r Xs R source sources IH]; constructor.
    + exact (operation_source_covariant _ _ _ source).
    + exact IH.
  - apply ordered_tensor_source_recorded.
    induction sources as [|X r Xs R source sources IH]; constructor.
    + exact (operation_source_recorded _ _ _ source).
    + exact IH.
Qed.

Lemma ordered_tensor_source_instantiation f Xs :
  sub f (ordered_tensor_source Xs) = ordered_tensor_source (map (sub f) Xs).
Proof.
  change (gen (sub_sg f (ordered_tensor_signature Xs)) 0 =
    gen (ordered_tensor_signature (map (sub f) Xs)) 0).
  now rewrite ordered_tensor_signature_substitution.
Qed.

Definition tensor_source_action_body d es Xs R σ τ h ones :=
  let targets := map (sub (at_ τ)) Xs in
  let Q := ordered_tensor_source targets in
  let plugs := map (source_map self_pull d es σ τ h ones) (with_records Xs R) in
  term (whisk plugs None (map_cel targets Q (ordered_tensor_generator targets))).

Definition tensor_source_action d es Xs R σ τ h ones :=
  bundle_multimap (map (sub (at_ σ)) Xs) (ordered_tensor_source (map (sub (at_ τ)) Xs))
    (tensor_source_action_body d es Xs R σ τ h ones).

Theorem tensor_source_action_typed Σ Γ d es Xs R σ τ h ones :
  definitions_ok Σ -> any_signature (Sg d es) -> Forall (derivable Σ) (sg_ok Γ (Sg d es)) ->
  Forall2 (operation_source es) Xs R ->
  Forall (fun X => derivable Σ (j_tm (sg_ctx es ++ Γ) X star)) Xs ->
  derivable Σ (j_args Γ σ (sg_ctx es)) ->
  derivable Σ (j_args Γ τ (sg_ctx es)) ->
  derivable Σ (j_args Γ h (mor_ctx (Sg d es) σ τ (one_mor d es σ))) ->
  checked_suffix_frames Σ Γ d es ->
  let Ss := map (sub (at_ σ)) Xs in let Ts := map (sub (at_ τ)) Xs in
  let P := ordered_tensor_source Ss in let Q := ordered_tensor_source Ts in
  let m := tensor_source_action_body d es Xs R σ τ h ones in
  let a := tensor_source_action d es Xs R σ τ h ones in
  derivable Σ (j_tm Γ m (maps Ss Q)) /\
  derivable Σ (j_tm Γ a (maps [P] Q)) /\
  derivable Σ (j_tm Γ (bundle_multimap_direct_beta Ss Q m)
    (eqT (maps Ss Q) (term (postc (map_cel Ss P (ordered_tensor_generator Ss)) Q a)) m)).
Proof.
  intros checked placed premises records values source target morphism frames Ss Ts P Q m a.
  assert (typed_instances : forall s, derivable Σ (j_args Γ s (sg_ctx es)) ->
    Forall (fun X => derivable Σ (j_tm Γ X star)) (map (sub (at_ s)) Xs)).
  { intros s args. apply Forall_map. eapply Forall_impl; [|exact values].
    intros X typed. exact (substitute_relative_term Σ Γ _ s X star checked args typed). }
  pose proof (typed_instances σ source) as Ss_type.
  pose proof (typed_instances τ target) as Ts_type.
  pose proof (arguments_context Σ Γ _ _ target) as context.
  pose proof (ordered_tensor_generator_typed Σ Γ Ts checked context Ts_type) as generator.
  change (derivable Σ (j_tm Γ (ordered_tensor_generator Ts) (maps Ts Q))) in generator.
  pose proof (Logic.proj2 (term_presupposition Σ _ _ _ checked generator)) as generator_type.
  pose proof generator_type as formed.
  apply maps_formation_iff in formed as [_ [Q_type _]].
  pose proof (checked_recorded_operation_plugs Σ Γ d es σ τ h ones Xs R
    checked placed premises records values source target morphism frames) as plugs.
  pose proof (simultaneous_whisk_map_typed Σ Γ Ts Q _ _ generator_type generator plugs) as body.
  assert (domain : flat_ins Ts
    (map (source_map self_pull d es σ τ h ones) (with_records Xs R)) = Ss).
  { apply operation_plug_domains.
    - clear - records. induction records as [|X r rest rs record records IH]; constructor.
      + now apply operation_source_recorded.
      + exact IH.
    - rewrite <- sg_ctx_length. now apply (arguments_length Σ Γ).
    - rewrite <- sg_ctx_length. now apply (arguments_length Σ Γ). }
  rewrite domain in body. fold m in body.
  split; [exact body|]. split.
  - now apply bundle_multimap_typed.
  - now apply bundle_multimap_direct_beta_typed.
Qed.

Theorem ordered_tensor_kernel_source_action_typed Σ Γ d es Xs R σ τ h ones :
  definitions_ok Σ -> any_signature (Sg d es) -> Forall (derivable Σ) (sg_ok Γ (Sg d es)) ->
  Forall2 (operation_source es) Xs R ->
  Forall (fun X => derivable Σ (j_tm (sg_ctx es ++ Γ) X star)) Xs ->
  derivable Σ (j_args Γ σ (sg_ctx es)) ->
  derivable Σ (j_args Γ τ (sg_ctx es)) ->
  derivable Σ (j_args Γ h (mor_ctx (Sg d es) σ τ (one_mor d es σ))) ->
  checked_suffix_frames Σ Γ d es ->
  let P := ordered_tensor_source (map (sub (at_ σ)) Xs) in
  let Q := ordered_tensor_source (map (sub (at_ τ)) Xs) in
  let r := bundled_cutoff R in
  let action := source_map self_pull d es σ τ h ones (of_ty (ordered_tensor_source Xs) r) in
  match r with
  | None => action = None
  | Some _ => exists f, action = Some ([P], f) /\ derivable Σ (j_tm Γ f (maps [P] Q))
  end.
Proof.
  intros checked placed premises records values source target morphism frames P Q r action.
  unfold r in action. destruct (bundled_cutoff R) as [cut|] eqn:cutoff; [|reflexivity].
  pose proof (ordered_tensor_operation_source es Xs R records) as tensor_record.
  rewrite cutoff in tensor_record.
  pose proof (Forall_inv premises) as ctx.
  change (derivable Σ (j_ctx (sg_ctx es ++ Γ))) in ctx.
  pose proof (ordered_tensor_generator_typed Σ (sg_ctx es ++ Γ) Xs checked ctx values) as generator.
  pose proof (Logic.proj2 (term_presupposition Σ _ _ _ checked generator)) as formed.
  apply maps_formation_iff in formed as [_ [typed _]].
  destruct (checked_recorded_object_source_typed Σ Γ d es σ τ h ones (ordered_tensor_source Xs) cut
    checked placed premises tensor_record typed source target morphism frames) as [f [computed typed_f]].
  rewrite !ordered_tensor_source_instantiation in computed.
  exists f. split.
  - exact computed.
  - unfold P, Q. rewrite <- !ordered_tensor_source_instantiation. exact typed_f.
Qed.

Lemma tensor_source_action_body_unrecorded d es Xs R σ τ h ones :
  Forall2 (recorded es) Xs R ->
  length σ = total entry_size es -> length τ = total entry_size es ->
  bundled_cutoff R = None ->
  map (sub (at_ σ)) Xs = map (sub (at_ τ)) Xs /\
  tensor_source_action_body d es Xs R σ τ h ones =
    ordered_tensor_generator (map (sub (at_ σ)) Xs).
Proof.
  intros records widthσ widthτ cutoff.
  set (plugs := map (source_map self_pull d es σ τ h ones) (with_records Xs R)).
  assert (omitted : trivial plugs None = true).
  { unfold plugs. induction records as [|X [r|] Xs R record records IH]; cbn in cutoff;
      try discriminate; [reflexivity|].
    change (trivial (None :: map (source_map self_pull d es σ τ h ones) (with_records Xs R)) None = true).
    unfold trivial in *. cbn. now apply IH. }
  pose proof (operation_plug_domains d es Xs R σ τ h ones records widthσ widthτ) as domains.
  fold plugs in domains. rewrite flat_inputs_without_plugs in domains by exact omitted.
  split; [symmetry; exact domains|].
  unfold tensor_source_action_body. fold plugs.
  now rewrite SimultaneousWhiskFormation.whisk_map_trivial, domains.
Qed.

Theorem tensor_source_action_unrecorded_identity_typed Σ Γ d es Xs R σ τ h ones :
  definitions_ok Σ ->
  Forall2 (recorded es) Xs R ->
  Forall (fun X => derivable Σ (j_tm (sg_ctx es ++ Γ) X star)) Xs ->
  derivable Σ (j_args Γ σ (sg_ctx es)) ->
  derivable Σ (j_args Γ τ (sg_ctx es)) ->
  bundled_cutoff R = None ->
  let Ss := map (sub (at_ σ)) Xs in let P := ordered_tensor_source Ss in
  exists e, derivable Σ (j_tm Γ e
    (eqT (maps [P] P) (tensor_source_action d es Xs R σ τ h ones) (id_ob P))).
Proof.
  intros checked records source_types source target cutoff Ss P.
  destruct (tensor_source_action_body_unrecorded d es Xs R σ τ h ones records
    ltac:(rewrite <- sg_ctx_length; now apply (arguments_length Σ Γ))
    ltac:(rewrite <- sg_ctx_length; now apply (arguments_length Σ Γ)) cutoff)
    as [same body].
  assert (Ss_type : Forall (fun X => derivable Σ (j_tm Γ X star)) Ss).
  { unfold Ss. apply Forall_map. eapply Forall_impl; [|exact source_types].
    intros X typed. exact (substitute_relative_term Σ Γ _ σ X star checked source typed). }
  pose proof (arguments_context Σ Γ _ _ source) as context.
  pose proof (ordered_tensor_generator_typed Σ Γ Ss checked context Ss_type) as generator.
  set (m := ordered_tensor_generator Ss) in *.
  pose proof (Logic.proj2 (term_presupposition Σ _ _ _ checked generator)) as maps_type.
  pose proof maps_type as typed_P. apply maps_formation_iff in typed_P as [_ [P_type _]].
  fold P in P_type, maps_type, generator.
  pose proof (object_identity_typed Σ Γ P P_type) as identity.
  set (c := term (postc (map_cel Ss P m) P (id_ob P))).
  pose proof (planar_postcomposition_typed Σ Γ Ss P P m (id_ob P)
    checked Ss_type P_type P_type generator identity) as c_type.
  fold c in c_type.
  pose proof (planar_postcomposition_right_unit_typed Σ Γ Ss P m checked Ss_type P_type generator) as unit.
  fold c in unit.
  assert (refl : derivable Σ (j_tm Γ (reflT (maps Ss P) m) (eqT (maps Ss P) m m))).
  { apply (refl_at_typed Σ Γ (length Ss) (maps Ss P) m m). exact (equality_type_formation_at_last_gap Σ Γ (maps Ss P) m m maps_type generator generator). }
  pose proof (equality_span_map_typed Σ Γ Ss P m c m _ _
    checked maps_type generator c_type generator unit refl) as compare.
  unfold tensor_source_action. rewrite <- same, body. fold Ss P m.
  eexists. exact (ordered_tensor_planar_eta_typed Σ Γ Ss P m (id_ob P) _
    checked Ss_type P_type generator identity compare).
Qed.

Local Lemma skip_action_prefix {A} (l : list A) a b :
  skipn b (skipn a l) = skipn (a + b) l.
Proof.
  revert l. induction a as [|a IH]; intros [|x l]; cbn; auto.
  now destruct b.
Qed.

Local Lemma recorded_source_action_after_first_entry d e es σ τ h ones X r :
  recorded es X r ->
  source_map self_pull d (e :: es) σ τ h ones (of_ty (wk (entry_size e) X) r) =
  source_map self_pull d es (skipn (entry_size e) σ) (skipn (entry_size e) τ)
    (skipn (mor_size e) h) (skipn (mor_size e) ones) (of_ty X r).
Proof.
  destruct r as [r|]; [|reflexivity].
  intros [within [Y <-]].
  cbn [source_map length]. replace (S (length es) - r) with (S (length es - r)) by lia.
  cbn [firstn skipn total].
  now rewrite wk_add, !unwk_wk, !skip_action_prefix.
Qed.

Theorem recorded_source_action_weakened_prefix d later es σ τ h ones X r :
  recorded es X r ->
  let a := total entry_size later in let b := total mor_size later in
  recorded (later ++ es) (wk a X) r /\
  source_map self_pull d (later ++ es) σ τ h ones (of_ty (wk a X) r) =
  source_map self_pull d es (skipn a σ) (skipn a τ) (skipn b h) (skipn b ones) (of_ty X r).
Proof.
  intro record. revert σ τ h ones.
  induction later as [|e later IH]; intros σ τ h ones; cbn [total skipn app].
  - now rewrite wk_zero.
  - rewrite <- wk_add.
    specialize (IH (skipn (entry_size e) σ) (skipn (entry_size e) τ)
      (skipn (mor_size e) h) (skipn (mor_size e) ones)) as [weakened action].
    split.
    + now apply recorded_source_after_entry.
    + rewrite recorded_source_action_after_first_entry by exact weakened.
      now rewrite action, !skip_action_prefix.
Qed.

Theorem tensor_source_action_weakened_prefix d later es Xs R σ τ h ones :
  Forall2 (recorded es) Xs R ->
  let a := total entry_size later in let b := total mor_size later in
  a <= length σ -> a <= length τ ->
  tensor_source_action d (later ++ es) (map (wk a) Xs) R σ τ h ones =
  tensor_source_action d es Xs R (skipn a σ) (skipn a τ) (skipn b h) (skipn b ones).
Proof.
  intros records a b widthσ widthτ.
  assert (plugs :
    map (source_map self_pull d (later ++ es) σ τ h ones) (with_records (map (wk a) Xs) R) =
    map (source_map self_pull d es (skipn a σ) (skipn a τ) (skipn b h) (skipn b ones)) (with_records Xs R)).
  { induction records as [|X r Xs R record records IH]; [reflexivity|].
    change (source_map self_pull d (later ++ es) σ τ h ones (of_ty (wk a X) r) ::
      map (source_map self_pull d (later ++ es) σ τ h ones) (with_records (map (wk a) Xs) R) =
      source_map self_pull d es (skipn a σ) (skipn a τ) (skipn b h) (skipn b ones) (of_ty X r) ::
      map (source_map self_pull d es (skipn a σ) (skipn a τ) (skipn b h) (skipn b ones)) (with_records Xs R)).
    pose proof (Logic.proj2 (recorded_source_action_weakened_prefix d later es σ τ h ones X r record)) as action.
    fold a b in action. rewrite action.
    now rewrite IH. }
  unfold tensor_source_action, tensor_source_action_body.
  rewrite plugs, !map_map.
  assert (instantiate : forall s, a <= length s ->
    map (fun X => sub (at_ s) (wk a X)) Xs = map (sub (at_ (skipn a s))) Xs).
  { intros s width. apply map_ext. intro X. now apply instantiate_weakened_prefix_source. }
  now rewrite !instantiate.
Qed.
