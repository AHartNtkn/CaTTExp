(* The actual declared field and El lookup determine each over-cell motive. *)
From Stdlib Require Import List Lia.
From CaTTExp.Kernel Require Import Judgments Places.
From CaTTExp.Facts Require Import BaselessValueRowFormation BasedOrdinaryFormation CheckedSignaturePrefixes
  MorphismPrefixFormation MorphismTelescopeFormation OperationFramePlugs OrdinaryCutEntryFormation OverCellPlacement
  OverCellTransportBase PartSourceArity PartSourceScope Presupposition RecordedAmbientMotive
  RecordedSignatureSyntax RelativePlaceLookup RelativePlacementTransport RuleWidths SignaturePrefixes
  SourceSubstitution StructuredCutPredecessors SubstitutionJudgment.
Import ListNotations.

Definition over_cell_record e : option (option nat) :=
  match e with over_cell _ _ _ r | over_cell_first _ r => Some r | _ => None end.

Definition recorded_over_cell es e :=
  all_entries AnySignature [] [] None (e :: es) /\
  exists r, over_cell_record e = Some r /\
    forall k, r = Some k -> empty_or_detached_recorded_cut es k.

Local Lemma covariant_recorded_field_data D A sources X Y r :
  base_of (view A) = Some ([X], Y) -> sources = [of_ty X r] ->
  cov D [] None X -> cov D [] None Y -> recorded D X r ->
  (forall k, r = Some k -> empty_or_detached_recorded_cut D k) ->
  of_maps A /\ sources = with_records (fst (base_type A)) [r] /\
  Forall2 (operation_source D) (fst (base_type A)) [r] /\
  cov (dummies (total mor_size D) ++ D) [] None (wk (total mor_size D) (snd (base_type A))).
Proof.
  intros base -> source target record cuts.
  assert (based : of_maps A).
  { clear -base. induction A; cbn [view base_of of_maps] in *; try discriminate; auto. }
  rewrite map_type_base in base by exact based. injection base as exact_base.
  rewrite exact_base. repeat split; [exact based| |].
  - constructor; [now apply operation_source_at_empty_or_detached_cut|constructor].
  - now apply covariance_after_morphism_dummies.
Qed.

Local Lemma over_cell_cut_data_from_declaration es A R o k g B t u F w c invs r :
  all_entries AnySignature [] [] None es ->
  declared es = (A,R,o) -> A = cell k g B t u ->
  el_of es (target_of A) = Some F ->
  Forall (fun S => recorded es S r) (inputs (view (pT (cell_transport es)))) ->
  (forall k, r = Some k -> empty_or_detached_recorded_cut es k) ->
  forall (e : entry) j,
    (e = over_cell w c invs r \/ e = over_cell_first w r) -> j < mor_size e ->
    let D := cut e j es in let C := part_ty es e j in
    of_maps C /\ part_sources es e j = with_records (fst (base_type C)) [r] /\
    Forall2 (operation_source D) (fst (base_type C)) [r] /\
    cov (dummies (total mor_size D) ++ D) [] None (wk (total mor_size D) (snd (base_type C))).
Proof.
  intros tail declared shape found records cuts e j row inside D C.
  set (W := transport_low_source F (view A)).
  destruct (over_cell_exact_bases es A R o k g B t u F w c invs r declared shape found)
    as (full_0 & full_1 & short_0 & sources & short_sources).
  fold W in full_0, full_1, short_0, sources, short_sources.
  assert (record : recorded es W r).
  {
    assert (base : base_of (view (pT (cell_transport es))) = Some ([W], fam_total F)).
    {
      cbn [part_ty cell_over] in full_0. unfold eq_fst in full_0. now rewrite eqT_base in full_0.
    }
    unfold inputs in records. rewrite base in records. exact (Forall_inv records).
  }
  destruct (placed_cell_transport_covariance es A R o k g B t u F tail declared shape found)
    as (source & total & output_cov).
  fold W in source.
  destruct row as [-> | ->]; cbn [mor_size] in inside.
  - destruct j as [|[|j]]; try lia.
    + unfold D, C. cbn [cut].
      eapply covariant_recorded_field_data; [exact full_0|rewrite sources; now rewrite SourceSubstitution.wk_zero|assumption..].
    + unfold D, C. cbn [cut first_part].
      eapply covariant_recorded_field_data; [exact full_1|apply sources| | | |].
      * exact (covariance_after_detached_prefix [over_cell_first w r] es W I source).
      * exact (covariance_after_detached_prefix [over_cell_first w r] es _ I output_cov).
      * now apply BaselessValueRowFormation.record_after_unit_head.
      * intros q selected. subst r. destruct record as [bound _].
        apply empty_or_detached_recorded_cut_cons; [exact bound|exact I|now apply cuts].
  - assert (zero : j = 0) by lia. subst j.
    unfold D, C. cbn [cut].
    eapply covariant_recorded_field_data; [exact short_0|rewrite short_sources; now rewrite SourceSubstitution.wk_zero|assumption..].
Qed.

Theorem recorded_over_cell_component_placement es e j :
  recorded_over_cell es e -> j < mor_size e ->
  let D := cut e j es in let C := part_ty es e j in
  exists r, of_maps C /\ part_sources es e j = with_records (fst (base_type C)) [r] /\
  Forall2 (operation_source D) (fst (base_type C)) [r] /\
  cov (dummies (total mor_size D) ++ D) [] None (wk (total mor_size D) (snd (base_type C))).
Proof.
  intros [placed (r & selected & cuts)] inside D C.
  assert (head : entry_ok AnySignature [] [] None es e) by now inversion placed.
  assert (tail : all_entries AnySignature [] [] None es) by now inversion placed.
  destruct (declared es) as [[A R] o] eqn:declared.
  assert (data : exists k g B t u F,
    A = cell k g B t u /\ el_of es (target_of A) = Some F /\
    Forall (fun S => recorded es S r) (inputs (view (pT (cell_transport es))))).
  {
    destruct e; try discriminate;
      cbn [over_cell_record] in selected; inversion selected; subst;
      inversion head; subst; rewrite declared in *; cbn [fst] in *.
    all: do 6 eexists; split; [eassumption|split; [|eassumption]].
    all: first [eassumption | match goal with
      shape : ?T = cell _ _ _ _ _ |- el_of _ (target_of ?T) = _ => rewrite shape; eassumption
    end].
  }
  destruct data as (k & g & B & t & u & F & shape & found & records).
  exists r. unfold D, C.
  destruct e as [|proj|v side|T records'|x|w q|w c invs q|kind F0 G0 q faces|w q|w q|F0 G0 q faces];
    try discriminate; cbn [over_cell_record] in selected; injection selected as equal; subst r.
  - exact (over_cell_cut_data_from_declaration es A R o k g B t u F w c invs q
      tail declared shape found records cuts _ j (or_introl eq_refl) inside).
  - exact (over_cell_cut_data_from_declaration es A R o k g B t u F w (var 0) [] q
      tail declared shape found records cuts _ j (or_intror eq_refl) inside).
Qed.

Local Lemma ordinary_cut_component_context es e j :
  mor_size e <= 2 -> j < mor_size e ->
  skipn (entry_size e - S j) (sg_ctx (e :: es)) =
    part_ty es e j :: sg_ctx (cut e j es).
Proof.
  intros bound inside. rewrite cut_context by assumption.
  destruct e; cbn [entry_size mor_size] in *; destruct j as [|[|j]]; try lia;
    try match goal with k : kind, bs : list (tm * tm) |- _ => destruct k, bs end;
    reflexivity.
Qed.

Local Lemma ordinary_cut_arguments Σ Γ es e j σ :
  mor_size e <= 2 -> j < mor_size e ->
  derivable Σ (j_args Γ σ (sg_ctx (e :: es))) ->
  derivable Σ (j_args Γ
    (nth (entry_size e - j - 1) σ (var 0) :: skipn (entry_size e - j) σ)
    (part_ty es e j :: sg_ctx (cut e j es))).
Proof.
  intros bound inside typed.
  assert (positive : j < entry_size e).
  { destruct e; cbn [entry_size mor_size] in *; try lia; destruct k, bs; cbn in *; lia. }
  pose proof (arguments_length _ _ _ _ typed) as width.
  rewrite sg_ctx_length in width. cbn [total] in width.
  assert (split_at : forall (u : list tm) n, n < length u ->
    skipn n u = nth n u (var 0) :: skipn (S n) u).
  {
    intros u n. revert u.
    induction n as [|n IH]; intros [|t u] within; cbn [length] in within; try lia.
    - reflexivity.
    - cbn [skipn nth]. apply IH. lia.
  }
  pose proof (arguments_skipn Σ Γ (entry_size e - S j) σ (sg_ctx (e :: es)) typed) as args.
  rewrite ordinary_cut_component_context, split_at in args by (assumption || lia).
  replace (entry_size e - j - 1) with (entry_size e - S j) by lia.
  replace (entry_size e - j) with (S (entry_size e - S j)) by lia.
  exact args.
Qed.

Local Lemma over_cell_morphism_width e r :
  over_cell_record e = Some r -> 0 < mor_size e <= 2.
Proof. destruct e; cbn [over_cell_record mor_size]; intro tag; try discriminate; lia. Qed.

Theorem checked_over_cell_cut_components Σ d es e :
  definitions_ok Σ -> recorded_over_cell es e ->
  (forall j, j < mor_size e -> checked_suffix_morphisms Σ d (cut e j es)) ->
  ordinary_cut_component_formation Σ d es e.
Proof.
  intros checked supported available Γ σ τ h j inside any premises σ_typed τ_typed D s t ones morphism.
  destruct supported as [placed (r & selected & cuts)].
  destruct (over_cell_morphism_width e r selected) as [_ bound].
  assert (noncarrier : e <> carrier) by (intros ->; discriminate).
  assert (nonfamily : forall v side, e <> el v side) by (intros v side ->; discriminate).
  pose proof (cut_signature d es e j bound inside any) as any_cut.
  pose proof (cut_signature_premises Σ Γ d es e j bound inside premises) as data_cut.
  destruct (recorded_over_cell_component_placement es e j
    ltac:(split; [exact placed|now exists r]) inside) as (q & maps & sources & records & guard).
  fold D in any_cut, data_cut, records, guard.
  set (A := part_ty es e j) in *.
  set (x := nth (entry_size e - j - 1) σ (var 0)) in *.
  set (y := nth (entry_size e - j - 1) τ (var 0)) in *.
  pose proof (ordinary_cut_arguments Σ Γ es e j σ bound inside σ_typed) as left.
  pose proof (ordinary_cut_arguments Σ Γ es e j τ bound inside τ_typed) as right.
  fold D A x s in left. fold D A y t in right.
  pose proof (Logic.proj1 (arguments_ext_iff _ _ _ _ _ _) left) as [source typed_x].
  destruct (checked_predecessor_frame_data Σ Γ d D s checked any_cut data_cut source (available j inside))
    as (frame & identity & frames & framesW).
  assert (formed : derivable Σ (j_ctx (A :: sg_ctx D ++ Γ))).
  {
    pose proof (Forall_inv premises) as whole.
    change (derivable Σ (j_ctx (sg_ctx (e :: es) ++ Γ))) in whole.
    rewrite <- (firstn_skipn (entry_size e - S j) (sg_ctx (e :: es))), <- app_assoc,
      ordinary_cut_component_context in whole by assumption.
    exact (context_suffix Σ _ _ whole).
  }
  destruct (CheckedSignaturePrefixes.checked_signature_scopes Σ Γ d _ checked any premises)
    as [scope context].
  destruct (ordinary_component_sources_scoped (length Γ) AnySignature d es e j None
    noncarrier bound inside placed scope context) as (_ & _ & _ & _ & scoped).
  fold D in scoped. rewrite sources in scoped.
  assert (field_sources : part_sources D (field A [q]) 0 = part_sources es e j).
  { cbn [part_sources]. rewrite OperationFramePlugs.map_field_inputs by exact maps. symmetry. exact sources. }
  pose proof (checked_ordinary_component_and_identity Σ Γ d D (field A [q]) A [q] s t h x y
    checked any_cut data_cut eq_refl eq_refl maps ltac:(now rewrite field_sources)
    records guard ltac:(now rewrite field_sources, sources) ltac:(reflexivity) ltac:(reflexivity)
    formed left right frame frames framesW morphism identity) as result.
  cbn [comp_ty one_comp cut entry_size skipn nth Nat.sub] in result.
  rewrite field_sources in result.
  unfold s, t, x, y, A in result.
  destruct e; cbn [over_cell_record] in selected; try discriminate; exact result.
Qed.
