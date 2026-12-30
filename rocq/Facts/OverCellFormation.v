(* The actual declared field and El lookup determine each over-cell motive. *)
From Stdlib Require Import List Lia.
From CaTTExp.Kernel Require Import Judgments Places.
From CaTTExp.Facts Require Import BaselessValueRowFormation BasedOrdinaryFormation CheckedSignaturePrefixes
  MorphismPrefixFormation MorphismTelescopeFormation OperationFramePlugs OrdinaryCutEntryFormation OverCellPlacement
  OverCellTransportBase PartSourceArity PartSourceScope PlacesAmbientSyntax Presupposition RecordedMotivePlacement
  RecordedSignatureSyntax RelativePlaceLookup RelativePlacementTransport RuleWidths SignaturePrefixes
  SourceSubstitution StructuredCutPredecessors SubstitutionJudgment.
Import ListNotations.

Definition over_cell_record e : option (option nat) :=
  match e with over_cell _ _ _ r | over_cell_first _ r => Some r | _ => None end.

Definition recorded_over_cell_at bz es e :=
  all_entries AnySignature [] [] bz (e :: es) /\
  exists X r, over_cell_record e = Some r /\
    part_sources es e 0 = [of_ty X r] /\ operation_source es X r.

Local Lemma over_cell_declaration es e r {bz} :
  entry_ok AnySignature [] [] bz es e -> over_cell_record e = Some r ->
  exists A R o k g B t u F, declared es = (A,R,o) /\
    A = cell k g B t u /\ el_of es (target_of A) = Some F /\
    Forall (fun S => recorded es S r) (inputs (view (pT (cell_transport es)))).
Proof.
  intros head selected. destruct (declared es) as [[A R] o] eqn:declared.
  exists A, R, o. destruct e; try discriminate;
    cbn [over_cell_record] in selected; inversion selected; subst;
    inversion head; subst; rewrite declared in *; cbn [fst] in *.
  all: do 6 eexists; split; [reflexivity|].
  all: split; [eassumption|split; [|eassumption]].
  all: first [eassumption | match goal with
    shape : ?T = cell _ _ _ _ _ |- el_of _ (target_of ?T) = _ => rewrite shape; eassumption
  end].
Qed.

Local Lemma over_cell_transport_source es A R o k g B t u F :
  declared es = (A,R,o) -> A = cell k g B t u -> el_of es (target_of A) = Some F ->
  inputs (view (pT (cell_transport es))) = [transport_low_source F (view A)].
Proof.
  intros declared shape found.
  assert (transported : cell_transport es = transport (dim (view A)) F (view A) (var o)).
  { unfold cell_transport. rewrite declared. unfold target_fam. now rewrite found. }
  assert (depth : 0 < dim (view A)).
  { rewrite shape. unfold dim. cbn [view faces]. rewrite length_app. cbn [length]. lia. }
  destruct (transport_exact_bases _ F (view A) (var o) eq_refl depth) as [base _].
  rewrite <- transported in base. unfold inputs. now rewrite base.
Qed.

Theorem recorded_over_cell_from_placement es e r {bz} :
  all_entries AnySignature [] [] bz (e :: es) -> over_cell_record e = Some r -> recorded_over_cell_at bz es e.
Proof.
  intros placed selected.
  assert (head : entry_ok AnySignature [] [] bz es e) by now inversion placed.
  assert (tail : all_entries AnySignature [] [] bz es) by now inversion placed.
  destruct (over_cell_declaration es e r head selected)
    as (A & R & o & k & g & B & t & u & F & declared & shape & found & records).
  pose proof (over_cell_transport_source es A R o k g B t u F declared shape found) as inputs_eq.
  rewrite inputs_eq in records.
  destruct (placed_cell_transport_covariance es A R o k g B t u F tail declared shape found)
    as (source & _).
  split; [exact placed|].
  exists (transport_low_source F (view A)), r. split; [exact selected|]. split.
  - destruct e; try discriminate;
      cbn [over_cell_record] in selected; injection selected as <-;
      cbn [part_sources]; rewrite inputs_eq;
      cbn [with_records map combine fst snd]; now rewrite wk_zero.
  - exact (operation_source_from_covariance _ _ _ source (Forall_inv records)).
Qed.

Local Lemma covariant_recorded_field_data D A sources X Y r :
  base_of (view A) = Some ([X], Y) -> sources = [of_ty X r] ->
  operation_source D X r -> cov D [] None Y ->
  of_maps A /\ sources = with_records (fst (base_type A)) [r] /\
  Forall2 (operation_source D) (fst (base_type A)) [r] /\
  cov (dummies (total mor_size D) ++ D) [] None (wk (total mor_size D) (snd (base_type A))).
Proof.
  intros base -> source target.
  assert (based : of_maps A).
  { clear -base. induction A; cbn [view base_of of_maps] in *; try discriminate; auto. }
  rewrite map_type_base in base by exact based. injection base as exact_base.
  rewrite exact_base. repeat split; [exact based| |].
  - now constructor.
  - now apply covariance_after_morphism_dummies.
Qed.

Local Lemma over_cell_cut_data_from_declaration es A R o k g B t u F w c invs r {bz} :
  all_entries AnySignature [] [] bz es ->
  declared es = (A,R,o) -> A = cell k g B t u ->
  el_of es (target_of A) = Some F ->
  forall (e : entry) j X,
    (e = over_cell w c invs r \/ e = over_cell_first w r) -> j < mor_size e ->
    part_sources es e 0 = [of_ty X r] -> operation_source es X r ->
    let D := cut e j es in let C := part_ty es e j in
    of_maps C /\ part_sources es e j = with_records (fst (base_type C)) [r] /\
    Forall2 (operation_source D) (fst (base_type C)) [r] /\
    cov (dummies (total mor_size D) ++ D) [] None (wk (total mor_size D) (snd (base_type C))).
Proof.
  intros tail declared shape found e j X row inside exact_source source D C.
  set (W := transport_low_source F (view A)).
  destruct (over_cell_exact_bases es A R o k g B t u F w c invs r declared shape found)
    as (full_0 & full_1 & short_0 & sources & short_sources).
  fold W in full_0, full_1, short_0, sources, short_sources.
  assert (raw_sources : part_sources es e 0 = [of_ty (wk 0 W) r]).
  { destruct row as [-> | ->]; [exact (sources 0)|exact short_sources]. }
  rewrite raw_sources, wk_zero in exact_source. injection exact_source as <-.
  destruct (placed_cell_transport_covariance es A R o k g B t u F tail declared shape found)
    as (_ & total & output_cov).
  destruct row as [-> | ->]; cbn [mor_size] in inside.
  - destruct j as [|[|j]]; try lia.
    + unfold D, C. cbn [cut].
      eapply covariant_recorded_field_data; [exact full_0|now rewrite sources, wk_zero|exact source|exact total].
    + unfold D, C. cbn [cut first_part].
      eapply covariant_recorded_field_data; [exact full_1|apply sources| |].
      * exact (operation_source_after_entry es (over_cell_first w r) W r source).
      * exact (covariance_after_prefix [over_cell_first w r] es _ output_cov).
  - assert (zero : j = 0) by lia. subst j.
    unfold D, C. cbn [cut].
    eapply covariant_recorded_field_data; [exact short_0|now rewrite short_sources, wk_zero|exact source|exact total].
Qed.

Theorem recorded_over_cell_component_placement es e j {bz} :
  recorded_over_cell_at bz es e -> j < mor_size e ->
  let D := cut e j es in let C := part_ty es e j in
  exists r, of_maps C /\ part_sources es e j = with_records (fst (base_type C)) [r] /\
  Forall2 (operation_source D) (fst (base_type C)) [r] /\
  cov (dummies (total mor_size D) ++ D) [] None (wk (total mor_size D) (snd (base_type C))).
Proof.
  intros [placed (X & r & selected & sources & action)] inside D C.
  assert (head : entry_ok AnySignature [] [] bz es e) by now inversion placed.
  assert (tail : all_entries AnySignature [] [] bz es) by now inversion placed.
  destruct (over_cell_declaration es e r head selected)
    as (A & R & o & k & g & B & t & u & F & declared & shape & found & _).
  exists r. unfold D, C.
  destruct e as [|proj|v side|T records'|x|w q|w c invs q|kind F0 G0 q faces|w q|w q|F0 G0 q faces];
    try discriminate; cbn [over_cell_record] in selected; injection selected as equal; subst r.
  - exact (over_cell_cut_data_from_declaration es A R o k g B t u F w c invs q
      tail declared shape found _ j X (or_introl eq_refl) inside sources action).
  - exact (over_cell_cut_data_from_declaration es A R o k g B t u F w (var 0) [] q
      tail declared shape found _ j X (or_intror eq_refl) inside sources action).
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

Theorem checked_over_cell_cut_components Σ d es e {bz} :
  definitions_ok Σ -> recorded_over_cell_at bz es e ->
  (forall j, j < mor_size e -> checked_suffix_morphisms Σ d (cut e j es)) ->
  ordinary_cut_component_formation Σ d es e.
Proof.
  intros checked supported available Γ σ τ h j inside any premises σ_typed τ_typed D s t ones morphism.
  destruct supported as [placed (X & r & selected & first_sources & first_action)].
  destruct (over_cell_morphism_width e r selected) as [_ bound].
  assert (noncarrier : e <> carrier) by (intros ->; discriminate).
  assert (nonfamily : forall v side, e <> el v side) by (intros v side ->; discriminate).
  pose proof (cut_signature d es e j bound inside any) as any_cut.
  pose proof (cut_signature_premises Σ Γ d es e j bound inside premises) as data_cut.
  destruct (recorded_over_cell_component_placement es e j
    ltac:(split; [exact placed|now exists X, r]) inside) as (q & maps & sources & records & guard).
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
  destruct (ordinary_component_sources_scoped (length Γ) AnySignature d es e j bz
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
