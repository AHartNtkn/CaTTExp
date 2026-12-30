(* The actual structured source action at the checked recorded prefix. *)
From Stdlib Require Import List Lia PeanoNat.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import BasedSourceActions CheckedSignaturePrefixes CoreCovariance EqualityTelescopeFormation MorphismPrefixFormation
  LastCommaCovariance MorphismTelescopeFormation OrdinaryMorphismFormation Presupposition PlacesAmbientSyntax
  PullbackFormation RecordedOperationFormation RecordedSourceActions RecordedSignatureSyntax RelativePlacementViews RenamingSound RuleWidths SourceSubstitution
  StructureSourceSubstitution StructuredBaseGenericAction StructuredHiddenPlacement StructuredValueGenericPlacement
  StructuredValueInputs StructuredValueProjectionTyping StructuredValueTransport Substitution SubstitutionJudgment.
Import ListNotations.

Theorem checked_structure_action_at_prefix Σ Γ d es σ τ h Z P :
  definitions_ok Σ -> any_signature (Sg d es) -> Forall (derivable Σ) (sg_ok Γ (Sg d es)) ->
  over_core Z (entries P) -> star_term es [] None (structure Z P) ->
  derivable Σ (j_tm (sg_ctx es ++ Γ) (gen P 0) star) ->
  derivable Σ (j_args Γ σ (sg_ctx es)) -> derivable Σ (j_args Γ τ (sg_ctx es)) ->
  let Q := Sg d es in let n := sg_size Q in let m := sg_mor Q in let k := n + m in
  let F := morphism_frame Q σ in let Δ := F ++ Γ in
  let Q' := wk_sg k Q in let ones := one_mor d es σ in
  let S := val_source (structure Z P) in
  cov es [] None S -> cov (dummies m ++ es) [] None (wk m S) ->
  derivable Σ (j_ctx Δ) -> checked_suffix_frames Σ Δ d (entries Q') ->
  derivable Σ (j_args Γ h (mor_ctx Q σ τ ones)) ->
  derivable Σ (j_args Γ ones (mor_ctx Q σ σ ones)) ->
  exists f, source_map self_pull d es σ τ h ones (of_value (structure Z P) (Some (length es))) =
    Some ([sub (at_ σ) (gen P 0)], f) /\
  derivable Σ (j_tm Γ f (maps [sub (at_ σ) (gen P 0)] (sub (at_ τ) (gen P 0)))).
Proof.
  intros checked any premises core value typed source target Q n m k F Δ Q' ones S covariant covariance frame frames morphism identity.
  set (w := structure Z P). set (w0 := sub_value (at_ σ) w).
  set (w1 := sub_value (at_ τ) w).
  set (g := fun i => if i <? n then var (m + i) else var (i + m)).
  set (wg := sub_value g w). set (Y := val_source w0). set (W := val_total w0).
  set (C := structured_base_motive d es σ w).
  set (Sh := fun args => con (ordinary_motive (eMor Q σ)) C (id_ob Y) args).
  set (Shg := con (ordinary_motive (eMor Q' (map (wk k) σ)))
    (ren_ty (wk_in k k) C) (id_ob (wk k Y)) (vs 0 k)).
  destruct (any_signature_entries _ any) as [bz placed].
  destruct (CheckedSignaturePrefixes.checked_signature_scopes Σ Γ d es checked any premises) as [scope display].
  pose proof (morphism_frame_arguments_at_placement Σ Γ d es σ τ h placed scope display
    source target morphism) as actual.
  pose proof (morphism_frame_arguments_at_placement Σ Γ d es σ σ ones placed scope display
    source source identity) as point_args.
  change (derivable Σ (j_args Γ (morphism_point Q σ) F)) in point_args.
  pose proof (ordinary_morphism_contraction Σ Γ Q σ any premises source) as contract.
  destruct (StructuredValueProjectionTyping.structured_value_projection_typed _ _ _ _ checked core typed)
    as [source_type _].
  destruct (instantiate_checked_structure_boundary Σ Γ (sg_ctx es) σ Z P
    checked core typed source) as (W_typed & Y_typed & q_typed).
  destruct (instantiate_checked_structure_boundary Σ Γ (sg_ctx es) τ Z P
    checked core typed target) as (W1_typed & Y1_typed & q1_typed).
  fold w w0 W Y in W_typed, Y_typed, q_typed. fold w w1 in W1_typed, Y1_typed, q1_typed.
  pose proof (structured_base_action_in_generic_frame Σ Γ d es σ Z P checked any premises core source
    frames frame source_type covariant covariance) as generic_base.
  fold w Q F n m k Δ Q' ones S w0 Y C Shg in generic_base.
  assert (mark : val_source wg = wk m S).
  { unfold wg, w. rewrite structure_source_substitution by exact core.
    fold S g. apply RecordedSourceActions.object_source_body. }
  assert (generic_total : derivable Σ (j_tm Δ (val_total wg) star)).
  {
    change (derivable Σ (j_tm Δ (sub g (gen P 0)) star)).
    unfold g. rewrite RecordedSourceActions.object_source_body.
    exact (morphism_frame_weakened_object Σ Γ d es σ (gen P 0) checked frame typed).
  }
  assert (generic_projection : derivable Σ (j_tm Δ (val_map wg)
    (maps [val_total wg] (val_source wg)))).
  {
    assert (core_g : over_core (sub g Z) (entries (sub_sg g P))).
    {
      destruct P as [direction esP]. rewrite substitute_entries_direction.
      now apply over_core_substituted_entries.
    }
    exact (Logic.proj2 (StructuredValueProjectionTyping.structured_value_projection_typed Σ Δ
      (sub g Z) (sub_sg g P) checked core_g generic_total)).
  }
  assert (frame_width : length F = k) by apply morphism_frame_width.
  assert (W_frame : derivable Σ (j_tm Δ (wk k W) star)).
  { pose proof (weaken_typed_term_aligned Σ Γ F W star checked frame W_typed) as image.
    now rewrite frame_width in image. }
  assert (Y_frame : derivable Σ (j_tm Δ (wk k Y) star)).
  { pose proof (weaken_typed_term_aligned Σ Γ F Y star checked frame Y_typed) as image.
    now rewrite frame_width in image. }
  assert (source_image : val_source (wk_value k w0) = wk k Y).
  {
    unfold w0, w, Y, wk_value. rewrite Substitution.ren_value_as_sub,
      StructureSourceSubstitution.structure_source_substitution_after by exact core.
    symmetry. apply wk_as_sub.
  }
  set (B := eqT star (val_total (wk_value k w0))
    (pull (val_total wg) (wk k Y) (val_source wg) (val_map wg) Shg)).
  assert (B_formed : derivable Σ (j_ty Δ B)).
  {
    unfold B. apply equality_type_formation_at_last_gap.
    - eapply derive; [apply r_star|now constructor; [exact frame|constructor]].
    - exact W_frame.
    - apply pull_typed; [exact checked|exact generic_total|exact Y_frame| |exact generic_projection|].
      + rewrite mark. exact (morphism_frame_weakened_object Σ Γ d es σ S checked frame source_type).
      + rewrite mark. exact generic_base.
  }
  pose proof (structured_value_instance_placement _ _ _ _ (at_ σ) value) as instance.
  pose proof (placed_entries_detached _ _ _ _ _ placed) as detached.
  pose proof (fixed_structured_value_placement_in_frame es _ detached instance) as left.
  fold w0 n m in left. fold k in left.
  pose proof (structured_generic_value_placement es _ value) as right.
  fold n m g w wg in right.
  assert (outer : over_ctx (total entry_size (dummies m ++ es)) (wk k Y)).
  { rewrite total_entry_size_app, morphism_dummies_width, Nat.add_comm. now exists Y. }
  assert (widthσ : length σ = n).
  { unfold n, Q, sg_size. rewrite <- sg_ctx_length. now apply (arguments_length Σ Γ). }
  assert (widthτ : length τ = n).
  { unfold n, Q, sg_size. rewrite <- sg_ctx_length. now apply (arguments_length Σ Γ). }
  assert (widthh : length h = m).
  {
    pose proof (arguments_length _ _ _ _ actual) as size.
    unfold F in size. rewrite morphism_frame_width, length_app, widthτ in size.
    fold Q n m in size. lia.
  }
  assert (widthones : length ones = m) by apply one_mor_length.
  pose proof (structured_source_point_from_base_covariance Σ Γ d es σ Z P checked core typed source
    covariance contract frame point_args) as point.
  fold w w0 Q n m k C Y W in point.
  set (p := con (ordinary_motive (ePt false 1 (maps [Y] Y) (id_ob Y)))
      (eqT star (wk 2 W) (pull (wk 2 W) (wk 2 Y) (wk 2 Y) (wk 2 (val_map w0)) (var 1)))
      (fst (self_pull W Y (val_map w0)))
      [conb (ordinary_motive (eMor Q σ)) C (id_ob Y);
       con (ordinary_motive (eMor (wk_sg 0 Q) (map (wk 0) σ)))
         (ren_ty (wk_in k 0) C) (id_ob (wk 0 Y)) (ones ++ σ)]).
  change (derivable Σ (j_tm Γ p (Inv1 W (pull W Y Y (val_map w0)
    (con (ordinary_motive (eMor (wk_sg 0 Q) (map (wk 0) σ)))
      (ren_ty (wk_in k 0) C) (id_ob (wk 0 Y)) (ones ++ σ)))))) in point.
  rewrite StructureSourceSubstitution.wk_sg_zero, StructureSourceSubstitution.wk_in_zero, wk_zero in point.
  assert (wk_args_zero : forall s, map (wk 0) s = s).
  { induction s as [|t ts IH]; cbn [map]; [reflexivity|now rewrite wk_zero, IH]. }
  rewrite wk_args_zero in point.
  change (derivable Σ (j_tm Γ p (Inv1 W (pull W Y Y (val_map w0) (Sh (ones ++ σ)))))) in point.
  pose proof (instantiate_structured_comparison_motive d es Z P σ σ ones core widthones widthσ) as at_point.
  change (B[^ morphism_point Q σ] = Inv1 W (pull W Y Y (val_map w0) (Sh (ones ++ σ)))) in at_point.
  rewrite <- at_point in point.
  set (M := family_motive Q σ [wk k Y] (Some (Cocart, After))
    (motive_direct (wk_value k w0)) (motive_after wg Shg)).
  set (κ := con M B p (h ++ τ)).
  assert (comparison : derivable Σ (j_tm Γ κ (B[^ h ++ τ]))).
  {
    unfold κ, M, B. unfold B in B_formed, point. rewrite <- source_image in outer, Y_frame, B_formed, point |- *.
    eapply structured_comparison_contraction; eassumption.
  }
  pose proof (instantiate_structured_comparison_motive d es Z P σ τ h core widthh widthτ) as at_actual.
  change (B[^ h ++ τ] = Inv1 W (pull (val_total w1) Y (val_source w1) (val_map w1) (Sh (h ++ τ)))) in at_actual.
  rewrite at_actual in comparison.
  assert (not_component : source_comp_index es S = None).
  { unfold S. rewrite structure_source_is_core by exact core. reflexivity. }
  destruct (object_naturality_source_typed Σ Γ d es σ τ h S checked not_component covariance
    source_type source target contract frame actual) as [_ base_action].
  unfold object_source_map in base_action. rewrite not_component in base_action. cbv beta iota zeta in base_action.
  rewrite RecordedSourceActions.object_source_body in base_action. fold Q n m k in base_action.
  assert (inst_source : sub (at_ σ) S = Y).
  { symmetry. exact (structure_source_substitution (at_ σ) Z P core). }
  assert (inst_target : sub (at_ τ) S = val_source w1).
  { symmetry. exact (structure_source_substitution (at_ τ) Z P core). }
  assert (motive_shape : C = maps [wk k Y] (wk m S)).
  { exact (structured_base_motive_as_maps d es σ Z P core). }
  rewrite inst_source, inst_target in base_action.
  change (derivable Σ (j_tm Γ (con (ordinary_motive (eMor Q σ))
    (maps [wk k Y] (wk m S)) (id_ob Y) (h ++ τ)) (maps [Y] (val_source w1)))) in base_action.
  rewrite <- motive_shape in base_action.
  change (derivable Σ (j_tm Γ (Sh (h ++ τ)) (maps [Y] (val_source w1)))) in base_action.
  pose proof (structured_action_from_comparison Σ Γ W (val_total w1) Y (val_source w1) (val_map w1)
    (Sh (h ++ τ)) κ checked W_typed W1_typed Y_typed Y1_typed q1_typed base_action comparison) as action.
  eexists. split; [|exact action].
  cbv beta iota zeta delta [source_map]. rewrite Nat.sub_diag. cbn [firstn skipn total].
  set (lowered := tr_value (nat -> nat) (fun f i => var (f i)) up_ren (fun i => i - 0) w).
  assert (zero : lowered = w).
  {
    unfold lowered. rewrite Substitution.ren_value_as_sub.
    destruct traverse_identity as (_ & _ & _ & _ & _ & ident & _).
    apply ident. intro i. now rewrite Nat.sub_0_r.
  }
  rewrite zero. unfold w at 1. cbv iota. fold Q n m k w0 wg w1 W Y C Shg.
  change (total entry_size es) with n. change (total mor_size es) with m. fold k g wg.
  assert (C_raw : maps [val_source (wk_value k w0)] (val_source wg) = C) by reflexivity.
  rewrite C_raw. fold Shg.
  rewrite source_image. fold B ones p M κ.
  rewrite StructureSourceSubstitution.wk_sg_zero,
    StructureSourceSubstitution.wk_in_zero, wk_zero, wk_args_zero.
  reflexivity.
Qed.

Lemma structured_source_map_at_record d es Z P r Z0 P0 σ τ h ones :
  let later := source_later es r in let earlier := source_earlier es r in
  let a := total entry_size later in let b := total mor_size later in
  structure Z P = wk_value a (structure Z0 P0) ->
  source_map self_pull d es σ τ h ones (of_value (structure Z P) (Some r)) =
  source_map self_pull d earlier (skipn a σ) (skipn a τ) (skipn b h) (skipn b ones)
    (of_value (structure Z0 P0) (Some (length earlier))).
Proof.
  intros later earlier a b lowered.
  change (structure Z P = structure (wk a Z0) (wk_sg a P0)) in lowered.
  rewrite lowered.
  cbv beta iota zeta delta [source_map]. fold later earlier a b.
  rewrite Nat.sub_diag. cbn [firstn skipn total].
  rewrite lower_weakened_structure.
  assert (zero : tr_value (nat -> nat) (fun f i => var (f i)) up_ren
    (fun i => i - 0) (structure Z0 P0) = structure Z0 P0).
  {
    rewrite Substitution.ren_value_as_sub.
    destruct traverse_identity as (_ & _ & _ & _ & _ & ident & _).
    apply ident. intro i. now rewrite Nat.sub_0_r.
  }
  now rewrite zero.
Qed.

Local Lemma structured_source_covariance es Z P :
  star_term es [] None (structure Z P) -> cov es [] None (val_source (structure Z P)).
Proof.
  intro value. inversion value; subst.
  match goal with
  | base : cov es [] None Z \/ _ |- _ =>
    destruct base as [direct|impossible]; [|discriminate impossible];
    rewrite structure_source_is_core by assumption; now apply covariance_of_core
  end.
Qed.

Theorem checked_structured_action_at_record Σ Γ d es Z P r σ τ h :
  definitions_ok Σ -> any_signature (Sg d es) ->
  Forall (derivable Σ) (sg_ok Γ (Sg d es)) ->
  star_term es [] None (structure Z P) -> recorded es (gen P 0) (Some r) ->
  derivable Σ (j_tm (sg_ctx es ++ Γ) (gen P 0) star) ->
  Forall no_base_entry (source_later es r) ->
  derivable Σ (j_args Γ σ (sg_ctx es)) -> derivable Σ (j_args Γ τ (sg_ctx es)) ->
  let ones := one_mor d es σ in
  derivable Σ (j_args Γ h (mor_ctx (Sg d es) σ τ ones)) ->
  let earlier := source_earlier es r in let a := total entry_size (source_later es r) in
  let s := skipn a σ in let t := skipn a τ in
  let Q := Sg d earlier in let F := morphism_frame Q s in
  let Q' := wk_sg (sg_size Q + sg_mor Q) Q in
  derivable Σ (j_ctx (F ++ Γ)) -> checked_suffix_frames Σ (F ++ Γ) d (entries Q') ->
  derivable Σ (j_args Γ (one_mor d earlier s) (mor_ctx Q s s (one_mor d earlier s))) ->
  exists f, source_map self_pull d es σ τ h ones (of_value (structure Z P) (Some r)) =
    Some ([sub (at_ σ) (gen P 0)], f) /\
  derivable Σ (j_tm Γ f (maps [sub (at_ σ) (gen P 0)] (sub (at_ τ) (gen P 0)))).
Proof.
  intros checked any premises value record total_typed_here cut_ok src tgt ones morphism earlier a s t Q F Q' frame frames identity.
  set (later := source_later es r). set (b := total mor_size later).
  assert (layout : later ++ earlier = es) by apply firstn_skipn.
  destruct (checked_signature_suffix Σ Γ d later earlier ltac:(now rewrite layout) ltac:(now rewrite layout))
    as [any_cut premises_cut].
  pose proof (typed_signature_prefix Σ Γ d later earlier σ τ h
    ltac:(rewrite layout; exact (Forall_inv premises))
    ltac:(now rewrite layout) ltac:(now rewrite layout) ltac:(now rewrite layout)) as [_ [src_cut [tgt_cut mor_cut]]].
  assert (core : over_core Z (entries P)) by now inversion value.
  destruct (checked_recorded_structure_at_cut Σ Γ es Z P r checked record core total_typed_here)
    as (Z0 & P0 & lowered & inner & total_typed & _).
  fold earlier a in lowered, total_typed.
  rewrite lowered in value. rewrite <- layout in value at 1.
  pose proof (star_term_after_companion_free_cut later earlier _ cut_ok value) as smaller.
  pose proof (structured_source_covariance earlier Z0 P0 smaller) as base_cov.
  pose proof (RelativePlacementTransport.covariance_after_morphism_dummies earlier _ base_cov) as guard.
  destruct (checked_structure_action_at_prefix Σ Γ d earlier s t (skipn b h) Z0 P0
    checked any_cut premises_cut inner smaller total_typed src_cut tgt_cut base_cov guard
    frame frames mor_cut identity) as (f & computes & typed).
  assert (ones_cut : skipn b ones = one_mor d earlier s).
  {
    pose proof (signature_identity_suffix d later earlier σ) as cut.
    rewrite layout in cut. exact cut.
  }
  assert (bound : a <= total entry_size es).
  { rewrite <- layout, total_entry_size_app. unfold a, later. lia. }
  assert (source_width : length σ = total entry_size es) by (rewrite <- sg_ctx_length; now apply (arguments_length Σ Γ)).
  assert (target_width : length τ = total entry_size es) by (rewrite <- sg_ctx_length; now apply (arguments_length Σ Γ)).
  assert (total_eq : gen P 0 = wk a (gen P0 0)) by exact (f_equal val_total lowered).
  exists f. split.
  - rewrite (structured_source_map_at_record d es Z P r Z0 P0 σ τ h ones lowered).
    change (source_map self_pull d earlier s t (skipn b h) (skipn b ones)
      (of_value (structure Z0 P0) (Some (length earlier))) = Some ([sub (at_ σ) (gen P 0)], f)).
    rewrite ones_cut, computes, total_eq.
    now rewrite RecordedOperationFormation.instantiate_weakened_prefix_source by lia.
  - rewrite total_eq, !RecordedOperationFormation.instantiate_weakened_prefix_source by lia. exact typed.
Qed.

Theorem checked_initial_structured_action_at_record Σ Γ d es e Z P r σ τ h :
  definitions_ok Σ -> any_signature (Sg d (e :: es)) ->
  Forall (derivable Σ) (sg_ok Γ (Sg d (e :: es))) ->
  all_entries AnySignature [] [] None (e :: es) ->
  value_entry e -> part_sources es e 0 = [of_value (structure Z P) (Some r)] ->
  Forall no_base_entry (source_later es r) ->
  derivable Σ (j_args Γ σ (sg_ctx es)) -> derivable Σ (j_args Γ τ (sg_ctx es)) ->
  let ones := one_mor d es σ in
  derivable Σ (j_args Γ h (mor_ctx (Sg d es) σ τ ones)) ->
  let earlier := source_earlier es r in let a := total entry_size (source_later es r) in
  let s := skipn a σ in let t := skipn a τ in
  let Q := Sg d earlier in let F := morphism_frame Q s in
  let Q' := wk_sg (sg_size Q + sg_mor Q) Q in
  derivable Σ (j_ctx (F ++ Γ)) -> checked_suffix_frames Σ (F ++ Γ) d (entries Q') ->
  derivable Σ (j_args Γ (one_mor d earlier s) (mor_ctx Q s s (one_mor d earlier s))) ->
  exists f, source_map self_pull d es σ τ h ones (of_value (structure Z P) (Some r)) =
    Some ([sub (at_ σ) (gen P 0)], f) /\
  derivable Σ (j_tm Γ f (maps [sub (at_ σ) (gen P 0)] (sub (at_ τ) (gen P 0)))).
Proof.
  intros checked any premises entries_ok shape sources cut_ok src tgt ones morphism earlier a s t Q F Q' frame frames identity.
  assert (placed : entry_ok AnySignature [] [] None es e) by now inversion entries_ok.
  destruct (StructuredValueInputs.placed_initial_structured_value None es e Z P r shape placed sources)
    as [value record].
  destruct (checked_initial_structured_value Σ Γ d es e Z P r any premises shape sources) as (_ & _ & total).
  exact (checked_structured_action_at_record Σ Γ d es Z P r σ τ h checked
    (any_signature_tail _ _ _ any) (checked_signature_premises_tail _ _ _ _ _ premises)
    value record total cut_ok src tgt morphism frame frames identity).
Qed.

(* The second field of either full row uses the first field's recorded map;
   its extra source, target, and identity arguments precede the record. *)
Theorem full_structured_second_source_action d es e Z P r σ τ h ones x y a b :
  value_entry e -> mor_size e = 2 ->
  part_sources es e 0 = [of_value (structure Z P) (Some r)] ->
  recorded es (gen P 0) (Some r) -> over_core Z (entries P) ->
  map (source_map self_pull d (cut e 1 es) (x :: σ) (y :: τ) (a :: h) (b :: ones))
    (part_sources es e 1) =
  [source_map self_pull d es σ τ h ones (of_value (structure Z P) (Some r))].
Proof.
  intros row width occurrence record core.
  assert (first_width : entry_size (first_part e) = 1 /\ mor_size (first_part e) = 1).
  { destruct e; cbn [value_entry mor_size] in *; try contradiction; try discriminate; now split. }
  assert (second_source : part_sources es e 1 = [of_value (wk_value 1 (structure Z P)) (Some r)]).
  {
    destruct e; cbn [value_entry mor_size] in *; try contradiction; try discriminate;
      cbn [part_sources] in occurrence |- *; rewrite SignatureScope.wk_value_zero in occurrence;
      injection occurrence as value selected; now rewrite value, selected.
  }
  destruct first_width as [ordinary morphism].
  rewrite second_source. cbn [cut map].
  now rewrite structured_source_after_first_part by assumption.
Qed.
