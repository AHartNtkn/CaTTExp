(* Compare the section followed by the diagonal with the repeated model lift. *)
From Stdlib Require Import List Lia.
From CaTTExp.Kernel Require Import Judgments Notions.
From CaTTExp.Facts Require Import AbsoluteParallelConeEta AbsoluteParallelPlacement
  AbsoluteParallelSyntax AbsoluteParallelTyping AbsolutePositiveDelta AbsolutePositiveDiagonalComparison
  AbsolutePositiveRepeat AbsolutePositiveSectionCandidate CarrierSourceFormation CompleteSubstitution
  ConeSubstitution DiagonalIdentitySquare EqualityTelescopeFormation LiftRenaming
  MorphismPrefixFormation MorphismTelescopeFormation OrdinaryLastLiftFormation OrdinaryMorphismFormation
  PasteSubstitution Presupposition ProductProjectionTyping RecordedSignatureFormation RecordedSignatureSyntax RenamingSound
  RenamingSyntax ResidualFormation ResultTypeFormation RuleWidths SourceSubstitution StructuredSource
  StructureSourceSubstitution SubstitutionJudgment TermFormation TypedRenaming.
Import ListNotations.

Local Lemma absolute_cell_operation_entries g n C :
  operation_entries (entries (cell_sg g n C)).
Proof.
  pose proof (AbsolutePositiveDiagonalComparison.absolute_parallel_operation_entries g (S n) C) as ops.
  rewrite absolute_parallel_entries_step in ops.
  rewrite absolute_cell_entries.
  now inversion ops.
Qed.

Local Lemma absolute_cell_mor_width g n C :
  sg_mor (cell_sg g n C) = S (1+2*n).
Proof.
  unfold sg_mor. rewrite absolute_cell_entries.
  change (S (sg_mor (parallel_sg g n C)) = S (1+2*n)).
  rewrite AbsolutePositiveDiagonalComparison.absolute_parallel_mor_width. lia.
Qed.

Local Lemma absolute_cell_frame Sigma Gamma g n C args :
  definitions_ok Sigma -> g <= 1 -> derivable Sigma (j_tm Gamma C star) ->
  let R := cell_sg g n C in
  derivable Sigma (j_args Gamma args (sg_ctx (entries R))) ->
  let D := morphism_frame R args in
  telescope_contracts Sigma Gamma (eMor R args) D (morphism_point R args) /\
  derivable Sigma (j_ctx (D ++ Gamma)) /\
  derivable Sigma (j_args Gamma (morphism_point R args) D) /\
  derivable Sigma (j_args Gamma (lifts R args (sg_mor R) ++ gens R) D).
Proof.
  intros checked gap Ct R source D.
  pose proof (absolute_cell_signature_formed Sigma Gamma g n C checked gap Ct) as signature.
  pose proof (absolute_cell_operation_entries g n C) as fragment.
  inversion signature as [es placement premises]; subst es.
  pose proof (Forall_inv premises) as formed.
  destruct (operation_morphism_contraction_formation Sigma Gamma Last (entries R) args
    checked fragment formed source) as [contract [frame point]].
  destruct (lift_points_formation Sigma Gamma Last (entries R) args checked signature source) as [target lift_t].
  destruct (operation_signature_scopes Sigma Gamma Last (entries R) checked fragment formed) as [place [scope ctx]].
  split; [exact contract|]. split; [exact frame|]. split; [exact point|].
  exact (morphism_frame_arguments Sigma Gamma Last (entries R) args (gens R) (lifts R args (sg_mor R))
    place scope ctx source target lift_t).
Qed.

Local Lemma carrier_tail_frame_lookup later args N :
  total entry_size later = N ->
  sg_mor (Sg Last (later ++ [carrier])) = S N ->
  length args = S N ->
  nth_error (morphism_frame (Sg Last (later ++ [carrier])) args) N =
    Some (maps [wk (S N) (last args (var 0))] (var N)).
Proof.
  intros entry_width mor_width args_width.
  set (R := Sg Last (later ++ [carrier])).
  assert (size : sg_size R = S N).
  { unfold R,sg_size. cbn [entries].
    rewrite CarrierSourceFormation.total_app,entry_width. cbn [total entry_size]. lia. }
  unfold morphism_frame. fold R. rewrite size.
  assert (weak_width : sg_mor (wk_sg (S N) R) = S N).
  { rewrite RuleWidths.wk_signature_mor_length. exact mor_width. }
  rewrite nth_error_app1 by (rewrite mor_ctx_length,weak_width; lia).
  unfold mor_ctx. rewrite nth_error_map, weak_width.
  rewrite (CarrierSourceFormation.nth_error_reversed_sequence N _ 0) by lia.
  cbn [option_map].
  rewrite !StructuredSource.map_wk_zero, StructureSourceSubstitution.wk_sg_zero.
  unfold R.
  change (Some (mor_ty Last (entries (wk_sg (S N) (Sg Last (later ++ [carrier])))) (total mor_size [])
    (wks (S N) args) (vs 0 (S N)) (vs 0 0)
    (wks (S N) (one_mor Last (later ++ [carrier]) args))) =
    Some (maps [wk (S N) (last args (var 0))] (var N))).
  rewrite CarrierSourceFormation.weakened_carrier_type, entry_width.
  unfold wks. rewrite (nth_indep _ _ (wk (S N) (var 0))) by (rewrite length_map; lia).
  rewrite map_nth, (AbsolutePositiveDelta.nth_parallel_last _ _ args_width).
  unfold vs. rewrite map_nth, seq_nth by lia. reflexivity.
Qed.

Local Lemma cell_tail_frame_lookup g n C args :
  let N := 1+2*n in
  length args = S N ->
  nth_error (morphism_frame (cell_sg g n C) args) N =
    Some (maps [wk (S N) (last args (var 0))] (var N)).
Proof.
  intros N width.
  destruct (AbsoluteParallelPlacement.absolute_parallel_fields g n C) as (later & shape & later_width & _).
  pose proof (absolute_cell_entries g n C) as entries_shape.
  rewrite shape in entries_shape.
  change (entries (cell_sg g n C) =
    (field (absolute_parallel_first_ty g n C) [Some 1] :: later) ++ [carrier]) in entries_shape.
  set (tail := field (absolute_parallel_first_ty g n C) [Some 1] :: later) in *.
  assert (whole : cell_sg g n C = Sg Last (tail ++ [carrier])) by exact (f_equal (Sg Last) entries_shape).
  rewrite whole. apply carrier_tail_frame_lookup.
  - unfold tail. cbn [total entry_size]. unfold N. lia.
  - rewrite <- whole. apply absolute_cell_mor_width.
  - exact width.
Qed.

Definition repeat_terminal_lift g n C args :=
  lft (parallel_sg g (S (S n)) C) (absolute_repeat_terminal g n C args) 0.

Local Lemma repeat_terminal_last g n C args :
  2 <= length args ->
  last (absolute_repeat_terminal g n C args) (var 0) = last args (var 0).
Proof.
  destruct args as [|x [|y s]]; cbn [length]; intros enough; try lia.
  reflexivity.
Qed.

Local Lemma repeat_terminal_lift_typed Sigma Gamma g n C args :
  definitions_ok Sigma -> g <= 1 -> 0 < n -> derivable Sigma (j_tm Gamma C star) ->
  derivable Sigma (j_args Gamma args (sg_ctx (entries (cell_sg g n C)))) ->
  derivable Sigma (j_tm Gamma (repeat_terminal_lift g n C args)
    (maps [last args (var 0)] (absolute_parallel_apex g (S (S n)) C))).
Proof.
  intros checked gap positive Ct model.
  pose proof (arguments_length _ _ _ _ model) as width.
  rewrite sg_ctx_length in width.
  change (length args = sg_size (cell_sg g n C)) in width.
  rewrite absolute_cell_size in width.
  pose proof (absolute_parallel_signature_formed Sigma Gamma g (S (S n)) C checked gap Ct) as formed.
  pose proof (absolute_repeat_terminal_typed Sigma Gamma g n C args checked gap positive model) as repeat_t.
  destruct (AbsoluteParallelPlacement.absolute_parallel_fields g (S (S n)) C) as (later & shape & _).
  assert (whole : parallel_sg g (S (S n)) C = Sg Last (later ++ [carrier])) by
    exact (f_equal (Sg Last) shape).
  unfold repeat_terminal_lift,absolute_parallel_apex.
  rewrite shape in formed,repeat_t. rewrite whole.
  pose proof (carrier_tail_lift_typed Sigma Gamma later _ formed repeat_t) as lifted.
  rewrite repeat_terminal_last in lifted by lia. exact lifted.
Qed.

Local Definition repeat_terminal_comparison g n C args :=
  let N := S (1+2*n) in
  let W := last args (var 0) in
  let Z := absolute_parallel_apex g (S (S n)) C in
  eqT (maps [wk (N+N) W] (wk (N+N) Z))
    (thenm (wk (N+N) W) (var (N+(N-1))) (wk (N+N) Z)
      (var (N-1)) (repeat_terminal_lift g n (wk (N+N) C) (vs N N)))
    (wk (N+N) (repeat_terminal_lift g n C args)).

Local Lemma repeat_terminal_comparison_natural g n C args :
  displayed_natural (cell_sg g n C) (repeat_terminal_comparison g n C args) no_families.
Proof.
  set (N := S (1+2*n)).
  set (R := cell_sg g n C).
  assert (width : total entry_size (dummies (sg_mor R) ++ entries R) = N+N).
  { rewrite CarrierSourceFormation.total_app, morphism_dummies_width.
    unfold R. rewrite absolute_cell_mor_width.
    change (N + sg_size (cell_sg g n C) = N+N).
    now rewrite absolute_cell_size. }
  unfold repeat_terminal_comparison. cbv zeta. fold N.
  apply displayed_maps; [constructor| |].
  - cbn [eqT base_type fst snd]. rewrite width. constructor; [eexists; reflexivity|constructor].
  - cbn [eqT base_type fst snd]. apply cov_fixed,fixed_over.
    rewrite app_nil_r,width. eexists; reflexivity.
Qed.

Local Lemma repeat_terminal_comparison_formed Sigma Gamma g n C args :
  definitions_ok Sigma -> g <= 1 -> 0 < n -> derivable Sigma (j_tm Gamma C star) ->
  let R := cell_sg g n C in
  derivable Sigma (j_args Gamma args (sg_ctx (entries R))) ->
  let D := morphism_frame R args in
  let F := D ++ Gamma in
  derivable Sigma (j_ctx F) ->
  derivable Sigma (j_ty F (repeat_terminal_comparison g n C args)).
Proof.
  intros checked gap positive Ct R model D F frame.
  set (N := S (1+2*n)).
  set (Z := absolute_parallel_apex g (S (S n)) C).
  set (W := last args (var 0)).
  assert (size : sg_size R = N) by apply absolute_cell_size.
  pose proof (arguments_length _ _ _ _ model) as width.
  rewrite sg_ctx_length in width.
  change (length args = sg_size R) in width. rewrite size in width.
  set (E := mor_ctx (wk_sg (sg_size R) R) (wks (sg_size R) args) (vs 0 (sg_size R))
    (wks (sg_size R) (one_mor Last (entries R) args))).
  assert (elen : length E = N).
  { unfold E. rewrite mor_ctx_length,RuleWidths.wk_signature_mor_length.
    apply absolute_cell_mor_width. }
  assert (dlen : length D = N+N).
  { change (length (E ++ sg_ctx (entries R)) = N+N).
    rewrite length_app,elen,sg_ctx_length. now change (N + sg_size R = N+N); rewrite size. }
  assert (full_frame : derivable Sigma (j_ctx (E ++ sg_ctx (entries R) ++ Gamma))).
  { now rewrite app_assoc. }
  pose proof (variables_of_weakened_telescope Sigma Gamma (sg_ctx (entries R)) E full_frame) as vars.
  rewrite app_assoc in vars. fold D F in vars.
  rewrite elen, sg_ctx_length in vars.
  change (derivable Sigma (j_args F (vs N (sg_size R))
    (sub_ctx (shift_variables (N+sg_size R)) (sg_ctx (entries R))))) in vars.
  rewrite size in vars.
  assert (sub_context : sg_ctx (entries (cell_sg g n (wk (N+N) C))) =
    sub_ctx (shift_variables (N+N)) (sg_ctx (entries R))).
  { unfold R. pose proof (weakened_operation_signature_context Last (N+N) (entries (cell_sg g n C))
      (absolute_cell_operation_entries g n C)) as display.
    change (Sg Last (entries (cell_sg g n C))) with (cell_sg g n C) in display.
    rewrite ConeSubstitution.wk_sg_as_sub, absolute_cell_substitution in display.
    now rewrite <- wk_as_sub in display. }
  rewrite <- sub_context in vars.
  pose proof (weaken_typed_term_aligned Sigma Gamma D _ _ checked frame Ct) as weak_C.
  fold F in weak_C. rewrite dlen in weak_C.
  pose proof (repeat_terminal_lift_typed Sigma F g n _ _ checked gap positive weak_C vars) as target.
  assert (target_apex : last (vs N N) (var 0) = var (N+(N-1))).
  { assert (vwidth : length (vs N N) = S (N-1)).
    { unfold vs. rewrite length_map,length_seq. unfold N. lia. }
    rewrite <- (AbsolutePositiveDelta.nth_parallel_last _ _ vwidth).
    unfold vs. rewrite (nth_indep _ _ (var N)) by (rewrite length_map,length_seq; unfold N; lia).
    rewrite map_nth, seq_nth by (unfold N; lia). reflexivity. }
  assert (target_Z : absolute_parallel_apex g (S (S n)) (wk (N+N) C) = wk (N+N) Z).
  { unfold Z,absolute_parallel_apex. rewrite (wk_as_sub (N+N) (gen (parallel_sg g (S (S n)) C) 0)).
    change (gen (parallel_sg g (S (S n)) (wk (N+N) C)) 0 =
      gen (sub_sg (fun i => var (N+N+i)) (parallel_sg g (S (S n)) C)) 0).
    rewrite absolute_parallel_substitution. now rewrite <- wk_as_sub. }
  rewrite target_apex,target_Z in target.
  pose proof (repeat_terminal_lift_typed Sigma Gamma g n C args checked gap positive Ct model) as src.
  fold Z W in src.
  pose proof (weaken_typed_term_aligned Sigma Gamma D _ _ checked frame src) as moved_src.
  fold F in moved_src. rewrite dlen in moved_src.
  change (derivable Sigma (j_tm F (wk (N+N) (repeat_terminal_lift g n C args)) (maps [wk (N+N) W] (wk (N+N) Z)))) in moved_src.
  assert (lookup : nth_error F (N-1) = Some (maps [wk N W] (var (N-1)))).
  { unfold F. rewrite nth_error_app1 by (rewrite dlen; unfold N; lia).
    unfold D, R, W, N. now replace (S (1+2*n)-1) with (1+2*n) by lia; apply cell_tail_frame_lookup. }
  pose proof (variable_derivable Sigma F _ _ frame lookup) as carrier_arrow.
  change (derivable Sigma (j_tm F (var (N-1))
    (maps [wk N (wk N W)] (var (N+(N-1)))))) in carrier_arrow.
  rewrite wk_add in carrier_arrow.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked moved_src)) as base.
  apply maps_formation_iff in base as [formed [Zt sources]].
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked target)) as target_base.
  apply maps_formation_iff in target_base as [_ [_ target_sources]].
  unfold repeat_terminal_comparison. cbv zeta. fold N W Z.
  apply equality_type_formation_at_last_gap.
  - now apply maps_formation_iff.
  - eapply thenm_typed; try eassumption.
    + exact (Forall_inv sources).
    + exact (Forall_inv target_sources).
  - exact moved_src.
Qed.

Local Lemma repeat_terminal_comparison_instance g n C args h target :
  let N := S (1+2*n) in
  length h = N -> length target = N ->
  (repeat_terminal_comparison g n C args)[^h++target] =
  let W := last args (var 0) in
  let Z := absolute_parallel_apex g (S (S n)) C in
  eqT (maps [W] Z)
    (thenm W (last target (var 0)) Z (last h (var 0)) (repeat_terminal_lift g n C target))
    (repeat_terminal_lift g n C args).
Proof.
  intros N hwidth twidth. cbv zeta.
  assert (total : length (h++target) = N+N) by now rewrite length_app,hwidth,twidth.
  assert (instances : sub_args (at_ (h++target)) (vs N N) = target).
  { apply nth_ext with (d := var 0) (d' := var 0).
    - unfold sub_args,vs. rewrite !length_map,length_seq. lia.
    - intros i inside. unfold sub_args,vs in *.
      rewrite !length_map,length_seq in inside.
      rewrite (nth_indep _ _ (sub (at_ (h++target)) (var 0))) by
        now rewrite !length_map,length_seq.
      rewrite map_nth.
      rewrite (nth_indep _ _ (var N)) by now rewrite length_map,length_seq.
      rewrite map_nth, seq_nth by assumption.
      change (at_ (h++target) (N+i) = nth i target (var 0)).
      rewrite <- hwidth at 1. rewrite AbsolutePositiveDiagonalComparison.at_shifted_suffix.
      unfold at_. apply nth_indep. lia. }
  assert (carrier_map : at_ (h++target) (N-1) = last h (var 0)).
  { rewrite AbsolutePositiveDiagonalComparison.at_prefix_component by (unfold N in *; lia).
    apply AbsolutePositiveDelta.nth_parallel_last. unfold N in *. lia. }
  assert (carrier_target : at_ (h++target) (N+(N-1)) = last target (var 0)).
  { rewrite <- hwidth at 1. rewrite AbsolutePositiveDiagonalComparison.at_shifted_suffix.
    unfold at_. rewrite (nth_indep _ _ (var 0)) by (unfold N in *; lia).
    apply AbsolutePositiveDelta.nth_parallel_last. unfold N in *. lia. }
  assert (lift_sub : sub (at_ (h++target)) (repeat_terminal_lift g n (wk (N+N) C) (vs N N)) =
    repeat_terminal_lift g n C target).
  { unfold repeat_terminal_lift.
    change (lft (sub_sg (at_ (h++target)) (parallel_sg g (S (S n)) (wk (N+N) C)))
      (sub_args (at_ (h++target)) (absolute_repeat_terminal g n (wk (N+N) C) (vs N N))) 0 =
      lft (parallel_sg g (S (S n)) C) (absolute_repeat_terminal g n C target) 0).
    rewrite absolute_parallel_substitution, absolute_repeat_terminal_substitution.
    - now rewrite instances, <- total, SourceSubstitution.subst_args_cancel_wk.
    - unfold vs. now rewrite length_map,length_seq. }
  unfold repeat_terminal_comparison. cbv zeta. fold N.
  rewrite subst_eqT, PasteSubstitution.subst_thenm, lift_sub.
  change (eqT (maps [sub (at_ (h++target)) (wk (N+N) (last args (var 0)))]
      (sub (at_ (h++target)) (wk (N+N) (absolute_parallel_apex g (S (S n)) C))))
    (thenm (sub (at_ (h++target)) (wk (N+N) (last args (var 0))))
      (at_ (h++target) (N+(N-1)))
      (sub (at_ (h++target)) (wk (N+N) (absolute_parallel_apex g (S (S n)) C)))
      (at_ (h++target) (N-1)) (repeat_terminal_lift g n C target))
    (sub (at_ (h++target)) (wk (N+N) (repeat_terminal_lift g n C args))) =
    eqT (maps [last args (var 0)] (absolute_parallel_apex g (S (S n)) C))
      (thenm (last args (var 0)) (last target (var 0)) (absolute_parallel_apex g (S (S n)) C)
        (last h (var 0)) (repeat_terminal_lift g n C target)) (repeat_terminal_lift g n C args)).
  now rewrite carrier_target,carrier_map, <- total, !SourceSubstitution.subst_args_cancel_wk.
Qed.

Local Lemma absolute_cell_identity_carrier g n C args :
  length args = S (1+2*n) ->
  last (one_mor Last (entries (cell_sg g n C)) args) (var 0) =
    id_ob (last args (var 0)).
Proof.
  intros width.
  destruct (AbsoluteParallelPlacement.absolute_parallel_fields g n C) as (later & shape & later_width & fields).
  rewrite absolute_cell_entries, shape.
  change (last (one_mor Last ((field (absolute_parallel_first_ty g n C) [Some 1] :: later) ++ [carrier]) args)
    (var 0) = id_ob (last args (var 0))).
  apply AbsoluteParallelConeEta.last_one_morphism.
  - constructor; [exact I|]. induction fields as [|e rest tag fields IH]; [constructor|].
    destruct e; cbn in tag; try contradiction. now constructor.
  - cbn [total entry_size]. lia.
Qed.

Definition absolute_section_comparison g n C args :=
  let R := cell_sg g n C in
  let W := last args (var 0) in
  let Z := absolute_parallel_apex g (S (S n)) C in
  let T := repeat_terminal_lift g n C args in
  con (ordinary_motive (eMor R args)) (repeat_terminal_comparison g n C args)
    (unit_l W Z T) (lifts R args (sg_mor R) ++ gens R).

Theorem absolute_section_comparison_typed Sigma Gamma g n C args :
  definitions_ok Sigma -> g <= 1 -> 0 < n -> derivable Sigma (j_tm Gamma C star) ->
  let R := cell_sg g n C in
  derivable Sigma (j_args Gamma args (sg_ctx (entries R))) ->
  derivable Sigma (j_tm Gamma (absolute_section_comparison g n C args)
    (eqT (maps [last args (var 0)] (absolute_parallel_apex g (S (S n)) C))
      (thenm (last args (var 0)) (cell_object g n C) (absolute_parallel_apex g (S (S n)) C)
        (lft R args 0) (delta g (S (S n)) C))
      (repeat_terminal_lift g n C args))).
Proof.
  intros checked gap positive Ct R model.
  set (N := S (1+2*n)).
  set (W := last args (var 0)).
  set (Z := absolute_parallel_apex g (S (S n)) C).
  set (T := repeat_terminal_lift g n C args).
  set (M := repeat_terminal_comparison g n C args).
  assert (rwidth : sg_mor R = N) by apply absolute_cell_mor_width.
  pose proof (arguments_length _ _ _ _ model) as width.
  rewrite sg_ctx_length in width. change (length args = sg_size R) in width.
  unfold R in width. rewrite absolute_cell_size in width. fold N in width.
  destruct (absolute_cell_frame Sigma Gamma g n C args checked gap Ct model)
    as [contract [frame [point applied]]].
  fold R in contract,frame,point,applied.
  pose proof (repeat_terminal_comparison_formed Sigma Gamma g n C args checked gap positive Ct model frame)
    as motive. fold R M in motive.
  pose proof (repeat_terminal_lift_typed Sigma Gamma g n C args checked gap positive Ct model) as Tt.
  fold W Z T in Tt.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked Tt)) as base.
  apply maps_formation_iff in base as [_ [Zt sources]].
  assert (seed : derivable Sigma (j_tm Gamma (unit_l W Z T) (M[^morphism_point R args]))).
  { unfold M,morphism_point. change (dir_of R) with Last.
    rewrite repeat_terminal_comparison_instance by (try exact width; rewrite one_mor_length; exact rwidth).
    unfold R. rewrite absolute_cell_identity_carrier by exact width.
    fold W Z T. exact (DiagonalIdentitySquare.unit_l_typed Sigma Gamma W Z T checked (Forall_inv sources) Zt Tt). }
  destruct (ordinary_morphism_contraction_rules Sigma Gamma R args M _
    contract motive (repeat_terminal_comparison_natural g n C args) seed) as [_ result].
  specialize (result _ applied).
  unfold M in result.
  rewrite repeat_terminal_comparison_instance in result.
  2: now rewrite LiftRenaming.lifts_length.
  2: unfold gens; rewrite length_map,length_rev,length_seq; apply absolute_cell_size.
  rewrite AbsolutePositiveDiagonalComparison.diagonal_lifts_apex in result by (rewrite rwidth; unfold N; lia).
  assert (generated_carrier : last (gens R) (var 0) = cell_object g n C).
  { assert (gen_width : length (gens R) = S (N-1)).
    { unfold gens,R. rewrite length_map,length_rev,length_seq,absolute_cell_size. unfold N. lia. }
    rewrite <- (AbsolutePositiveDelta.nth_parallel_last _ _ gen_width).
    transitivity (at_ (gens R) (N-1)).
    { unfold at_. apply nth_indep. unfold N in *. lia. }
    unfold R. rewrite AbsoluteParallelTyping.nth_gens by (rewrite absolute_cell_size; unfold N; lia).
    rewrite absolute_cell_size. replace (S (1+2*n)-1-(N-1)) with 0 by (unfold N; lia).
    now destruct n; try lia. }
  rewrite generated_carrier in result.
  assert (long_diagonal : repeat_terminal_lift g n C (gens R) = delta g (S (S n)) C).
  { unfold repeat_terminal_lift,R. rewrite absolute_repeat_terminal_gens by exact positive.
    exact (AbsolutePositiveDiagonalComparison.raw_diagonal_action g n C). }
  rewrite long_diagonal in result. exact result.
Qed.

Theorem absolute_positive_section_candidate_comparison_typed Sigma Gamma g n C :
  definitions_ok Sigma -> g <= 1 -> 0 < n -> derivable Sigma (j_tm Gamma C star) ->
  let args := absolute_positive_section_model g n C in
  let P := absolute_parallel_apex g (S (S n)) C in
  derivable Sigma (j_tm Gamma (absolute_section_comparison g n C args)
    (eqT (maps [P] P)
      (thenm P (cell_object g n C) P (absolute_positive_section_candidate g n C) (delta g (S (S n)) C))
      (repeat_terminal_lift g n C args))).
Proof.
  intros checked gap positive Ct args P.
  pose proof (absolute_positive_section_model_typed Sigma Gamma g n C checked gap Ct) as model.
  pose proof (absolute_section_comparison_typed Sigma Gamma g n C args checked gap positive Ct model) as typed.
  cbv zeta in typed. unfold args in typed.
  rewrite AbsolutePositiveSectionCandidate.section_model_apex in typed.
  exact typed.
Qed.
