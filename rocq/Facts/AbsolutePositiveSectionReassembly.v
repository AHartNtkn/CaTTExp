(* Reassemble the absolute section from the terminal native comparisons. *)
From Stdlib Require Import List Lia.
From CaTTExp.Kernel Require Import Judgments Notions.
From CaTTExp.Facts Require Import AbsoluteParallelConeEta AbsoluteParallelConeReadout AbsoluteParallelSyntax AbsoluteParallelTyping
  AbsolutePositiveDelta AbsolutePositiveRepeat AbsolutePositiveSectionCandidate AbsolutePositiveSectionComparison
  AbsoluteTerminalIdentity AbsoluteTerminalModelEquality AbsoluteTerminalNormalization
  ContractionReflexivityTyping DependentCellPairContext EqualityPathTransport MorphismPrefixFormation Presupposition ResidualFormation ResultTypeFormation RuleWidths SubstitutionJudgment TermFormation.
Import ListNotations.

Local Definition universal_prefix g n C := skipn 4 (gens (parallel_sg g (S (S n)) C)).

Local Lemma universal_terminal_arguments g n C :
  let m := S (S n) in
  gens (parallel_sg g m C) =
    absolute_parallel_right g m C (S n) :: absolute_parallel_left g m C (S n) ::
    absolute_parallel_right g m C n :: absolute_parallel_left g m C n ::
    universal_prefix g n C.
Proof.
  cbv zeta. set (m := S (S n)). set (P := parallel_sg g m C).
  unfold universal_prefix. fold m P.
  assert (size : sg_size P = S (2*m)) by apply AbsoluteParallelTyping.parallel_size.
  unfold gens. rewrite size.
  assert (width : S (2*m) = S (S (S (S (1+2*n))))) by (unfold m; lia).
  rewrite width.
  rewrite !seq_S, !rev_app_distr.
  cbn [rev app map skipn].
  unfold absolute_parallel_left,absolute_parallel_right. fold P.
  replace (2*S n+2) with (S (S (S (1+2*n)))) by lia.
  replace (2*S n+1) with (S (S (1+2*n))) by lia.
  replace (2*n+2) with (S (1+2*n)) by lia.
  now replace (2*n+1) with (1+2*n) by lia.
Qed.

Local Lemma universal_prefix_typed Sigma Gamma g n C :
  definitions_ok Sigma -> g <= 1 -> derivable Sigma (j_tm Gamma C star) ->
  derivable Sigma (j_args Gamma (universal_prefix g n C)
    (sg_ctx (entries (parallel_sg g n C)))).
Proof.
  intros checked gap Ct.
  pose proof (absolute_parallel_signature_formed Sigma Gamma g (S (S n)) C checked gap Ct) as formed.
  pose proof (generated_structure_typed Sigma Gamma Last _ formed) as generated.
  change (derivable Sigma (j_args Gamma (gens (parallel_sg g (S (S n)) C))
    (sg_ctx (entries (parallel_sg g (S (S n)) C))))) in generated.
  pose proof (arguments_skipn Sigma Gamma 4 _ _ generated) as tail.
  fold universal_prefix in tail.
  rewrite !absolute_parallel_entries_step in tail.
  exact tail.
Qed.

Local Lemma universal_prefix_apex g n C :
  last (universal_prefix g n C) (var 0) = absolute_parallel_apex g (S (S n)) C.
Proof.
  unfold universal_prefix.
  pose proof (AbsolutePositiveSectionCandidate.section_model_apex g n C) as tail.
  unfold absolute_positive_section_model in tail.
  rewrite universal_terminal_arguments in tail |- *.
  cbn [skipn] in tail |- *.
  assert (nonempty : universal_prefix g n C <> []).
  { unfold universal_prefix. intro nil.
    pose proof (f_equal (@length tm) nil) as impossible.
    rewrite length_skipn in impossible.
    unfold gens in impossible.
    rewrite length_map,length_rev,length_seq,AbsoluteParallelTyping.parallel_size in impossible.
    cbn [length] in impossible. lia. }
  destruct (universal_prefix g n C); [contradiction|exact tail].
Qed.

Local Lemma universal_terminal_types Sigma Gamma g n C :
  definitions_ok Sigma -> g <= 1 -> derivable Sigma (j_tm Gamma C star) ->
  let m := S (S n) in let s := universal_prefix g n C in
  let x := absolute_parallel_left g m C n in let y := absolute_parallel_right g m C n in
  let z := absolute_parallel_left g m C (S n) in let t := absolute_parallel_right g m C (S n) in
  let A := (absolute_parallel_first_ty g n C)[^s] in
  let B := cell To g A x y in
  derivable Sigma (j_tm Gamma x A) /\ derivable Sigma (j_tm Gamma y A) /\
  derivable Sigma (j_tm Gamma z B) /\ derivable Sigma (j_tm Gamma t B).
Proof.
  intros checked gap Ct m s x y z t A B.
  pose proof (absolute_parallel_signature_formed Sigma Gamma g m C checked gap Ct) as formed.
  pose proof (generated_structure_typed Sigma Gamma Last _ formed) as generated.
  change (derivable Sigma (j_args Gamma (gens (parallel_sg g m C))
    (sg_ctx (entries (parallel_sg g m C))))) in generated.
  unfold m in generated. rewrite universal_terminal_arguments in generated.
  rewrite !absolute_parallel_entries_step in generated.
  change (derivable Sigma (j_args Gamma (t::z::y::x::s)
    (absolute_parallel_second_ty g (S n) C :: absolute_parallel_first_ty g (S n) C ::
      absolute_parallel_second_ty g n C :: absolute_parallel_first_ty g n C ::
      sg_ctx (entries (parallel_sg g n C))))) in generated.
  apply arguments_ext_iff in generated as [short tt].
  apply arguments_ext_iff in short as [short zt].
  apply arguments_ext_iff in short as [short yt].
  apply arguments_ext_iff in short as [prefix xt].
  rewrite !absolute_parallel_second_level in tt,yt.
  change (derivable Sigma (j_tm Gamma t
    ((wk_ty (length [z]) (absolute_parallel_first_ty g (S n) C))[^ [z] ++ (y::x::s)]))) in tt.
  change (derivable Sigma (j_tm Gamma y
    ((wk_ty (length [x]) (absolute_parallel_first_ty g n C))[^ [x] ++ s]))) in yt.
  rewrite (ContractionReflexivityTyping.reflexivity_substitute_outer _ [z]) in tt.
  rewrite (ContractionReflexivityTyping.reflexivity_substitute_outer _ [x]) in yt.
  pose proof (arguments_length _ _ _ _ prefix) as width.
  rewrite sg_ctx_length in width. change (length s = sg_size (parallel_sg g n C)) in width.
  rewrite AbsoluteParallelTyping.parallel_size in width.
  rewrite terminal_pair_type in zt,tt by lia.
  now repeat split.
Qed.

Definition absolute_positive_reassembled_section g n C p u v :=
  let m := S (S n) in
  let s := universal_prefix g n C in
  let P := parallel_sg g m C in let Z := absolute_parallel_apex g m C in
  let x := absolute_parallel_left g m C n in let y := absolute_parallel_right g m C n in
  let z := absolute_parallel_left g m C (S n) in let t := absolute_parallel_right g m C (S n) in
  let args := absolute_positive_section_model g n C in
  let f := thenm Z (cell_object g n C) Z (absolute_positive_section_candidate g n C) (delta g m C) in
  let l := repeat_terminal_lift g n C args in
  let r := lft P (gens P) 0 in
  let D := maps [Z] Z in
  let first := equality_path_rebase true 1 D f l r (absolute_section_comparison g n C args)
    (terminal_model_comparison g n C s x y z t p u v) in
  equality_path_rebase true 1 D f r (id_ob Z) first (absolute_parallel_universal_eta g m C).

Theorem absolute_positive_reassembled_section_typed Sigma Gamma g n C p u v :
  definitions_ok Sigma -> g <= 1 -> 0 < n -> derivable Sigma (j_tm Gamma C star) ->
  let m := S (S n) in let s := universal_prefix g n C in
  let x := absolute_parallel_left g m C n in let y := absolute_parallel_right g m C n in
  let z := absolute_parallel_left g m C (S n) in let t := absolute_parallel_right g m C (S n) in
  let A := (absolute_parallel_first_ty g n C)[^s] in
  let B := cell To g A x y in
  let I := terminal_moved_identity g n C s x y p in
  derivable Sigma (j_tm Gamma p (cell Eq g A x y)) ->
  derivable Sigma (j_tm Gamma u (cell Eq g B I z)) ->
  derivable Sigma (j_tm Gamma v (cell Eq g B I t)) ->
  derivable Sigma (j_tm Gamma (absolute_positive_reassembled_section g n C p u v)
    (snd (trunc g m C) (absolute_positive_section_candidate g n C))).
Proof.
  intros checked gap positive Ct m s x y z t A B I pt ut vt.
  pose proof (universal_prefix_typed Sigma Gamma g n C checked gap Ct) as model.
  fold s in model.
  destruct (universal_terminal_types Sigma Gamma g n C checked gap Ct) as [xt [yt [zt tt]]].
  fold m s x y z t A B in xt,yt,zt,tt.
  pose proof (terminal_model_comparison_typed Sigma Gamma g n C s x y z t p u v
    checked gap positive Ct model xt yt pt zt tt ut vt) as terminal.
  set (P := parallel_sg g m C).
  set (Z := absolute_parallel_apex g m C).
  set (f := thenm Z (cell_object g n C) Z (absolute_positive_section_candidate g n C) (delta g m C)).
  set (args := absolute_positive_section_model g n C).
  set (l := repeat_terminal_lift g n C args).
  set (r := lft P (gens P) 0).
  set (D := maps [Z] Z).
  pose proof (absolute_positive_section_candidate_comparison_typed Sigma Gamma g n C checked gap positive Ct)
    as section. cbv zeta in section. fold m Z f args l D in section.
  pose proof (absolute_parallel_universal_eta_typed Sigma Gamma g m C checked gap Ct) as eta.
  cbv zeta in eta. fold P Z r D in eta.
  assert (original_args : args = x :: s).
  { unfold args,absolute_positive_section_model. rewrite universal_terminal_arguments. reflexivity. }
  assert (before_shape : AbsoluteTerminalNormalization.terminal_normalization_base g n C s x = l).
  { unfold l,AbsoluteTerminalNormalization.terminal_normalization_base,
      AbsoluteTerminalNormalization.paired_terminal_lift,repeat_terminal_lift.
    rewrite original_args. reflexivity. }
  assert (after_shape : terminal_pair_lift true g (S n) C (y::x::s) z t = r).
  { unfold r,P,m. rewrite universal_terminal_arguments. reflexivity. }
  assert (D_shape : AbsoluteTerminalNormalization.terminal_lift_path_type g n C s = D).
  { unfold AbsoluteTerminalNormalization.terminal_lift_path_type. unfold s.
    rewrite universal_prefix_apex. reflexivity. }
  rewrite before_shape,after_shape,D_shape in terminal.
  change (eqT D f l) with (cell Eq 1 D f l) in section.
  change (eqT D l r) with (cell Eq 1 D l r) in terminal.
  change (eqT D r (id_ob Z)) with (cell Eq 1 D r (id_ob Z)) in eta.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked section)) as section_type.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked eta)) as eta_type.
  destruct (typed_cell_endpoints _ _ _ _ _ _ _ section_type) as [ft lt].
  destruct (typed_cell_endpoints _ _ _ _ _ _ _ eta_type) as [rt identity].
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked ft)) as Dt.
  assert (valid : derivable Sigma (j_side (s_gap Eq 1 D))).
  { eapply derive; [apply r_side|constructor]. cbn. lia. }
  assert (raw : snd (trunc g m C) (absolute_positive_section_candidate g n C) =
    cell Eq 1 D f (id_ob Z)).
  { unfold trunc,m. replace (S (S n)-2) with n by lia. unfold D,f,Z,m.
    reflexivity. }
  rewrite raw. unfold absolute_positive_reassembled_section. fold m s P Z f x y z t args l r D.
  eapply equality_path_rebase_typed; try eassumption.
  eapply equality_path_rebase_typed; eassumption.
Qed.

Lemma absolute_positive_native_lower_comparison Sigma Gamma g n C p :
  definitions_ok Sigma -> g <= 1 -> 0 < n -> derivable Sigma (j_tm Gamma C star) ->
  derivable Sigma (j_tm Gamma p (absolute_parallel_cmp g (S (S n)) C n)) ->
  let m := S (S n) in let s := universal_prefix g n C in
  let x := absolute_parallel_left g m C n in let y := absolute_parallel_right g m C n in
  let A := (absolute_parallel_first_ty g n C)[^s] in
  derivable Sigma (j_tm Gamma p (cell Eq g A x y)).
Proof.
  intros checked gap positive Ct pt m s x y A.
  set (Z := absolute_parallel_apex g m C).
  set (ep := fun i => (absolute_parallel_left g m C i,absolute_parallel_right g m C i)).
  assert (shape : A = level_ty g n Z C ep).
  { pose proof (parallel_generated_prefix_type g m n C ltac:(unfold m; lia)) as image.
    replace (2*(m-n)) with 4 in image by (unfold m; lia).
    exact image. }
  destruct (universal_terminal_types Sigma Gamma g n C checked gap Ct) as [xt _].
  fold m s x A in xt.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked xt)) as formed.
  destruct (DependentCellPairContext.equality_kind_at_last_gap _ _ _ x y formed) as [_ eqAt].
  cbv zeta in eqAt.
  assert (lastgap : gap_of (last_gap (view A)) = g).
  { rewrite shape. destruct n as [|k]; [lia|].
    cbn [level_ty]. unfold last_gap.
    cbn [view faces]. destruct (faces (view (level_ty g k Z C ep))); reflexivity. }

  rewrite lastgap in eqAt.
  unfold absolute_parallel_cmp in pt. fold m x y Z ep in pt. rewrite <- shape, eqAt in pt. exact pt.
Qed.
