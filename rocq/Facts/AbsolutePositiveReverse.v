(* The two prescribed positive comparisons reconstruct the raw section. *)
From Stdlib Require Import Lia List.
From CaTTExp.Kernel Require Import Judgments Notions.
From CaTTExp.Facts Require Import RecordedSourceActions RuleWidths ContractionReflexivityTyping AbsoluteMoverReadback AbsoluteNativeMoverTypes AbsoluteParallelAppend
  AbsoluteParallelSyntax AbsoluteParallelTyping AbsolutePositiveDelta AbsolutePositiveDiagonalComparison
  AbsolutePositiveForward AbsolutePositiveSectionCandidate AbsolutePositiveSectionReassembly AbsolutePositiveSectionSamples
  AbsoluteTerminalIdentity AbsoluteTruncationContractibleAppend SubstitutionJudgment TermFormation.
Import ListNotations.

Definition absolute_positive_reflected_sample g n C p q first :=
  absolute_mover_readback g (S n) C (absolute_positive_sample_model g n C p first) q.

Theorem absolute_positive_reflected_sample_typed Sigma Gamma g n C p q (first : bool) :
  definitions_ok Sigma -> g <= 1 -> 0 < n -> derivable Sigma (j_tm Gamma C star) ->
  derivable Sigma (j_tm Gamma p (absolute_parallel_cmp g (S (S n)) C n)) ->
  derivable Sigma (j_tm Gamma q (absolute_parallel_cmp g (S (S n)) C (S n))) ->
  let m := S (S n) in let s := AbsolutePositiveSectionReassembly.universal_prefix g n C in
  let x := absolute_parallel_left g m C n in let y := absolute_parallel_right g m C n in
  let z := if first then absolute_parallel_left g m C (S n) else absolute_parallel_right g m C (S n) in
  let A := (absolute_parallel_first_ty g n C)[^s] in
  let I := terminal_moved_identity g n C s x y p in
  derivable Sigma (j_tm Gamma (absolute_positive_reflected_sample g n C p q first)
    (cell Eq g (cell To g A x y) I z)).
Proof.
  intros checked gap positive Ct pt qt m s x y z A I.
  pose proof (absolute_positive_sample_model_typed Sigma Gamma g n C p first checked gap positive Ct pt) as model.
  unfold absolute_positive_sample_model in model. cbv zeta in model. fold m s x y z I in model.
  unfold m in model. rewrite absolute_parallel_entries_step in model.
  change (derivable Sigma (j_args Gamma (z::I::y::x::s) (absolute_parallel_second_ty g (S n) C ::
    absolute_parallel_first_ty g (S n) C :: sg_ctx (entries (parallel_sg g (S n) C))))) in model.
  apply arguments_ext_iff in model as [with_I zt].
  apply arguments_ext_iff in with_I as [lower It].
  rewrite absolute_parallel_second_level in zt.
  change (derivable Sigma (j_tm Gamma z
    ((wk_ty (length [I]) (absolute_parallel_first_ty g (S n) C))[^ [I] ++ (y::x::s)]))) in zt.
  rewrite ContractionReflexivityTyping.reflexivity_substitute_outer in zt.
  pose proof (absolute_mover_readback_typed Sigma Gamma g (S n) C (y::x::s) I z q
    checked gap ltac:(lia) Ct lower It zt qt) as returned.
  cbv zeta in returned. unfold absolute_mover_raw_type in returned.
  pose proof (AbsolutePositiveSectionReassembly.universal_prefix_typed Sigma Gamma g n C checked gap Ct) as prefix.
  fold s in prefix. pose proof (arguments_length _ _ _ _ prefix) as width.
  rewrite sg_ctx_length in width. change (length s = sg_size (parallel_sg g n C)) in width.
  rewrite AbsoluteParallelTyping.parallel_size in width.
  rewrite terminal_pair_type in returned by exact width.
  exact returned.
Qed.

Definition absolute_positive_section_equation g n C p q :=
  absolute_positive_reassembled_section g n C p
    (absolute_positive_reflected_sample g n C p q true) (absolute_positive_reflected_sample g n C p q false).

Theorem absolute_positive_fields_to_raw Sigma Gamma g n C p q :
  definitions_ok Sigma -> g <= 1 -> 0 < n -> derivable Sigma (j_tm Gamma C star) ->
  derivable Sigma (j_tm Gamma p (absolute_parallel_cmp g (S (S n)) C n)) ->
  derivable Sigma (j_tm Gamma q (absolute_parallel_cmp g (S (S n)) C (S n))) ->
  derivable Sigma (j_tm Gamma (absolute_positive_section_candidate g n C)
    (fst (trunc g (S (S n)) C))) /\
  derivable Sigma (j_tm Gamma (absolute_positive_section_equation g n C p q)
    (snd (trunc g (S (S n)) C) (absolute_positive_section_candidate g n C))).
Proof.
  intros checked gap positive Ct pt qt. split.
  - now apply absolute_positive_section_candidate_typed.
  - unfold absolute_positive_section_equation.
    apply absolute_positive_reassembled_section_typed; try assumption.
    + now apply absolute_positive_native_lower_comparison.
    + now apply absolute_positive_reflected_sample_typed.
    + now apply absolute_positive_reflected_sample_typed.
Qed.

Theorem absolute_positive_truncation_iff Sigma Gamma g n C :
  definitions_ok Sigma -> g <= 1 -> 0 < n -> derivable Sigma (j_tm Gamma C star) ->
  (exists s path, derivable Sigma (j_tm Gamma s (fst (trunc g (S (S n)) C))) /\
    derivable Sigma (j_tm Gamma path (snd (trunc g (S (S n)) C) s))) <->
  (exists p q, derivable Sigma (j_tm Gamma p (absolute_parallel_cmp g (S (S n)) C n)) /\
    derivable Sigma (j_tm Gamma q (absolute_parallel_cmp g (S (S n)) C (S n)))).
Proof.
  intros checked gap positive Ct. split.
  - intros (s & path & st & pt).
    do 2 eexists. exact (absolute_positive_raw_to_fields Sigma Gamma g n C s path checked gap positive Ct st pt).
  - intros (p & q & pt & qt).
    do 2 eexists. exact (absolute_positive_fields_to_raw Sigma Gamma g n C p q checked gap positive Ct pt qt).
Qed.

Theorem append_absolute_positive_truncation_iff Sigma Gamma es i g n args :
  definitions_ok Sigma -> g <= 1 -> 0 < n ->
  first_signature_over Sigma Gamma es -> carrier_at es i ->
  derivable Sigma (j_args Gamma args (sg_ctx es)) ->
  let C := at_ args i in
  (exists s path, derivable Sigma (j_tm Gamma s (fst (trunc g (S (S n)) C))) /\
    derivable Sigma (j_tm Gamma path (snd (trunc g (S (S n)) C) s))) <->
  (exists p q, derivable Sigma (j_args Gamma (q::p::args) (sg_ctx (append_absolute_parallel_pair es i g n)))).
Proof.
  intros checked gap positive formed carrier typed C.
  pose proof (AbsoluteTruncationContractibleAppend.absolute_carrier_context Sigma Gamma es i formed carrier) as generic.
  pose proof (substitute_relative_term _ _ _ _ _ _ checked typed generic) as Ct.
  change (derivable Sigma (j_tm Gamma C star)) in Ct.
  rewrite absolute_positive_truncation_iff by assumption.
  split.
  - intros (p & q & pt & qt). exists p,q.
    apply append_absolute_parallel_pair_arguments_iff. now repeat split.
  - intros (p & q & args_t). exists p,q.
    now apply append_absolute_parallel_pair_arguments_iff in args_t as [_ fields].
Qed.
