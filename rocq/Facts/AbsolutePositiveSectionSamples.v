(* Sample each top cell against the identity transported by the first comparison. *)
From Stdlib Require Import List Lia.
From CaTTExp.Kernel Require Import Judgments Notions.
From CaTTExp.Facts Require Import AbsoluteParallelConeReadout AbsoluteParallelSampleObservation
  AbsoluteParallelSyntax AbsoluteParallelTyping AbsolutePositiveDelta AbsolutePositiveSectionReassembly
  AbsoluteTerminalIdentity RuleWidths SubstitutionJudgment.
Import ListNotations.

Definition absolute_positive_sample_model g n C p (first : bool) :=
  let m := S (S n) in
  let s := AbsolutePositiveSectionReassembly.universal_prefix g n C in
  let x := absolute_parallel_left g m C n in let y := absolute_parallel_right g m C n in
  let z := if first then absolute_parallel_left g m C (S n) else absolute_parallel_right g m C (S n) in
  let I := terminal_moved_identity g n C s x y p in
  z :: I :: y :: x :: s.

Theorem absolute_positive_sample_model_typed Sigma Gamma g n C p first :
  definitions_ok Sigma -> g <= 1 -> 0 < n -> derivable Sigma (j_tm Gamma C star) ->
  derivable Sigma (j_tm Gamma p (absolute_parallel_cmp g (S (S n)) C n)) ->
  derivable Sigma (j_args Gamma (absolute_positive_sample_model g n C p first)
    (sg_ctx (entries (parallel_sg g (S (S n)) C)))).
Proof.
  intros checked gap positive Ct pt.
  set (m := S (S n)).
  set (s := AbsolutePositiveSectionReassembly.universal_prefix g n C).
  set (x := absolute_parallel_left g m C n).
  set (y := absolute_parallel_right g m C n).
  set (A := (absolute_parallel_first_ty g n C)[^s]).
  set (I := terminal_moved_identity g n C s x y p).
  pose proof (AbsolutePositiveSectionReassembly.universal_prefix_typed Sigma Gamma g n C checked gap Ct) as lower.
  fold s in lower.
  destruct (AbsolutePositiveSectionReassembly.universal_terminal_types Sigma Gamma g n C checked gap Ct)
    as [xt [yt [zt tt]]].
  fold m s x y A in xt,yt,zt,tt.
  pose proof (absolute_positive_native_lower_comparison Sigma Gamma g n C p checked gap positive Ct pt) as path.
  cbv zeta in path. fold m s x y A in path.
  pose proof (arguments_length _ _ _ _ lower) as width.
  rewrite sg_ctx_length in width. change (length s = sg_size (parallel_sg g n C)) in width.
  rewrite AbsoluteParallelTyping.parallel_size in width.
  pose proof (terminal_moved_identity_typed Sigma Gamma g n C s x y p checked gap positive ltac:(lia) xt yt path) as It.
  unfold absolute_positive_sample_model. cbv zeta. fold m s x y I. unfold m.
  eapply AbsolutePositiveDelta.pair_arguments.
  - now apply AbsolutePositiveDelta.pair_arguments.
  - rewrite terminal_pair_type by lia. exact It.
  - rewrite terminal_pair_type by lia. now destruct first.
Qed.
