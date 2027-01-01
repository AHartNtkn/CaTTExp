(* The supplied comparison pair identifies evaluations at its two endpoints. *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ConeSubstitution DependentPairEvaluation DependentPairPathApplication
  DiagonalComparedFields EqualityPathTransport EqualityPointElimination Presupposition ProjectedComparisonBackwardOver SourceSubstitution UnaryPostCongruence
  RelativeTruncationComparisonStep ResultTypeFormation UnaryComparedFieldsCenter.
Import ListNotations.

Section Compare.
Context (W X B p : tm) (fs : list (kind * tm * tm)) (l r base f t sf st e s : tm).
Context (Q0 : ty) (u v body : tm).
Local Definition Q := cell Eq 1 Q0 u v.
Local Definition H := with_face (Hom (Some ([W], X)) 1 fs) Eq l r.
Local Definition C := UnaryComparedFieldsCenter.A W X fs l r.
Local Definition K := UnaryComparedFieldsCenter.Q W X B p fs l r.
Local Definition image := UnaryComparedFieldsCenter.image W X B p fs l r.
Local Definition R := UnaryComparedFieldsCenter.family W X B p fs l r base.
Local Definition J := relative_comparison_hom H f t.
Local Definition prescribed := relative_comparison_base B p H base f t sf st.
Local Definition cap := projected_comparison_backward_over W X B p fs l r base f t sf st e s.

Definition projected_comparison_evaluation :=
  dependent_pair_comparison 1 C R Q body t st f e sf cap.

Local Lemma family_at x : (R[^ [x]]) = cell Eq 1 K (image x) base.
Proof.
  unfold R,UnaryComparedFieldsCenter.family.
  change (cell Eq 1 ((wk_ty 1 K)[^ [x]])
    ((UnaryComparedFieldsCenter.F W X B p fs l r)[! [x]]) ((wk 1 base)[! [x]]) = cell Eq 1 K (image x) base).
  unfold UnaryComparedFieldsCenter.F.
  rewrite EqualityPointElimination.substitute_at_one_weakening,
    UnaryPostCongruence.body_at, (SourceSubstitution.subst_args_cancel_wk [x]).
  reflexivity.
Qed.

Theorem projected_comparison_evaluation_typed Sigma Gamma :
  definitions_ok Sigma ->
  Forall (fun face : kind * tm * tm => fst (fst face) = Eq) fs ->
  derivable Sigma (j_tm Gamma W star) ->
  derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma B star) ->
  derivable Sigma (j_tm Gamma p (mapT X B)) ->
  derivable Sigma (j_tm Gamma base K) ->
  derivable Sigma (j_tm Gamma f C) ->
  derivable Sigma (j_tm Gamma t C) ->
  derivable Sigma (j_tm Gamma sf (R[^ [f]])) ->
  derivable Sigma (j_tm Gamma st (R[^ [t]])) ->
  derivable Sigma (j_tm Gamma e (cell Eq 1 C f t)) ->
  derivable Sigma (j_tm Gamma s (diagonal_compared_over B p J prescribed e)) ->
  derivable Sigma (j_ty (C :: Gamma) R) ->
  derivable Sigma (j_ty Gamma Q) ->
  derivable Sigma (j_tm (R :: C :: Gamma) body (wk_ty 2 Q)) ->
  derivable Sigma (j_tm Gamma projected_comparison_evaluation (eqT Q (body[! [sf;f]]) (body[! [st;t]]))).
Proof.
  intros checked all Wt Xt Bt pt bt ft tt sft stt et s_t Rt Qt body_t.
  assert (Ct : derivable Sigma (j_ty Gamma C)).
  { exact (Logic.proj2 (term_presupposition _ _ _ _ checked ft)). }
  pose proof sft as sft'. pose proof stt as stt'. rewrite family_at in sft',stt'.
  pose proof (projected_comparison_backward_over_typed W X B p fs l r base f t sf st e s Sigma Gamma
    checked all Wt Xt Bt pt bt ft tt sft' stt' et s_t) as cap_t.
  change (derivable Sigma (j_tm Gamma cap (eqT (cell Eq 1 K (image f) base)
    (equality_point_transport false 1 C t f e R st) sf))) in cap_t.
  rewrite <- family_at in cap_t.
  assert (f_shape : forall x y, eqT (R[^ [f]]) x y = cell Eq 1 (R[^ [f]]) x y).
  { intros. rewrite family_at. exact (formed_higher_equality_type _ _ _ _ _ _ _ _
      (Logic.proj2 (term_presupposition _ _ _ _ checked sft'))). }
  assert (t_shape : forall x y, eqT (R[^ [t]]) x y = cell Eq 1 (R[^ [t]]) x y).
  { intros. rewrite family_at. exact (formed_higher_equality_type _ _ _ _ _ _ _ _
      (Logic.proj2 (term_presupposition _ _ _ _ checked stt'))). }
  assert (Q_shape : forall x y, eqT Q x y = cell Eq 1 Q x y).
  { intros. exact (formed_higher_equality_type _ _ _ _ _ _ _ _ Qt). }
  rewrite f_shape in cap_t.
  assert (gap_C : derivable Sigma (j_side (s_gap Eq 1 C)))
    by (eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]).
  assert (gap_Q : derivable Sigma (j_side (s_gap Eq 1 Q)))
    by (eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]).
  assert (gap_fibre : forall z, derivable Sigma (j_side (s_gap Eq 1 (R[^ [z]])))).
  { intro z. rewrite family_at. eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]. }
  assert (guard : derivable Sigma (j_side (s_cells (wk_ty 1 R)))).
  { eapply derive; [apply r_side|constructor]. unfold R,UnaryComparedFieldsCenter.family,wk_ty. discriminate. }
  exact (dependent_pair_comparison_typed 1 C R Q body t st Sigma Gamma f e sf cap checked Ct Rt Qt body_t
    tt stt ft sft et cap_t gap_C guard (gap_fibre t) (gap_fibre f) gap_Q t_shape Q_shape
    (fun z => formed_higher_reflexivity_typed _ _ _ _ _ _ z Qt)).
Qed.
End Compare.
