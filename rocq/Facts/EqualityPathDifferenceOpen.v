(* Open forms of right difference and its inverse. *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ConstantResultComposition ContractionReflexivityTyping EqualityPathDifferenceInverse
  EqualityPathTransport EqualityTargetTransportLaws Presupposition RenamingInduction RenamingSound
  RenamingSyntax RenamingSubstitution ResultTypeFormation SourceSubstitution EqualityPointElimination TermFormation TypedRenaming.
Import ListNotations.

Section Open.
Context (g : nat) (A : ty) (u v w r : tm).
Local Definition source := cell Eq g A w v.
Local Definition target := cell Eq g A u w.
Definition difference_body :=
  equality_path_rebase false g (wk_ty 1 A) (wk 1 u) (wk 1 v) (wk 1 w) (wk 1 r) (var 0).
Definition difference_inverse_body :=
  equality_path_difference_inverse g (wk_ty 1 A) (wk 1 u) (wk 1 v) (wk 1 w) (wk 1 r) (var 0).
Definition difference_normalize_source_body :=
  equality_path_difference_inverse_unit g (wk_ty 1 A) (wk 1 u) (wk 1 v) (wk 1 w) (wk 1 r) (var 0).
Definition difference_normalize_target_body :=
  equality_path_difference_inverse_counit g (wk_ty 1 A) (wk 1 u) (wk 1 v) (wk 1 w) (wk 1 r) (var 0).

Lemma difference_body_at s : difference_body[! [s]] = equality_path_rebase false g A u v w r s.
Proof.
  unfold difference_body. rewrite equality_path_rebase_substitution, EqualityPointElimination.substitute_at_one_weakening.
  now rewrite !(SourceSubstitution.subst_args_cancel_wk [s]).
Qed.
Lemma difference_inverse_body_at s :
  difference_inverse_body[! [s]] = equality_path_difference_inverse g A u v w r s.
Proof.
  unfold difference_inverse_body,equality_path_difference_inverse.
  rewrite fixed_endpoint_transport_substitution, EqualityPointElimination.substitute_at_one_weakening.
  now rewrite !(SourceSubstitution.subst_args_cancel_wk [s]).
Qed.

Lemma difference_body_composition :
  compose_open_terms difference_body difference_inverse_body =
  equality_path_rebase false g (wk_ty 1 A) (wk 1 u) (wk 1 v) (wk 1 w) (wk 1 r) difference_inverse_body.
Proof.
  unfold compose_open_terms,difference_body. rewrite equality_path_rebase_substitution.
  now rewrite ConstantResultComposition.head_update_keeps_weakening,
    (ConstantResultComposition.head_update_keeps_weakening difference_inverse_body v),
    (ConstantResultComposition.head_update_keeps_weakening difference_inverse_body w),
    (ConstantResultComposition.head_update_keeps_weakening difference_inverse_body r),
    ConstantResultComposition.head_update_keeps_type_weakening.
Qed.
Lemma difference_inverse_body_composition :
  compose_open_terms difference_inverse_body difference_body =
  equality_path_difference_inverse g (wk_ty 1 A) (wk 1 u) (wk 1 v) (wk 1 w) (wk 1 r) difference_body.
Proof.
  unfold compose_open_terms,difference_inverse_body,equality_path_difference_inverse.
  rewrite fixed_endpoint_transport_substitution, !ConstantResultComposition.head_update_keeps_weakening,
    ConstantResultComposition.head_update_keeps_type_weakening.
  reflexivity.
Qed.

Lemma difference_open_functions_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_ty Gamma A) ->
  derivable Sigma (j_side (s_gap Eq g A)) ->
  derivable Sigma (j_tm Gamma u A) ->
  derivable Sigma (j_tm Gamma v A) ->
  derivable Sigma (j_tm Gamma w A) ->
  derivable Sigma (j_tm Gamma r (cell Eq g A u v)) ->
  derivable Sigma (j_tm (source :: Gamma) difference_body (wk_ty 1 target)) /\
  derivable Sigma (j_tm (target :: Gamma) difference_inverse_body (wk_ty 1 source)) /\
  derivable Sigma (j_tm (source :: Gamma) difference_normalize_source_body
    (eqT (wk_ty 1 source) (compose_open_terms difference_inverse_body difference_body) (var 0))) /\
  derivable Sigma (j_tm (target :: Gamma) difference_normalize_target_body
    (eqT (wk_ty 1 target) (compose_open_terms difference_body difference_inverse_body) (var 0))).
Proof.
  intros checked A_type gap u_type v_type w_type r_type.
  assert (frame : forall t t', derivable Sigma (j_tm Gamma t A) -> derivable Sigma (j_tm Gamma t' A) ->
    derivable Sigma (j_ctx (cell Eq g A t t' :: Gamma))).
  { intros. apply reflexivity_context_extend. apply reflexivity_cell_formation; try assumption.
    now apply derivable_side_holds in gap. }
  assert (typed : forall P, derivable Sigma (j_ctx (P :: Gamma)) ->
    derivable Sigma (j_ty (P :: Gamma) (wk_ty 1 A)) /\
    derivable Sigma (j_side (s_gap Eq g (wk_ty 1 A))) /\
    derivable Sigma (j_tm (P :: Gamma) (wk 1 u) (wk_ty 1 A)) /\
    derivable Sigma (j_tm (P :: Gamma) (wk 1 v) (wk_ty 1 A)) /\
    derivable Sigma (j_tm (P :: Gamma) (wk 1 w) (wk_ty 1 A)) /\
    derivable Sigma (j_tm (P :: Gamma) (wk 1 r) (cell Eq g (wk_ty 1 A) (wk 1 u) (wk 1 v)))).
  { intros P ctx.
    pose proof (weaken_typed_term_aligned _ _ [P] _ _ checked ctx u_type) as U'.
    pose proof (weaken_typed_term_aligned _ _ [P] _ _ checked ctx v_type) as V'.
    pose proof (weaken_typed_term_aligned _ _ [P] _ _ checked ctx w_type) as W'.
    pose proof (weaken_typed_term_aligned _ _ [P] _ _ checked ctx r_type) as R'.
    repeat split; try assumption.
    - exact (Logic.proj2 (term_presupposition _ _ _ _ checked U')).
    - eapply derive; [apply r_side|constructor]. unfold wk_ty. apply rename_gap. now apply derivable_side_holds in gap. }
  pose proof (frame w v w_type v_type) as source_frame.
  pose proof (frame u w u_type w_type) as target_frame.
  destruct (typed source source_frame) as (AS & gapS & uS & vS & wS & rS).
  destruct (typed target target_frame) as (AT & gapT & uT & vT & wT & rT).
  pose proof (variable_derivable Sigma (source :: Gamma) 0 source source_frame eq_refl) as varS.
  pose proof (variable_derivable Sigma (target :: Gamma) 0 target target_frame eq_refl) as varT.
  split.
  - exact (equality_path_rebase_typed Sigma (source :: Gamma) false g (wk_ty 1 A) (wk 1 u) (wk 1 v) (wk 1 w)
      (wk 1 r) (var 0) checked AS gapS uS vS wS rS varS).
  - split.
    + exact (fixed_endpoint_transport_typed Sigma (target :: Gamma) false true g (wk_ty 1 A)
        (wk 1 u) (wk 1 w) (wk 1 v) (var 0) (wk 1 r) checked AT gapT uT wT vT varT rT).
    + rewrite difference_inverse_body_composition,difference_body_composition.
      split.
      * exact (equality_path_difference_inverse_unit_typed g (wk_ty 1 A) (wk 1 u) (wk 1 v) (wk 1 w) (wk 1 r)
          Sigma (source :: Gamma) (var 0) checked AS gapS uS vS wS rS varS).
      * exact (equality_path_difference_inverse_counit_typed g (wk_ty 1 A) (wk 1 u) (wk 1 v) (wk 1 w) (wk 1 r)
          Sigma (target :: Gamma) (var 0) checked AT gapT uT vT wT rT varT).
Qed.
End Open.
