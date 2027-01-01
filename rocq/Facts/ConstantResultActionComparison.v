(* Pointwise comparison of two open bodies identifies equality of their actions. *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ConstantResultComposition ConstantResultNaturality EqualityDifferenceReadback EqualityPathTransport
  EqualityTargetTransportLaws EqualityTransportPrefixCancellation Presupposition ResultTypeFormation
  SquareResultCongruence.
Import ListNotations.

Section Compare.
Context (g : nat) (A0 B0 : ty) (a a' b b' F G eta x y p q c : tm).
Local Definition A := cell Eq g A0 a a'.
Local Definition B := cell Eq g B0 b b'.
Local Definition fx t := F[! [t]].
Local Definition gx t := G[! [t]].
Local Definition unit t := eta[! [t]].
Local Definition fa := square_result_congruence g A B F x y.
Local Definition ga := square_result_congruence g A B G x y.
Local Definition span := cell Eq g B (fx x) (gx y).
Local Definition left t := target_transport g B (fx x) (fx y) (gx y) (fa t) (unit y).
Local Definition right t := target_transport g B (fx x) (gx x) (gx y) (unit x) (ga t).
Local Definition natural := constant_result_naturality g A0 B0 a a' b b' F G eta x y.
Local Definition middle := target_transport_witness_change g B (fx x) (gx x) (gx y) (unit x)
  (ga p) (ga q) c.
Local Definition forward := equality_path_rebase true g span (left p) (right p) (right q) (natural p) middle.
Local Definition to_left := equality_path_rebase false g span (left p) (right q) (left q) forward (natural q).
Definition constant_result_action_comparison :=
  target_transport_cancel_prefix g B (fx x) (fx y) (gx y) (unit y) (fa p) (fa q) to_left.

Theorem constant_result_action_comparison_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_ty Gamma A) ->
  derivable Sigma (j_ty Gamma B) ->
  derivable Sigma (j_tm (A :: Gamma) F (wk_ty 1 B)) ->
  derivable Sigma (j_tm (A :: Gamma) G (wk_ty 1 B)) ->
  derivable Sigma (j_tm (A :: Gamma) eta (eqT (wk_ty 1 B) F G)) ->
  derivable Sigma (j_tm Gamma x A) ->
  derivable Sigma (j_tm Gamma y A) ->
  derivable Sigma (j_tm Gamma p (cell Eq g A x y)) ->
  derivable Sigma (j_tm Gamma q (cell Eq g A x y)) ->
  derivable Sigma (j_tm Gamma c (eqT (eqT B (gx x) (gx y)) (ga p) (ga q))) ->
  derivable Sigma (j_tm Gamma constant_result_action_comparison
    (eqT (eqT B (fx x) (fx y)) (fa p) (fa q))).
Proof.
  intros checked At Bt Ft Gt et xt yt pt qt ct.
  pose proof (constant_body_instance _ _ _ _ _ _ checked Ft xt) as fx_t.
  pose proof (constant_body_instance _ _ _ _ _ _ checked Ft yt) as fy_t.
  pose proof (constant_body_instance _ _ _ _ _ _ checked Gt xt) as gx_t.
  pose proof (constant_body_instance _ _ _ _ _ _ checked Gt yt) as gy_t.
  pose proof (ConstantResultNaturality.eta_at g A0 B0 a a' b b' F G eta Sigma Gamma checked Bt et x xt)
    as ux_t.
  pose proof (ConstantResultNaturality.eta_at g A0 B0 a a' b b' F G eta Sigma Gamma checked Bt et y yt)
    as uy_t.
  assert (gap_B : derivable Sigma (j_side (s_gap Eq g B)))
    by (eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]).
  assert (gap_A : derivable Sigma (j_side (s_gap Eq g A)))
    by (eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]).
  assert (shape_B : forall t v, eqT B t v = cell Eq g B t v).
  { intros. exact (formed_higher_equality_type _ _ _ _ _ _ _ _ Bt). }
  assert (fa_t : forall w, derivable Sigma (j_tm Gamma w (cell Eq g A x y)) ->
    derivable Sigma (j_tm Gamma (fa w) (cell Eq g B (fx x) (fx y)))).
  { intros w wt. rewrite <- shape_B. exact (constant_result_congruence_typed Sigma Gamma g A B F x y w
      checked At Bt gap_A (fun t => formed_higher_reflexivity_typed _ _ _ _ _ _ t Bt) Ft xt yt wt). }
  assert (ga_t : forall w, derivable Sigma (j_tm Gamma w (cell Eq g A x y)) ->
    derivable Sigma (j_tm Gamma (ga w) (cell Eq g B (gx x) (gx y)))).
  { intros w wt. rewrite <- shape_B. exact (constant_result_congruence_typed Sigma Gamma g A B G x y w
      checked At Bt gap_A (fun t => formed_higher_reflexivity_typed _ _ _ _ _ _ t Bt) Gt xt yt wt). }
  assert (left_t : forall w, derivable Sigma (j_tm Gamma w (cell Eq g A x y)) ->
    derivable Sigma (j_tm Gamma (left w) span)).
  { intros w wt. exact (target_transport_typed Sigma Gamma g B (fx x) (fx y) (gx y)
    (fa w) (unit y) checked Bt gap_B fx_t fy_t gy_t (fa_t w wt) uy_t). }
  assert (right_t : forall w, derivable Sigma (j_tm Gamma w (cell Eq g A x y)) ->
    derivable Sigma (j_tm Gamma (right w) span)).
  { intros w wt. exact (target_transport_typed Sigma Gamma g B (fx x) (gx x) (gx y)
    (unit x) (ga w) checked Bt gap_B fx_t gx_t gy_t ux_t (ga_t w wt)). }
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked (left_t _ pt))) as span_t.
  assert (span_gap : derivable Sigma (j_side (s_gap Eq g span)))
    by (eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]).
  assert (span_shape : forall t v, eqT span t v = cell Eq g span t v).
  { intros. exact (formed_higher_equality_type _ _ _ _ _ _ _ _ span_t). }
  rewrite shape_B in ct.
  pose proof (target_transport_witness_change_typed g B (fx x) (gx x) (gx y) (unit x) Sigma Gamma
    (ga p) (ga q) c checked Bt gap_B fx_t gx_t gy_t ux_t (ga_t _ pt) (ga_t _ qt) ct) as middle_t.
  fold middle right span in middle_t. rewrite span_shape in middle_t.
  assert (natural_t : forall w, derivable Sigma (j_tm Gamma w (cell Eq g A x y)) ->
    derivable Sigma (j_tm Gamma (natural w) (cell Eq g span (left w) (right w)))).
  { intros w wt. rewrite <- span_shape.
    exact (constant_result_naturality_typed g A0 B0 a a' b b' F G eta x Sigma Gamma
      y w checked At Bt xt yt wt Ft Gt et). }
  pose proof (equality_path_rebase_typed Sigma Gamma true g span (left p) (right p) (right q)
    (natural p) middle checked span_t span_gap (left_t _ pt) (right_t _ pt) (right_t _ qt)
    (natural_t _ pt) middle_t) as forward_t.
  pose proof (equality_path_rebase_typed Sigma Gamma false g span (left p) (right q) (left q)
    forward (natural q) checked span_t span_gap (left_t _ pt) (right_t _ qt) (left_t _ qt)
    forward_t (natural_t _ qt)) as cancel_t.
  rewrite <- span_shape in cancel_t. rewrite shape_B.
  exact (target_transport_cancel_prefix_typed g B (fx x) (fx y) (gx y) (unit y) (fa p) (fa q)
    to_left Sigma Gamma checked Bt gap_B fx_t fy_t gy_t uy_t (fa_t _ pt) (fa_t _ qt) cancel_t).
Qed.
End Compare.
