(* Equality of two path actions reflects through an open retraction. *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ConstantResultComposition ConstantResultCompositeActionComparison
  ContractionReflexivityTyping RenamingInduction EqualityDifferenceReadback EqualityNormalizationNaturality EqualityPathTransport
  EqualityTargetTransportLaws Presupposition ResultTypeFormation SquareResultCongruence.
Import ListNotations.

Section Reflect.
Context (g : nat) (A0 B0 : ty) (a a' b b' F G eta x y p q c : tm).
Local Definition A := cell Eq g A0 a a'.
Local Definition B := cell Eq g B0 b b'.
Local Definition GF := compose_open_terms G F.
Local Definition fx t := F[! [t]].
Local Definition returned t := GF[! [t]].
Local Definition unit t := eta[! [t]].
Local Definition action := square_result_congruence g A B F x y.
Local Definition composite_action := square_result_congruence g A A GF x y.
Local Definition span := cell Eq g A (returned x) y.
Local Definition before t := target_transport g A (returned x) (returned y) y (composite_action t) (unit y).
Local Definition after t := target_transport g A (returned x) x y (unit x) t.
Local Definition natural := equality_normalization_naturality g A0 a a' GF eta x y.
Local Definition comparison :=
  constant_result_composite_action_comparison g A0 B0 A0 a a' b b' a a' G F x y p q c.
Local Definition cap :=
  target_transport_path_change g A (returned x) (returned y) y (unit y) (composite_action p) (composite_action q) comparison.
Local Definition reverse :=
  equality_path_rebase false g span (after p) (after p) (before p) (reflT span (after p)) (natural p).
Local Definition direct :=
  equality_path_rebase true g span (before p) (before q) (after q) cap (natural q).
Local Definition equal_routes := equality_path_rebase true g span (after p) (before p) (after q) reverse direct.
Definition constant_result_action_reflection :=
  fixed_endpoint_transport_cancel false false g A x (returned x) y (unit x) p q equal_routes.

Theorem constant_result_action_reflection_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_ty Gamma A) ->
  derivable Sigma (j_ty Gamma B) ->
  derivable Sigma (j_tm (A :: Gamma) F (wk_ty 1 B)) ->
  derivable Sigma (j_tm (B :: Gamma) G (wk_ty 1 A)) ->
  derivable Sigma (j_tm (A :: Gamma) eta (eqT (wk_ty 1 A) GF (var 0))) ->
  derivable Sigma (j_tm Gamma x A) ->
  derivable Sigma (j_tm Gamma y A) ->
  derivable Sigma (j_tm Gamma p (cell Eq g A x y)) ->
  derivable Sigma (j_tm Gamma q (cell Eq g A x y)) ->
  derivable Sigma (j_tm Gamma c (eqT (eqT B (fx x) (fx y)) (action p) (action q))) ->
  derivable Sigma (j_tm Gamma constant_result_action_reflection (eqT (cell Eq g A x y) p q)).
Proof.
  intros checked At Bt Ft Gt eta_t xt yt pt qt ct.
  assert (A_gap : derivable Sigma (j_side (s_gap Eq g A)))
    by (eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]).
  pose proof (compose_open_terms_typed Sigma Gamma A B A G F checked Gt Ft) as GF_t.
  destruct (EqualityNormalizationNaturality.instances_typed g A0 a a' GF eta Sigma Gamma x
    checked xt GF_t eta_t) as [rx_t ux].
  destruct (EqualityNormalizationNaturality.instances_typed g A0 a a' GF eta Sigma Gamma y
    checked yt GF_t eta_t) as [ry_t uy].
  assert (eq_A : forall s t, eqT A s t = cell Eq g A s t).
  { intros. exact (formed_higher_equality_type _ _ _ _ _ _ _ _ At). }
  rewrite eq_A in ux, uy.
  pose proof (constant_result_composite_action_comparison_typed g A0 B0 A0 a a' b b' a a' G F x y p q c
    Sigma Gamma checked At Bt At Ft Gt xt yt pt qt ct) as compare_t.
  change (derivable Sigma (j_tm Gamma comparison
    (eqT (eqT A (returned x) (returned y)) (composite_action p) (composite_action q)))) in compare_t.
  pose proof (formed_higher_equality_type _ _ _ _ _ _ (returned x) (returned y) At) as A_shape.
  change (eqT A (returned x) (returned y) = cell Eq g A (returned x) (returned y)) in A_shape.
  rewrite A_shape in compare_t.
  assert (composite_span_t : derivable Sigma (j_ty Gamma (cell Eq g A (returned x) (returned y)))).
  { apply ContractionReflexivityTyping.reflexivity_cell_formation; try assumption.
    exact (RenamingInduction.derivable_side_holds _ _ A_gap). }
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked compare_t)) as comparison_type.
  rewrite (formed_higher_equality_type _ _ _ _ _ _ _ _ composite_span_t) in comparison_type.
  destruct (typed_cell_endpoints _ _ _ _ _ _ _ comparison_type) as [cp cq].
  pose proof (target_transport_path_change_typed g A (returned x) (returned y) y (unit y)
    Sigma Gamma (composite_action p) (composite_action q) comparison
    checked At A_gap rx_t ry_t yt uy cp cq compare_t) as cap_t.
  fold span before cap in cap_t.
  assert (span_t : derivable Sigma (j_ty Gamma span)).
  { pose proof (target_transport_typed Sigma Gamma g A (returned x) x y (unit x) p
      checked At A_gap rx_t xt yt ux pt) as t.
    exact (Logic.proj2 (term_presupposition _ _ _ _ checked t)). }
  assert (span_shape : forall s t, eqT span s t = cell Eq g span s t).
  { intros. exact (formed_higher_equality_type _ _ _ _ _ _ _ _ span_t). }
  assert (span_gap : derivable Sigma (j_side (s_gap Eq g span)))
    by (eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]).
  assert (natural_t : forall t, derivable Sigma (j_tm Gamma t (cell Eq g A x y)) ->
    derivable Sigma (j_tm Gamma (natural t) (cell Eq g span (before t) (after t)))).
  { intros t tt. rewrite <- span_shape.
    exact (equality_normalization_naturality_typed g A0 a a' GF eta x Sigma Gamma y t
      checked At xt yt tt GF_t eta_t). }
  rewrite span_shape in cap_t.
  destruct (typed_cell_endpoints _ _ _ _ _ _ _ (Logic.proj2
    (term_presupposition _ _ _ _ checked cap_t))) as [before_p before_q].
  destruct (typed_cell_endpoints _ _ _ _ _ _ _ (Logic.proj2
    (term_presupposition _ _ _ _ checked (natural_t _ pt)))) as [_ after_p].
  destruct (typed_cell_endpoints _ _ _ _ _ _ _ (Logic.proj2
    (term_presupposition _ _ _ _ checked (natural_t _ qt)))) as [_ after_q].
  pose proof (formed_higher_reflexivity_typed _ _ _ _ _ _ _ span_t after_p) as refl_p.
  rewrite span_shape in refl_p.
  pose proof (equality_path_rebase_typed Sigma Gamma false g span (after p) (after p) (before p)
    (reflT span (after p)) (natural p) checked span_t span_gap after_p after_p before_p refl_p (natural_t _ pt))
    as reverse_t.
  pose proof (equality_path_rebase_typed Sigma Gamma true g span (before p) (before q) (after q)
    cap (natural q) checked span_t span_gap before_p before_q after_q cap_t (natural_t _ qt)) as direct_t.
  pose proof (equality_path_rebase_typed Sigma Gamma true g span (after p) (before p) (after q)
    reverse direct checked span_t span_gap after_p before_p after_q reverse_t direct_t) as routes_t.
  rewrite <- span_shape in routes_t.
  exact (fixed_endpoint_transport_cancel_typed false false g A x (returned x) y (unit x) Sigma Gamma
    p q equal_routes checked At A_gap xt rx_t yt ux pt qt routes_t).
Qed.
End Reflect.
