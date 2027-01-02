(* Read each exact binary pullback return route as two directed comparisons. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import BinaryPullbackSquarePath BundledCylinderPullback
  CylinderEndpointBinaryChain CylinderEndpointProjection CylinderEndpointSpanComputation
  CylinderEquationEvaluationChainReadout Presupposition ResultTypeFormation.
Import ListNotations.
Module R := BinaryPullbackSquarePath.
Module C := CylinderEndpointBinaryChain.
Local Opaque thenm pre postc glue.

Section Routes.
Context (s : side) (W J U E S X e q p t square m n pe pq i j arrow : tm).
Local Definition A := match s with After => W | Before => J end.
Local Definition B := match s with After => J | Before => W end.
Local Definition T := maps (CylinderEndpointProjection.shape s W J) X.
Local Definition left := R.left A B U E X e p.
Local Definition right := R.right A B U S X q t.
Local Definition start := left m.
Local Definition finish := right n.
Local Definition middle (first : bool) := if first then left n else right m.
Local Definition step0 (first : bool) :=
  if first then R.posted_E A B U E X e p m n pe
  else binary_pullback_square_path A B U E S X e q p t square m.
Local Definition step1 (first : bool) :=
  if first then binary_pullback_square_path A B U E S X e q p t square n
  else R.posted_S A B U S X q t m n pq.
Local Definition route first := binary_pullback_square_path_route A B U E S X e q p t square m n pe pq first.
Local Lemma route_shape first :
  route first = C.binary_chain s W J X start (middle first) finish (step0 first) (step1 first).
Proof.
  unfold route, start, middle, finish, step0, step1, left, right, A, B.
  now destruct first, s.
Qed.

Definition binary_pullback_mixed_directed_readout first :=
  cylinder_equation_evaluation_chain_readout s W J X start (middle first) finish (step0 first) (step1 first) i j arrow.
Definition binary_pullback_mixed_directed_readout_type first :=
  cylinder_equation_evaluation_chain_readout_type s W J X start (middle first) finish (step0 first) (step1 first) i j arrow.
Definition binary_pullback_mixed_directed_comparison first :=
  cylinder_equation_evaluation_chain_comparison s W J X start (middle first) finish (step0 first) (step1 first) i j arrow.

Local Lemma read_chain_inputs Σ Γ x y z h k :
  derivable Σ (j_tm Γ (C.binary_chain s W J X x y z h k) (eqT T x z)) ->
  derivable Σ (j_tm Γ h (eqT T x y)) /\
    derivable Σ (j_tm Γ k (eqT T y z)).
Proof.
  unfold C.binary_chain, BundledCylinderPullback.binary_eq_chain, T.
  destruct s; intro typed;
    destruct (binary_span_paths_typed _ _ _ _ _ _ _ _ _ typed) as [rev_t kt];
    destruct (binary_span_paths_typed _ _ _ _ _ _ _ _ _ rev_t) as [ht _]; split; assumption.
Qed.

Theorem binary_pullback_mixed_directed_comparison_typed Σ Γ first :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ J star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ (route first) (eqT T start finish)) ->
  derivable Σ (j_tm Γ i (maps [] J)) -> derivable Σ (j_tm Γ j (maps [] J)) ->
  derivable Σ (j_tm Γ arrow (cell To 0 (maps [] J) i j)) ->
  derivable Σ (j_tm Γ (binary_pullback_mixed_directed_comparison first) (binary_pullback_mixed_directed_readout_type first)).
Proof.
  intros registry Wt Jt Xt route_t it jt arrow_t.
  rewrite route_shape in route_t.
  destruct (read_chain_inputs _ _ _ _ _ _ _ route_t) as [step0_t step1_t].
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry step0_t)) as start_type.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry step1_t)) as finish_type.
  assert (corners : derivable Σ (j_tm Γ start T) /\
    derivable Σ (j_tm Γ (middle first) T) /\
    derivable Σ (j_tm Γ finish T)).
  { unfold T in *. destruct s.
    all: destruct (typed_cell_endpoints _ _ _ _ _ _ _ start_type) as [start_t mid_t];
      exact (conj start_t (conj mid_t (Logic.proj2 (typed_cell_endpoints _ _ _ _ _ _ _ finish_type)))). }
  destruct corners as (start_t & mid_t & finish_t).
  exact (cylinder_equation_evaluation_chain_comparison_typed s W J X start (middle first) finish
    (step0 first) (step1 first) i j arrow Σ Γ registry Wt Jt Xt start_t mid_t finish_t step0_t step1_t it jt arrow_t).
Qed.
End Routes.
