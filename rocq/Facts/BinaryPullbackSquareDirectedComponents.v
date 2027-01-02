(* Directed evaluation of the exact binary pullback square splits along its two native pastes. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import BinaryPullbackSquareEndpoint BinaryPostcompositionComparisons CanonicalCylinderPostcomposition
  ContractionReflexivity CylinderEndpointProjection CylinderEquationEvaluationChainReadout
  CylinderEndpointPostcompositionCoherences CylinderPostcomposition ProductProjectionTyping BinaryPostcompositionTyping BundledCylinderPullback
  OrderedTensorDirectBeta Presupposition ResultTypeFormation EqualityTelescopeFormation BinaryPullbackSquarePath.

Module S := BinaryPullbackSquareEndpoint.
Module P := CylinderEndpointPostcompositionCoherences.

Section Components.
Context (s : side) (W J U E F X e q p t sq m i j arrow : tm).
Local Definition T Y := maps (CylinderEndpointProjection.shape s W J) Y.
Local Definition post := CylinderPostcomposition.post s W J.
Local Definition on_E := post U E m e.
Local Definition on_F := post U F m q.
Local Definition left := post E X on_E p.
Local Definition right := post F X on_F t.
Local Definition ep := thenm U E X e p.
Local Definition qt := thenm U F X q t.
Local Definition mid_E := CylinderPostcomposition.post s W J U X m ep.
Local Definition mid_S := CylinderPostcomposition.post s W J U X m qt.
Local Definition assoc_E := P.binary_assoc_at s W J U E X m e p.
Local Definition assoc_S := P.binary_assoc_at s W J U F X m q t.
Local Definition whisk := P.binary_whisk_eq_at s W J U X m ep qt sq.
Local Definition first := CylinderEndpointBinaryChain.binary_chain s W J X left mid_E mid_S assoc_E whisk.
Local Definition reverse :=
  equality_span_map (CylinderEndpointProjection.shape s W J) X right mid_S right assoc_S (reflT (T X) right).
Lemma binary_pullback_square_directed_components_path :
  CylinderEndpointBinaryChain.binary_chain s W J X left mid_S right first reverse =
  binary_pullback_square_path (S.A s W J) (S.B s W J) U E F X e q p t sq m.
Proof.
  rewrite <- (S.endpoint_shape s W J U E F X e q p t sq m).
  reflexivity.
Qed.
Definition binary_pullback_square_directed_components (inner : bool) :=
  if inner then cylinder_equation_evaluation_chain_comparison s W J X left mid_E mid_S assoc_E whisk i j arrow
  else cylinder_equation_evaluation_chain_comparison s W J X left mid_S right first reverse i j arrow.
Definition binary_pullback_square_directed_components_type (inner : bool) :=
  if inner then cylinder_equation_evaluation_chain_readout_type s W J X left mid_E mid_S assoc_E whisk i j arrow
  else cylinder_equation_evaluation_chain_readout_type s W J X left mid_S right first reverse i j arrow.
Theorem binary_pullback_square_directed_components_typed Σ Γ inner :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ J star) -> derivable Σ (j_tm Γ U star) ->
  derivable Σ (j_tm Γ E star) -> derivable Σ (j_tm Γ F star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ e (mapT U E)) -> derivable Σ (j_tm Γ q (mapT U F)) ->
  derivable Σ (j_tm Γ p (mapT E X)) -> derivable Σ (j_tm Γ t (mapT F X)) ->
  derivable Σ (j_tm Γ sq (eqm U X ep qt)) -> derivable Σ (j_tm Γ m (T U)) ->
  derivable Σ (j_tm Γ i (maps [] J)) -> derivable Σ (j_tm Γ j (maps [] J)) ->
  derivable Σ (j_tm Γ arrow (cell To 0 (maps [] J) i j)) ->
  derivable Σ (j_tm Γ (binary_pullback_square_directed_components inner)
    (binary_pullback_square_directed_components_type inner)).
Proof.
  intros registry Wt Jt Ut Et Ft Xt et qt_t pt tt sqt mt it jt art.
  assert (post_t : forall Y Z x f, derivable Σ (j_tm Γ Y star) -> derivable Σ (j_tm Γ Z star) ->
    derivable Σ (j_tm Γ x (T Y)) -> derivable Σ (j_tm Γ f (mapT Y Z)) ->
    derivable Σ (j_tm Γ (post Y Z x f) (T Z))).
  { intros. unfold post, T in *. destruct s; apply binary_postcomposition_typed; assumption. }
  pose proof (post_t U E m e Ut Et mt et) as mE.
  pose proof (post_t U F m q Ut Ft mt qt_t) as mF.
  pose proof (post_t E X on_E p Et Xt mE pt) as left_t.
  pose proof (post_t F X on_F t Ft Xt mF tt) as right_t.
  pose proof (thenm_typed Σ Γ U E X e p Ut Et Xt et pt) as ept.
  pose proof (thenm_typed Σ Γ U F X q t Ut Ft Xt qt_t tt) as qtt.
  pose proof (post_t U X m ep Ut Xt mt ept) as mid_Et.
  pose proof (post_t U X m qt Ut Xt mt qtt) as mid_St.
  assert (e_t : derivable Σ (j_tm Γ assoc_E (eqT (T X) left mid_E))).
  { unfold assoc_E, assoc_S, T, left, right, mid_E, mid_S, on_E, on_F, post in *; destruct s; [exact (binary_assoc_typed Σ Γ W J U E X m e p registry Wt Jt Ut Et Xt mt et pt)|
      exact (binary_assoc_typed Σ Γ J W U E X m e p registry Jt Wt Ut Et Xt mt et pt)]. }
  assert (s_t : derivable Σ (j_tm Γ assoc_S (eqT (T X) right mid_S))).
  { unfold assoc_E, assoc_S, T, left, right, mid_E, mid_S, on_E, on_F, post in *; destruct s; [exact (binary_assoc_typed Σ Γ W J U F X m q t registry Wt Jt Ut Ft Xt mt qt_t tt)|
      exact (binary_assoc_typed Σ Γ J W U F X m q t registry Jt Wt Ut Ft Xt mt qt_t tt)]. }
  assert (wh_t : derivable Σ (j_tm Γ whisk (eqT (T X) mid_E mid_S))).
  { unfold whisk, T, mid_E, mid_S, post in *; destruct s; [exact (binary_whisk_equation_typed Σ Γ W J U X m ep qt sq registry Wt Jt Ut Xt mt ept qtt sqt)|
      exact (binary_whisk_equation_typed Σ Γ J W U X m ep qt sq registry Jt Wt Ut Xt mt ept qtt sqt)]. }
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry left_t)) as formed.
  assert (ident : derivable Σ (j_tm Γ (reflT (T X) right) (eqT (T X) right right))).
  { pose proof (equality_type_formation_at_last_gap _ _ _ _ _ formed right_t right_t) as ty.
    unfold T in *. destruct s; exact (refl_at_typed Σ Γ 2 _ _ _ ty). }
  pose proof (equality_span_map_typed Σ Γ (CylinderEndpointProjection.shape s W J) X right mid_S right
    assoc_S (reflT (T X) right) registry formed right_t mid_St right_t s_t ident) as reverse_t.
  change (derivable Σ (j_tm Γ reverse (eqT (T X) mid_S right))) in reverse_t.
  assert (first_t : derivable Σ (j_tm Γ first (eqT (T X) left mid_S))).
  { unfold first, T in *. destruct s; apply BundledCylinderPullback.binary_eq_chain_typed; assumption. }
  destruct inner.
  - exact (cylinder_equation_evaluation_chain_comparison_typed s W J X left mid_E mid_S assoc_E whisk i j arrow
      Σ Γ registry Wt Jt Xt left_t mid_Et mid_St e_t wh_t it jt art).
  - exact (cylinder_equation_evaluation_chain_comparison_typed s W J X left mid_S right first reverse i j arrow
      Σ Γ registry Wt Jt Xt left_t mid_St right_t first_t reverse_t it jt art).
Qed.
End Components.
