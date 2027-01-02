(* The induced cylinder path has the prescribed directed readout at reflexivity. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ArrowIntervalFormation CanonicalCylinderArrowPath CanonicalCylinderArrowPathEndpoint
  CanonicalCylinderArrowPathEndpointBeta CanonicalCylinderArrowReadout CanonicalCylinderArrowReadoutCenter
  CylinderEndpointProjection DirectedArrowEquality DirectedPullbackCylinder EqualityActionComputation
  Presupposition UnaryCanonicalCylinder.

Section Point.
Context (s : side) (W X a b z : tm).
Local Definition T := cellT s W X a b.
Local Definition identity := reflT T z.
Local Definition cave := unary_cylinder_part s W X a b z 0.
Local Definition path := canonical_cylinder_arrow_path s W X a b z z identity.
Local Definition delta := CanonicalCylinderArrowPathEndpoint.delta s W X a b z.
Local Definition l := unary_cylinder_part s W X a b z 1.
Local Definition r := unary_cylinder_part s W X a b z 2.
Local Definition h := unary_cylinder_part s W X a b z 3.
Local Definition e0 := canonical_cylinder_arrow_path_endpoint s W X a b z false z identity.
Local Definition e1 := canonical_cylinder_arrow_path_endpoint s W X a b z true z identity.
Local Definition f0 := canonical_cylinder_arrow_path_endpoint_beta s W X a b z false.
Local Definition f1 := canonical_cylinder_arrow_path_endpoint_beta s W X a b z true.
Definition canonical_cylinder_arrow_readout_point :=
  canonical_cylinder_arrow_readout_center_comparison s W I_ X cave (Iend false) (Iend true) Iarr path delta
    a b z l r h e0 e1 f0 f1.
Definition canonical_cylinder_arrow_readout_value w k :=
  directed_arrow_equality_chain Cocart s W X a b (unary_cylinder_move s W X cave a b l r) z w h k.
Definition canonical_cylinder_arrow_readout_value_type w k :=
  eqT (canonical_cylinder_arrow_readout_type s W X a b z w)
    (canonical_cylinder_arrow_readout s W X a b z w k) (canonical_cylinder_arrow_readout_value w k).

Local Lemma point_type :
  canonical_cylinder_arrow_readout_value_type z identity =
  canonical_cylinder_arrow_readout_center_type s W I_ X cave (Iend false) (Iend true) Iarr
    path a b z l r h e0 e1.
Proof.
  unfold canonical_cylinder_arrow_readout_value_type, canonical_cylinder_arrow_readout_value,
    canonical_cylinder_arrow_readout_type, canonical_cylinder_arrow_readout.
  rewrite !unary_cylinder_to_move.
  unfold cave, path, l, r, h, e0, e1, identity, T.
  destruct s.
  - reflexivity.
  - reflexivity.
Qed.

Local Lemma endpoint_type (which : bool) :
  canonical_cylinder_arrow_path_endpoint_type s W X a b z which z identity =
  canonical_cylinder_arrow_endpoint_center_type s W I_ X cave path (Iend which)
    (if which then b else a) (if which then r else l).
Proof. unfold cave, path, l, r, identity, T. now destruct which. Qed.

Local Lemma endpoint_beta_type (which : bool) :
  canonical_cylinder_arrow_path_endpoint_beta_type s W X a b z which =
  eqT (canonical_cylinder_arrow_endpoint_center_type s W I_ X cave path (Iend which)
      (if which then b else a) (if which then r else l))
    (canonical_cylinder_arrow_path_endpoint s W X a b z which z identity)
    (canonical_cylinder_arrow_endpoint_center s W I_ X cave path delta (Iend which)
      (if which then b else a) (if which then r else l)).
Proof.
  unfold canonical_cylinder_arrow_path_endpoint_beta_type.
  fold identity. rewrite endpoint_type.
  unfold cave, path, l, r, delta, identity, T.
  destruct which, s.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
Qed.

Theorem canonical_cylinder_arrow_readout_point_typed Σ Γ :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ a (mapT W X)) -> derivable Σ (j_tm Γ b (mapT W X)) ->
  derivable Σ (j_tm Γ z T) ->
  derivable Σ (j_tm Γ canonical_cylinder_arrow_readout_point
    (canonical_cylinder_arrow_readout_value_type z identity)).
Proof.
  intros registry Wt Xt atype btype zt.
  destruct (unary_canonical_cylinder_typed Σ Γ s W X a b z registry Wt Xt atype btype zt)
    as (mt & lt & rt & ht).
  destruct (free_arrow_typed Σ Γ (term_context _ _ _ _ Wt)) as [It [ends arr]].
  pose proof (directed_arrow_refl_typed Σ Γ Cocart s W X a b z registry zt) as id_t.
  change (derivable Σ (j_tm Γ identity (eqT T z z))) in id_t.
  pose proof (canonical_cylinder_arrow_path_typed s W X a b z z identity Σ Γ registry Wt Xt atype btype zt zt id_t) as path_t.
  pose proof (constant_result_congruence_beta_from_typed Σ Γ (gap_at s) T (maps (cylinder_inputs s W) X)
    (CanonicalCylinderArrowPath.body s W X a b) z z identity _ path_t) as dt.
  pose proof (canonical_cylinder_arrow_path_endpoint_typed Σ Γ s W X a b z false z identity
    registry Wt Xt atype btype zt zt id_t) as e0t.
  pose proof (canonical_cylinder_arrow_path_endpoint_typed Σ Γ s W X a b z true z identity
    registry Wt Xt atype btype zt zt id_t) as e1t.
  pose proof (canonical_cylinder_arrow_path_endpoint_beta_typed Σ Γ s W X a b z false
    registry Wt Xt atype btype zt) as f0t.
  pose proof (canonical_cylinder_arrow_path_endpoint_beta_typed Σ Γ s W X a b z true
    registry Wt Xt atype btype zt) as f1t.
  assert (shape : cylinder_inputs s W = CylinderEndpointProjection.shape s W I_) by now destruct s.
  change (derivable Σ (j_tm Γ cave (maps (cylinder_inputs s W) X))) in mt.
  change (derivable Σ (j_tm Γ path (eqT (maps (cylinder_inputs s W) X) cave cave))) in path_t.
  rewrite !CanonicalCylinderArrowPath.body_at in dt.
  change (derivable Σ (j_tm Γ delta (eqT (eqT (maps (cylinder_inputs s W) X) cave cave)
    path (reflT (maps (cylinder_inputs s W) X) cave)))) in dt.
  rewrite shape in mt, path_t, dt.
  assert (coordinates : forall which, pullback_cylinder_end s W X cave which =
    CylinderEndpointProjection.evaluate s W I_ X cave (Iend which)).
  { intro which. unfold cave. destruct s, which; reflexivity. }
  assert (read : unary_cylinder_eval s W X cave =
    CanonicalCylinderArrowReadoutCenter.interval s W I_ X cave (Iend false) (Iend true) Iarr).
  { unfold cave. destruct s; reflexivity. }
  change (derivable Σ (j_tm Γ l (eqm W X (pullback_cylinder_end s W X cave false) a))) in lt.
  change (derivable Σ (j_tm Γ r (eqm W X (pullback_cylinder_end s W X cave true) b))) in rt.
  change (derivable Σ (j_tm Γ h (eqT T (unary_cylinder_move s W X cave a b l r) z))) in ht.
  rewrite unary_cylinder_to_move in ht.
  rewrite (coordinates false) in lt, ht. rewrite (coordinates true) in rt, ht.
  rewrite read in ht.
  rewrite endpoint_type in e0t, e1t. rewrite endpoint_beta_type in f0t, f1t.
  unfold canonical_cylinder_arrow_readout_point.
  rewrite point_type.
  exact (canonical_cylinder_arrow_readout_center_comparison_typed Σ Γ s W I_ X cave
    (Iend false) (Iend true) Iarr path delta a b z l r h e0 e1 f0 f1 Wt It Xt mt
    (ends false) (ends true) arr path_t dt atype btype zt lt rt ht e0t e1t f0t f1t).
Qed.
End Point.
