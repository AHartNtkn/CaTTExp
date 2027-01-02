(* Read an induced canonical-cylinder path at the displayed arrow endpoints. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ArrowIntervalFormation CanonicalCylinderArrowPath CanonicalCylinderArrowPathEndpoint
  CylinderEndpointConjugationCancellation CylinderEndpointProjection CylinderEquationEvaluation CylinderEvaluationRebase
  DirectedPullbackCylinder Presupposition ResultTypeFormation UnaryCanonicalCylinder.

Section Readout.
Context (s : side) (W X a b z w h : tm).
Local Definition cave x := unary_cylinder_part s W X a b x 0.
Local Definition coord x flag := pullback_cylinder_end s W X (cave x) flag.
Local Definition obs x := unary_cylinder_eval s W X (cave x).
Local Definition beta x (flag : bool) := unary_cylinder_part s W X a b x (if flag then 2 else 1).
Local Definition witness x := unary_cylinder_part s W X a b x 3.
Local Definition path := canonical_cylinder_arrow_path s W X a b z w h.
Local Definition act flag :=
  CylinderEndpointProjection.evaluated_equation s W I_ X (cave z) (cave w) path (Iend flag).
Local Definition directed :=
  cylinder_equation_evaluation s W I_ X (cave z) (cave w) path (Iend false) (Iend true) Iarr.
Local Definition endpoint flag := canonical_cylinder_arrow_path_endpoint s W X a b z flag w h.
Local Definition adjust flag :=
  cylinder_endpoint_conjugation_cancellation W X (coord z flag) (coord w flag) (if flag then b else a)
    (act flag) (beta z flag) (beta w flag) (endpoint flag).
Definition canonical_cylinder_arrow_readout :=
  cylinder_evaluation_rebase s W X (coord z false) (coord z true) (coord w false) (coord w true) a b
    (obs z) (obs w) w (act false) (act true) (beta w false) (beta w true) directed (witness w)
    (beta z false) (beta z true) (adjust false) (adjust true).
Definition canonical_cylinder_arrow_readout_type :=
  eqT (cellT s W X a b) (unary_cylinder_move s W X (cave z) a b (beta z false) (beta z true)) w.

Local Lemma evaluate_end x flag :
  pullback_cylinder_end s W X x flag = CylinderEndpointProjection.evaluate s W I_ X x (Iend flag).
Proof. now destruct s, flag. Qed.

Local Lemma endpoint_shape x flag :
  coord x flag = CylinderEndpointProjection.evaluate s W I_ X (cave x) (Iend flag).
Proof. unfold coord, cave. now destruct s, flag. Qed.

Theorem canonical_cylinder_arrow_readout_typed Σ Γ :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ a (mapT W X)) -> derivable Σ (j_tm Γ b (mapT W X)) ->
  derivable Σ (j_tm Γ z (cellT s W X a b)) -> derivable Σ (j_tm Γ w (cellT s W X a b)) ->
  derivable Σ (j_tm Γ h (eqT (cellT s W X a b) z w)) ->
  derivable Σ (j_tm Γ canonical_cylinder_arrow_readout canonical_cylinder_arrow_readout_type).
Proof.
  intros registry Wt Xt atype btype zt wt ht.
  destruct (unary_canonical_cylinder_typed Σ Γ s W X a b z registry Wt Xt atype btype zt)
    as (zt' & zl & zr & zw).
  destruct (unary_canonical_cylinder_typed Σ Γ s W X a b w registry Wt Xt atype btype wt)
    as (wt' & wl & wr & ww).
  change (derivable Σ (j_tm Γ (cave z) (maps (cylinder_inputs s W) X))) in zt'.
  change (derivable Σ (j_tm Γ (cave w) (maps (cylinder_inputs s W) X))) in wt'.
  pose proof (canonical_cylinder_arrow_path_typed s W X a b z w h Σ Γ registry Wt Xt atype btype zt wt ht) as path_t.
  destruct (free_arrow_typed Σ Γ (term_context _ _ _ _ Wt)) as [It [ends arrow]].
  assert (inputs : cylinder_inputs s W = CylinderEndpointProjection.shape s W I_) by now destruct s.
  rewrite inputs in zt', wt'.
  unfold canonical_cylinder_arrow_path_type, CanonicalCylinderArrowPath.B in path_t. rewrite inputs in path_t.
  pose proof (cylinder_equation_evaluation_typed Σ Γ s W I_ X (cave z) (cave w) path (Iend false) (Iend true) Iarr
    Wt It Xt zt' wt' path_t (ends false) (ends true) arrow) as directed_t.
  pose proof (CylinderEndpointProjection.evaluated_equation_typed Σ Γ s W I_ X (cave z) (cave w) path (Iend false)
    Wt It Xt zt' wt' path_t (ends false)) as a0_t.
  pose proof (CylinderEndpointProjection.evaluated_equation_typed Σ Γ s W I_ X (cave z) (cave w) path (Iend true)
    Wt It Xt zt' wt' path_t (ends true)) as a1_t.
  unfold CylinderEndpointProjection.evaluated_equation_type in a0_t, a1_t.
  rewrite <- !endpoint_shape in a0_t, a1_t.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry a0_t)) as a0_type.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry a1_t)) as a1_type.
  apply typed_cell_endpoints in a0_type as [z0t w0t].
  apply typed_cell_endpoints in a1_type as [z1t w1t].
  pose proof (canonical_cylinder_arrow_path_endpoint_typed Σ Γ s W X a b z false w h registry Wt Xt atype btype zt wt ht) as lcomp.
  pose proof (canonical_cylinder_arrow_path_endpoint_typed Σ Γ s W X a b z true w h registry Wt Xt atype btype zt wt ht) as rcomp.
  unfold canonical_cylinder_arrow_path_endpoint_type, CanonicalCylinderArrowPathEndpoint.target,
    CanonicalCylinderArrowPathEndpoint.value, CanonicalCylinderArrowPathEndpoint.eval in lcomp, rcomp.
  rewrite <- !evaluate_end in lcomp, rcomp.
  change (derivable Σ (j_tm Γ (endpoint false)
    (eqq W X (coord z false) (coord w false) (act false)
      (CylinderEvaluationPostcomposition.cylinder_endpoint_chain W X (coord z false) a (coord w false)
        (beta z false) (UnaryArrowTransport.reverse_map_equality W X (coord w false) a (beta w false)))))) in lcomp.
  change (derivable Σ (j_tm Γ (endpoint true)
    (eqq W X (coord z true) (coord w true) (act true)
      (CylinderEvaluationPostcomposition.cylinder_endpoint_chain W X (coord z true) b (coord w true)
        (beta z true) (UnaryArrowTransport.reverse_map_equality W X (coord w true) b (beta w true)))))) in rcomp.
  pose proof (cylinder_endpoint_conjugation_cancellation_typed Σ Γ W X (coord z false) (coord w false) a
    (act false) (beta z false) (beta w false) (endpoint false)
    Wt Xt z0t w0t atype a0_t zl wl lcomp) as adjust_l.
  pose proof (cylinder_endpoint_conjugation_cancellation_typed Σ Γ W X (coord z true) (coord w true) b
    (act true) (beta z true) (beta w true) (endpoint true)
    Wt Xt z1t w1t btype a1_t zr wr rcomp) as adjust_r.
  rewrite <- inputs in zt', wt'.
  pose proof (unary_cylinder_eval_typed Σ Γ s W X (cave z) registry zt') as oz.
  pose proof (unary_cylinder_eval_typed Σ Γ s W X (cave w) registry wt') as ow.
  rewrite unary_cylinder_to_move in ww.
  unfold canonical_cylinder_arrow_readout_type.
  unfold cylinder_equation_evaluation_type in directed_t.
  rewrite <- !evaluate_end in directed_t.
  assert (carrier_shape : forall m, CylinderPostcomposition.cyl s W I_ X m =
    Cel (cylinder_hom s W X) m) by (intro; now destruct s).
  rewrite !carrier_shape in directed_t.
  assert (interval_shape : Slot I_ (Iend false) (Iend true) Iarr (gap_at s) = the_I (gap_at s)) by reflexivity.
  rewrite interval_shape in directed_t.
  rewrite unary_cylinder_to_move.
  exact (cylinder_evaluation_rebase_typed Σ Γ s W X (coord z false) (coord z true) (coord w false) (coord w true) a b
    (obs z) (obs w) w (act false) (act true) (beta w false) (beta w true) directed (witness w)
    (beta z false) (beta z true) (adjust false) (adjust true)
    registry Wt Xt z0t z1t w0t w1t atype btype oz ow wt a0_t a1_t wl wr directed_t ww zl zr adjust_l adjust_r).
Qed.
End Readout.
