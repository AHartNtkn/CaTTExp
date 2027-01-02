(* Compute the directed observations of the two exact left mixed routes. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ArrowIntervalFormation BinaryPullbackMixedDirectedReadout CylinderEndpointProjection
  Presupposition ResultTypeFormation.
From CaTTExp.Derived Require Import FibrationCommaTyping PullbackChiBaseSquares PullbackChiLeftCylinderReturnProjections
  PullbackChiLeftProjection.
Import ListNotations.
Module L := PullbackChiLeftCylinderReturnProjections.
Module R := BinaryPullbackMixedDirectedReadout.
Local Opaque thenm pre postc glue.
Local Lemma routes_typed Σ Γ s W X a b first last :
  let T := eqT (maps (CylinderEndpointProjection.shape s W I_) X) a b in
  derivable Σ (j_ty Γ (eqT T first last)) ->
  derivable Σ (j_tm Γ first T) /\ derivable Σ (j_tm Γ last T).
Proof. intros T. unfold T. destruct s; now apply typed_cell_endpoints. Qed.
Section Left.
Context (v : sign) (s : side) (S X t : tm) (G : list tm).
Local Definition W := L.W v s S X t G.
Local Definition U := L.U S X t G.
Local Definition E := L.E G.
Local Definition e := PullbackChiLeftProjection.e S X t G.
Local Definition q := PullbackChiBaseSquares.q S X t G.
Local Definition p := L.p G.
Local Definition square := L.sq S X t G.
Local Definition m := L.before_cylinder v s S X t G.
Local Definition n := L.after_cylinder v s S X t G.
Local Definition pe := pullback_chi_left_cylinder_return_projection v s S X t G true.
Local Definition pq := pullback_chi_left_cylinder_return_projection v s S X t G false.
Definition pullback_chi_left_cylinder_mixed_directed_readout first :=
  binary_pullback_mixed_directed_readout s W I_ U E S X e q p t square m n pe pq
    (Iend false) (Iend true) Iarr first.
Definition pullback_chi_left_cylinder_mixed_directed_readout_type first :=
  binary_pullback_mixed_directed_readout_type s W I_ U E S X e q p t square m n pe pq
    (Iend false) (Iend true) Iarr first.
Definition pullback_chi_left_cylinder_mixed_directed_comparison first :=
  binary_pullback_mixed_directed_comparison s W I_ U E S X e q p t square m n pe pq
    (Iend false) (Iend true) Iarr first.

Theorem pullback_chi_left_cylinder_mixed_directed_comparison_typed Σ Γ first :
  definitions_ok Σ -> derivable Σ (j_tm Γ S star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ t (mapT S X)) ->
  Forall (derivable Σ) (families_ok Γ [Fibration X v s G]) ->
  derivable Σ (j_tm Γ (pullback_chi_left_cylinder_mixed_directed_comparison first)
    (pullback_chi_left_cylinder_mixed_directed_readout_type first)).
Proof.
  intros registry St Xt tt family.
  destruct (PullbackChiBaseSquares.pulled_frame_typed v s S X t G Σ Γ registry St Xt tt family) as (Ut & _ & Vt & _ & ut & _).
  destruct (lax_comma_generators_typed Σ Γ v s (L.V v s S X t G) U (L.u v s S X t G)
    registry Vt Ut ut) as (Wt & _).
  destruct (free_arrow_typed Σ Γ (term_context _ _ _ _ Wt)) as [It [ends arr]].
  pose proof (pullback_chi_left_cylinder_mixed_type_formed v s S X t G Σ Γ registry St Xt tt family) as formed.
  assert (inputs : CylinderEndpointProjection.shape s W I_ = [R.A s W I_; R.B s W I_])
    by now destruct s.
  assert (formed' : derivable Σ (j_ty Γ
    (eqT (eqT (maps (CylinderEndpointProjection.shape s W I_) X)
      (R.start s W I_ U E X e p m) (R.finish s W I_ U S X q t n))
      (R.route s W I_ U E S X e q p t square m n pe pq true)
      (R.route s W I_ U E S X e q p t square m n pe pq false)))).
  { rewrite inputs. exact formed. }
  destruct (routes_typed Σ Γ s W X (R.start s W I_ U E X e p m) (R.finish s W I_ U S X q t n)
    (R.route s W I_ U E S X e q p t square m n pe pq true)
    (R.route s W I_ U E S X e q p t square m n pe pq false) formed') as [first_t last_t].
  destruct first.
  - exact (binary_pullback_mixed_directed_comparison_typed s W I_ U E S X e q p t square m n pe pq
      (Iend false) (Iend true) Iarr Σ Γ true registry Wt It Xt first_t (ends false) (ends true) arr).
  - exact (binary_pullback_mixed_directed_comparison_typed s W I_ U E S X e q p t square m n pe pq
      (Iend false) (Iend true) Iarr Σ Γ false registry Wt It Xt last_t (ends false) (ends true) arr).
Qed.
End Left.
