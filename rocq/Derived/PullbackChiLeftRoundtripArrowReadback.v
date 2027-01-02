(* Read the left χ roundtrip's directed field on each leg of the pullback. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import LiftArrowTransformEquations LiftCarrierFormation Presupposition ProductProjectionTyping PullbackChiFrame
  ResidualFormation ResultTypeFormation TermFormation.
From CaTTExp.Derived Require Import ChiForwardNaturality ChiLeftConeProjection FibrationCommaTyping LeftConeArrowAtMap PullbackChiBaseSquares
  PullbackChiInverse PullbackChiLeftProjectedRoundtrip PullbackChiLeftProjection.
Import ListNotations.
Module Frame := PullbackChiFrame.
Module Left := PullbackChiLeftProjection.
Module Base := PullbackChiBaseSquares.
Module Readout := PrefixedLeftConeArrow.

Local Opaque thenm postc pre glue pull_sg Rsg Lsg.
Section Readback.
Context (v : sign) (s : side) (S X t : tm) (G : list tm).
Local Definition U := Frame.U S X t G.
Local Definition E := Left.E G.
Local Definition V := Frame.V v s S X t G.
Local Definition q := Frame.q S X t G.
Local Definition a := Frame.target v s S X t G.
Local Definition a_E := Left.lifted v s S X t G.
Local Definition a_S := Base.fq v s S X t G.
Local Definition L := pulled_chi_left v s S X t G.
Local Definition R := pulled_chi_right v s S X t G.
Local Definition W := gen L 0.
Local Definition h := gen L 1.
Local Definition z := gen L 2.
Local Definition w := gen L 3.
Local Definition roundtrip := thenm W (gen R 0) W (pulled_chi_forward v s S X t G) (pullback_chi_inverse v s S X t G).
Local Definition object (total : bool) := if total then E else S.
Local Definition prefix (total : bool) := if total then a_E else a_S.
Local Definition z_leg (total : bool) := if total then Left.yE v s S X t G else thenm W U S z q.
Local Definition arrow (total : bool) :=
  if total then Left.arrow v s S X t G
  else pullback_chi_left_cone_arrow v s U S V a a_S q (Base.cmp v s S X t G) W h z w.
Local Definition cone (total : bool) := Lsg v s V (object total) (prefix total).
Local Definition leg (total : bool) :=
  if total then pullback_chi_left_projection v s S X t G else Base.left_readback v s S X t G.
Local Definition projected_return (total : bool) :=
  if total then pullback_chi_left_projected_roundtrip v s S X t G
  else pullback_chi_base_roundtrip v s S X t G true.
Local Definition source total := thenm (gen (cone total) 0) V (object total) (gen (cone total) 1) (prefix total).
Local Definition target total := gen (cone total) 2.
Local Definition at_return total x := thenm W (gen (cone total) 0) (object total)
  (thenm W W (gen (cone total) 0) roundtrip (leg total)) x.

Definition pullback_chi_left_roundtrip_arrow_readback total :=
  Readout.prefixed_left_cone_arrow_comparison v s (object total) V (prefix total) W W roundtrip
    h (z_leg total) (arrow total) h (z_leg total) (arrow total) (projected_return total).
Definition pullback_chi_left_roundtrip_arrow_readback_type total :=
  eqT (arrv v s W (object total) (at_return total (source total)) (at_return total (target total)))
    (Readout.prefixed_left_cone_arrow v s (object total) V (prefix total) W W roundtrip h (z_leg total) (arrow total))
    (Readout.compared_left_cone_arrow v s (object total) V (prefix total) W W roundtrip
      h (z_leg total) (arrow total) h (z_leg total) (arrow total) (projected_return total)).

Theorem pullback_chi_left_roundtrip_arrow_readback_typed Σ Γ total :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ S star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ t (mapT S X)) ->
  Forall (derivable Σ) (families_ok Γ [Fibration X v s G]) ->
  derivable Σ (j_tm Γ (pullback_chi_left_roundtrip_arrow_readback total)
    (pullback_chi_left_roundtrip_arrow_readback_type total)).
Proof.
  intros registry St Xt tt family.
  destruct (pullback_chi_left_projection_frame_typed v s S X t G Σ Γ registry St Xt tt family)
    as (Ut & Et & Vt & atype & aEt & _).
  destruct (Base.pulled_frame_typed v s S X t G Σ Γ registry St Xt tt family) as (_ & qt & _).
  pose proof (thenm_typed Σ Γ V U S a q Vt Ut St atype qt) as aSt.
  pose proof (pulled_chi_forward_typed Σ Γ v s S X t G registry St Xt tt family) as fwd_t.
  pose proof (pullback_chi_inverse_typed v s S X t G Σ Γ registry St Xt tt family) as inv_t.
  destruct (Logic.proj1 (maps_formation_iff Σ Γ [W] (gen R 0))
    (Logic.proj2 (term_presupposition _ _ _ _ registry fwd_t))) as (_ & Rt & Ws).
  pose proof (Forall_inv Ws) as Wt.
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Rt Wt fwd_t inv_t) as roundtrip_t.
  assert (object_t : derivable Σ (j_tm Γ (object total) star)) by (destruct total; assumption).
  assert (prefix_t : derivable Σ (j_tm Γ (prefix total) (mapT V (object total)))) by (destruct total; assumption).
  assert (return_t : derivable Σ (j_tm Γ (projected_return total)
    (eqm W (gen (cone total) 0) (thenm W W (gen (cone total) 0) roundtrip (leg total)) (leg total)))).
  { destruct total.
    - exact (pullback_chi_left_projected_roundtrip_typed v s S X t G Σ Γ registry St Xt tt family).
    - exact (pullback_chi_base_roundtrip_typed v s S X t G Σ Γ true registry St Xt tt family). }
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry return_t)) as return_type.
  apply typed_cell_endpoints in return_type as [_ leg_t].
  assert (lift_shape : leg total = lft (cone total) [arrow total;z_leg total;h;W] 0)
    by (destruct total; reflexivity).
  rewrite lift_shape in leg_t, return_t.
  apply term_derivation_iff in leg_t as (premises & rule & proofs).
  destruct (lift_rule_inputs _ _ _ _ _ _ _ rule proofs) as (_ & _ & _ & args).
  destruct (read_left_cone Σ Γ v s (object total) V (prefix total) W h (z_leg total) (arrow total) args)
    as (_ & ht & zt & arrow_t).
  pose proof (Readout.prefixed_left_cone_arrow_comparison_typed v s (object total) V (prefix total) W W roundtrip
    h (z_leg total) (arrow total) h (z_leg total) (arrow total) (projected_return total) Σ Γ
    registry object_t Vt prefix_t Wt Wt roundtrip_t ht zt arrow_t ht zt arrow_t return_t) as compared.
  unfold pullback_chi_left_roundtrip_arrow_readback_type, at_return. rewrite lift_shape.
  exact compared.
Qed.
Local Definition projection (total : bool) := if total then Left.e S X t G else q.
Local Definition start := thenm W V U h a.

Local Lemma roundtrip_post_interchange_typed Σ Γ total :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ S star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ t (mapT S X)) ->
  Forall (derivable Σ) (families_ok Γ [Fibration X v s G]) ->
  derivable Σ (j_tm Γ (lift_arrow_whiskering_interchange v s W W U (object total)
    roundtrip start z w (projection total))
    (lift_arrow_whiskering_interchange_type v s W W U (object total)
      roundtrip start z w (projection total))).
Proof.
  intros registry St Xt tt family.
  destruct (pullback_chi_left_projection_frame_typed v s S X t G Σ Γ registry St Xt tt family)
    as (Ut & Et & Vt & atype & _ & et & _).
  destruct (Base.pulled_frame_typed v s S X t G Σ Γ registry St Xt tt family) as (_ & qt & _).
  destruct (lax_comma_generators_typed Σ Γ v s V U a registry Vt Ut atype)
    as (Wt & ht & zt & wt).
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Vt Ut ht atype) as start_t.
  pose proof (pulled_chi_forward_typed Σ Γ v s S X t G registry St Xt tt family) as ft.
  pose proof (pullback_chi_inverse_typed v s S X t G Σ Γ registry St Xt tt family) as gt.
  destruct (Logic.proj1 (maps_formation_iff Σ Γ [W] (gen R 0))
    (Logic.proj2 (term_presupposition _ _ _ _ registry ft))) as (_ & Rt & _).
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Rt Wt ft gt) as roundtrip_t.
  destruct total.
  - exact (lift_arrow_whiskering_interchange_typed Σ Γ v s W W U E roundtrip start z w
      (projection true) Wt Wt Ut Et roundtrip_t start_t zt wt et).
  - exact (lift_arrow_whiskering_interchange_typed Σ Γ v s W W U S roundtrip start z w
      (projection false) Wt Wt Ut St roundtrip_t start_t zt wt qt).
Qed.
End Readback.
