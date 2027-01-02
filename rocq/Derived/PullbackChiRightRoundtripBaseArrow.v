(* Read the right χ roundtrip on its base directed coordinate. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import LiftCarrierFormation Presupposition ProductProjectionTyping PullbackChiFrame
  ResidualFormation ResultTypeFormation TermFormation.
From CaTTExp.Derived Require Import ChiForwardNaturality ChiRightBaseCoordinate LeftConeArrowAtMap
  PullbackChiBaseSquares PullbackChiInverse PullbackChiLeftProjection.
Import ListNotations.
Module Frame := PullbackChiFrame.
Module Base := PullbackChiBaseSquares.
Module Readout := PrefixedLeftConeArrow.

Local Opaque thenm postc pre glue pull_sg Rsg Lsg.
Section Readback.
Context (v : sign) (s : side) (S X t : tm) (G : list tm).
Local Definition U := Frame.U S X t G.
Local Definition V := Frame.V v s S X t G.
Local Definition q := Frame.q S X t G.
Local Definition a := Frame.target v s S X t G.
Local Definition aq := Base.fq v s S X t G.
Local Definition L := pulled_chi_left v s S X t G.
Local Definition R := pulled_chi_right v s S X t G.
Local Definition W := gen R 0.
Local Definition h := gen R 1.
Local Definition z := gen R 2.
Local Definition k := gen R 4.
Local Definition zS := thenm W U S z q.
Local Definition arrow := right_base_arrow v s U S q V a W h z k.
Local Definition B := Lsg v s V S aq.
Local Definition g := pullback_chi_inverse v s S X t G.
Local Definition f := pulled_chi_forward v s S X t G.
Local Definition composite := thenm W (gen L 0) W g f.
Local Definition leg := Base.right_readback v s S X t G.
Local Definition beta := pullback_chi_base_roundtrip v s S X t G false.
Local Definition source := thenm (gen B 0) V S (gen B 1) aq.
Local Definition target := gen B 2.
Local Definition at_return x := thenm W (gen B 0) S (thenm W W (gen B 0) composite leg) x.

Definition pullback_chi_right_roundtrip_base_arrow :=
  Readout.prefixed_left_cone_arrow_comparison v s S V aq W W composite
    h zS arrow h zS arrow beta.
Definition pullback_chi_right_roundtrip_base_arrow_type :=
  eqT (arrv v s W S (at_return source) (at_return target))
    (Readout.prefixed_left_cone_arrow v s S V aq W W composite h zS arrow)
    (Readout.compared_left_cone_arrow v s S V aq W W composite h zS arrow h zS arrow beta).

Theorem pullback_chi_right_roundtrip_base_arrow_typed Σ Γ :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ S star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ t (mapT S X)) ->
  Forall (derivable Σ) (families_ok Γ [Fibration X v s G]) ->
  derivable Σ (j_tm Γ pullback_chi_right_roundtrip_base_arrow pullback_chi_right_roundtrip_base_arrow_type).
Proof.
  intros registry St Xt tt family.
  destruct (Base.pulled_frame_typed v s S X t G Σ Γ registry St Xt tt family)
    as (Ut & qt & Vt & _ & atype & _).
  pose proof (thenm_typed Σ Γ V U S a q Vt Ut St atype qt) as aSt.
  pose proof (pulled_chi_forward_typed Σ Γ v s S X t G registry St Xt tt family) as ft.
  pose proof (pullback_chi_inverse_typed v s S X t G Σ Γ registry St Xt tt family) as gt.
  destruct (Logic.proj1 (maps_formation_iff Σ Γ [gen L 0] W)
    (Logic.proj2 (term_presupposition _ _ _ _ registry ft))) as (_ & Wt & Ls).
  pose proof (Forall_inv Ls) as Lt.
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Lt Wt gt ft) as composite_t.
  pose proof (pullback_chi_base_roundtrip_typed v s S X t G Σ Γ false registry St Xt tt family) as beta_t.
  change (derivable Σ (j_tm Γ beta (eqm W (gen B 0) (thenm W W (gen B 0) composite leg) leg))) in beta_t.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry beta_t)) as beta_type.
  apply typed_cell_endpoints in beta_type as [_ leg_t].
  assert (lift_shape : leg = lft B [arrow; zS; h; W] 0) by reflexivity.
  rewrite lift_shape in leg_t, beta_t.
  apply term_derivation_iff in leg_t as (premises & rule & proofs).
  destruct (lift_rule_inputs _ _ _ _ _ _ _ rule proofs) as (_ & _ & _ & args).
  destruct (read_left_cone Σ Γ v s S V aq W h zS arrow args) as (_ & ht & zt & arrow_t).
  pose proof (Readout.prefixed_left_cone_arrow_comparison_typed v s S V aq W W composite
    h zS arrow h zS arrow beta Σ Γ registry St Vt aSt Wt Wt composite_t ht zt arrow_t ht zt arrow_t beta_t) as compared.
  unfold pullback_chi_right_roundtrip_base_arrow_type, at_return. rewrite lift_shape.
  exact compared.
Qed.
End Readback.
