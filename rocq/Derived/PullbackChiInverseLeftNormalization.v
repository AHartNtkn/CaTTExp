(* Normalize the left base arrow as the posting of the actual total arrow. *)
From Stdlib Require Import Lia.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import PullbackChiFrame ChiInverseLeftArrowRegrouping FamilyPullbackCommaTyping
  FibrationPremiseTyping FibrationUnaryWhiskering LiftCarrierFormation Presupposition ProductProjectionTyping
  PullbackLiftTotalArrow ResidualFormation ResultTypeFormation SelfPullSupportingCoherences TermFormation UnaryArrowTransport UnaryMapEquations.
From CaTTExp.Derived Require Import ChiForwardNaturality ChiLeftArrowReadout ChiRightBaseCoordinate ChiSourceChange FamilyChiLeftRestriction
  FamilyChiTriangleArrows FibrationCommaTyping LeftConeArrowAtMap PullbackChiInverseBaseTriangle
  PullbackChiInverseTotal PullbackChiRightProjection.
Import PrefixedLeftConeArrow ListNotations.

Local Opaque cone_beta Lsg pre_lift_cell post_lift_cell reflT thenm PullbackLiftTotalArrow.move_lift_leg postc glue assoc3 reverse_map_equality.

Section LeftNormalization.
Context (v : sign) (s : side) (S X t : tm) (G : list tm).
Local Definition E := part_of G 0.
Local Definition p := part_of G 1.
Local Definition V := PullbackChiRightProjection.V v s S X t G.
Local Definition W := PullbackChiRightProjection.W v s S X t G.
Local Definition aE := PullbackChiRightProjection.aE v s S X t G.
Local Definition J_sig := pulled_chi_restricted_left v s S X t G.
Local Definition J := gen J_sig 0.
Local Definition f := gen J_sig 1.
Local Definition b := gen J_sig 2.
Local Definition z := gen J_sig 3.
Local Definition a := thenm J V E f aE.
Local Definition inv := pullback_chi_inverse_total v s S X t G.
Local Definition u := thenm V E X aE p.
Local Definition A := thenm J V X f u.
Local Definition C := thenm J E X b p.
Local Definition l := reverse_map_equality J X (thenm J E X a p) A (assoc3 J V E X f aE p).
Local Definition r := reflT (mapT J X) C.
Local Definition left_a := PullbackChiInverseBaseTriangle.left_a v s S X t G.
Local Definition B_sig := Lsg v s V X u.
Local Definition B := gen B_sig 0.
Local Definition pull_left := lft B_sig [left_a;C;f;J] 0.
Local Definition P0 := thenm B V X (gen B_sig 1) u.
Local Definition Q0 := gen B_sig 2.
Local Definition P := thenm J B X pull_left P0.
Local Definition Q := thenm J B X pull_left Q0.
Local Definition path_a := left_lift_arrow_source_path v s X V u J f C left_a.
Local Definition path_b := cone_beta B_sig [left_a;C;f;J] 2.
Local Definition left_prefixed := thenm W J B inv pull_left.
Local Definition D := thenm W B X left_prefixed P0.
Local Definition F := thenm W B X left_prefixed Q0.
Local Definition j := assoc3 W J B X inv pull_left P0.
Local Definition k := assoc3 W J B X inv pull_left Q0.

Definition pullback_chi_inverse_left_normalization :=
  chi_inverse_left_arrow_regrouping v s W J E X inv p a b A C P Q D F l r path_a path_b j k z.

Definition pullback_chi_inverse_left_shared_arrow :=
  chi_inverse_left_arrow_after v s W J E X inv p a b A C P Q D F l r path_a path_b j k z.

Definition pullback_chi_inverse_left_normalization_type :=
  eqT (arrv v s W X D F) (prefixed_left_cone_arrow v s X V u J W inv f C left_a)
    pullback_chi_inverse_left_shared_arrow.

Local Lemma normalization_shape :
  chi_inverse_left_arrow_regrouping_type v s W J E X inv p a b A C P Q D F l r path_a path_b j k z =
  pullback_chi_inverse_left_normalization_type.
Proof.
  unfold chi_inverse_left_arrow_regrouping_type, chi_inverse_left_arrow_before,
    pullback_chi_inverse_left_normalization_type, pullback_chi_inverse_left_shared_arrow, prefixed_left_cone_arrow,
    ChiTriangleArrowPasting.chi_triangle_reassociated_arrow,
    left_a, PullbackChiInverseBaseTriangle.left_a, right_base_arrow.
  reflexivity.
Qed.
Theorem pullback_chi_inverse_left_normalization_typed Σ Γ :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ S star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ t (mapT S X)) ->
  Forall (derivable Σ) (families_ok Γ [Fibration X v s G]) ->
  derivable Σ (j_tm Γ pullback_chi_inverse_left_normalization pullback_chi_inverse_left_normalization_type) /\
  derivable Σ (j_tm Γ path_b (eqm J X Q C)) /\
  derivable Σ (j_tm Γ k (eqm W X F (thenm W J X inv Q))) /\
  derivable Σ (j_tm Γ pull_left (mapT J B)).
Proof.
  intros checked St Xt tt family.
  pose proof (fun i => fibration_part_typed Σ Γ X v s G i family) as field.
  pose proof (field 0 ltac:(cbv; lia)) as Et.
  pose proof (field 1 ltac:(cbv; lia)) as pt.
  pose proof (field 2 ltac:(cbv; lia)) as atype.
  destruct (family_pullback_comma_typed Σ Γ v s E S X p t checked Et St Xt pt tt)
    as (Vt & Tt & _ & _ & h0t & _ & _).
  pose proof (thenm_typed _ _ _ _ _ _ _ Vt Tt Et h0t atype) as aEt.
  pose proof (thenm_typed _ _ _ _ _ _ _ Vt Et Xt aEt pt) as ut.
  destruct (lax_comma_generators_typed Σ Γ v s V E aE checked Vt Et aEt) as (Jt & ft & bt & zt).
  pose proof (thenm_typed _ _ _ _ _ _ _ Jt Vt Et ft aEt) as a_t.
  pose proof (thenm_typed _ _ _ _ _ _ _ Jt Vt Xt ft ut) as At.
  pose proof (thenm_typed _ _ _ _ _ _ _ Jt Et Xt bt pt) as Ct.
  pose proof (thenm_typed _ _ _ _ _ _ _ Jt Et Xt a_t pt) as ap_t.
  pose proof (assoc3_typed _ _ _ _ _ _ _ _ _ Jt Vt Et Xt ft aEt pt) as al.
  pose proof (reverse_map_equality_typed _ _ _ _ _ _ _ Jt Xt ap_t At al) as lt.
  pose proof (unary_map_refl_typed _ _ _ _ _ Jt Xt Ct) as rt.
  pose proof (post_lift_cell_typed _ _ v s _ _ _ _ _ _ _ checked Jt Et Xt a_t bt zt pt) as raw.
  pose proof (PullbackLiftTotalArrow.move_lift_leg_typed _ _ v s _ _ _ _ _ _ _ _ _ Jt Xt ap_t Ct At Ct lt rt raw) as left_at.
  destruct (left_lift_arrow_paths_typed v s X V u J f C left_a Σ Γ checked Vt Xt ut Jt ft Ct left_at) as [path_at path_bt].
  pose proof (chi_into_left_typed Σ Γ v s X V u J f C left_a checked Xt Vt ut Jt ft Ct left_at) as left_t.
  destruct (lax_comma_generators_typed Σ Γ v s V X u checked Vt Xt ut) as (Bt & g1t & Qt0 & _).
  pose proof (thenm_typed _ _ _ _ _ _ _ Bt Vt Xt g1t ut) as Pt0.
  pose proof (thenm_typed _ _ _ _ _ _ _ Jt Bt Xt left_t Pt0) as Pt.
  pose proof (thenm_typed _ _ _ _ _ _ _ Jt Bt Xt left_t Qt0) as Qt.
  pose proof (pullback_chi_inverse_total_typed v s S X t G Σ Γ checked St Xt tt family) as inv_t.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked inv_t)) as inv_form.
  destruct (Logic.proj1 (maps_formation_iff Σ Γ [W] J) inv_form) as (_ & _ & Ws).
  pose proof (Forall_inv Ws) as Wt.
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Jt Bt inv_t left_t) as lp.
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Bt Xt lp Pt0) as Dt.
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Bt Xt lp Qt0) as Ft.
  pose proof (assoc3_typed _ _ _ _ _ _ _ _ _ Wt Jt Bt Xt inv_t left_t Pt0) as jt.
  pose proof (assoc3_typed _ _ _ _ _ _ _ _ _ Wt Jt Bt Xt inv_t left_t Qt0) as kt.
  split; [|exact (conj path_bt (conj kt left_t))].
  rewrite <- normalization_shape.
  exact (chi_inverse_left_arrow_regrouping_typed Σ Γ v s W J E X inv p a b A C P Q D F l r path_a path_b j k z
    Wt Jt Et Xt inv_t pt a_t bt At Ct Pt Qt Dt Ft lt rt path_at path_bt jt kt zt).
Qed.
End LeftNormalization.
