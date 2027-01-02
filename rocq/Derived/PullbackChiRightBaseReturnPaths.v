(* Endpoint pasting at the actual right cone's directed base field. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import SelfPullSupportingCoherences ContractionReflexivityTyping CylinderEvaluationPostcomposition
  Presupposition ProductProjectionTyping ResidualFormation ResultTypeFormation UnaryArrowTransport UnaryMapEquations.
From CaTTExp.Derived Require Import ChiRightCoordinatePostcomposition PullbackChiBaseSquareCoordinates
  PullbackChiBaseSquares PullbackChiRightBaseArrowEndpoints PullbackChiRightRoundtripBaseArrow
  PullbackChiRoundtripCoordinates RightBaseArrowEndpointPasting.

Module Base := PullbackChiBaseSquares.
Module Square := PullbackChiBaseSquareCoordinates.
Module Arrow := PullbackChiRightRoundtripBaseArrow.
Module Endpoints := PullbackChiRightBaseArrowEndpoints.
Module Pasting := RightBaseArrowEndpointPasting.

Local Opaque thenm postc pre pull_sg glue.
Section Paths.
Context (v : sign) (s : side) (S X t : tm) (G : list tm).
Local Definition U := Base.U S X t G.
Local Definition V := Base.V v s S X t G.
Local Definition q := Base.q S X t G.
Local Definition a := Base.f v s S X t G.
Local Definition aq := Base.fq v s S X t G.
Local Definition W := Arrow.W v s S X t G.
Local Definition h := Arrow.h v s S X t G.
Local Definition z := Arrow.z v s S X t G.
Local Definition zS := Arrow.zS v s S X t G.
Local Definition B := gen (Arrow.B v s S X t G) 0.
Local Definition composite := Arrow.composite v s S X t G.
Local Definition leg := Arrow.leg v s S X t G.
Local Definition pc := Square.p v s S X t G true.
Local Definition pt := Square.p v s S X t G false.
Local Definition comma_beta := Square.beta_R v s S X t G true.
Local Definition total_beta := Square.beta_R v s S X t G false.
Local Definition comma_return := pullback_chi_roundtrip_coordinate v s S X t G false true.
Local Definition total_return := pullback_chi_roundtrip_coordinate v s S X t G false false.
Local Definition flat_source := Arrow.at_return v s S X t G (Arrow.source v s S X t G).
Local Definition flat_target := Arrow.at_return v s S X t G (Arrow.target v s S X t G).
Local Definition old_source := thenm W U S (thenm W V U h a) q.
Local Definition wide_source := thenm W V S h aq.
Local Definition under_source := thenm W W S composite old_source.
Local Definition under_target := thenm W W S composite zS.
Local Definition source_shift := Pasting.reassociate V U S a q W h.
Local Definition target_shift := reflT (mapT W S) zS.
Local Definition initial_source :=
  Pasting.before W W B V U S composite leg pc a q h comma_beta.
Local Definition initial_target :=
  Pasting.Target.before W W B S composite leg pt zS total_beta.
Local Definition raw_source := Endpoints.raw_source v s S X t G.
Local Definition raw_target := Endpoints.raw_target v s S X t G.
Local Definition source_normalized := pullback_chi_right_base_arrow_source_path v s S X t G.
Local Definition target_normalized := pullback_chi_right_base_arrow_target_path v s S X t G.

Definition pullback_chi_right_base_source_return_path :=
  base_arrow_source_return_path W W V U S composite a q h h comma_return.
Definition pullback_chi_right_base_target_return_path :=
  post_chi_coordinate W W U S composite z q z total_return.

Local Definition full_source := cylinder_endpoint_chain W S flat_source wide_source old_source raw_source source_shift.
Local Definition full_target := cylinder_endpoint_chain W S flat_target zS zS raw_target target_shift.
Local Definition under_source_route := cylinder_endpoint_chain W S flat_source under_source old_source
  initial_source pullback_chi_right_base_source_return_path.
Local Definition under_target_route := cylinder_endpoint_chain W S flat_target under_target zS
  initial_target pullback_chi_right_base_target_return_path.

Definition pullback_chi_right_base_source_return :=
  Pasting.Replace.replace_endpoint_prefix W S flat_source wide_source old_source under_source_route raw_source
    source_normalized source_shift (pullback_chi_right_base_arrow_source_endpoint v s S X t G)
    (base_arrow_source_pasting W W B V U S composite leg pc a q h h comma_beta comma_return).
Definition pullback_chi_right_base_target_return :=
  Pasting.Replace.replace_endpoint_prefix W S flat_target zS zS under_target_route raw_target
    target_normalized target_shift (PullbackChiBaseRoundtripTotal.pullback_chi_base_roundtrip_total v s S X t G false)
    (Pasting.Target.base_arrow_target_pasting W W B S composite leg pt zS zS total_beta pullback_chi_right_base_target_return_path).

Definition pullback_chi_right_base_source_return_type := eqq W S flat_source old_source under_source_route full_source.
Definition pullback_chi_right_base_target_return_type := eqq W S flat_target zS under_target_route full_target.

Theorem pullback_chi_right_base_source_return_typed Σ Γ :
  definitions_ok Σ -> derivable Σ (j_tm Γ S star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ t (mapT S X)) ->
  Forall (derivable Σ) (families_ok Γ [Fibration X v s G]) ->
  derivable Σ (j_tm Γ pullback_chi_right_base_source_return pullback_chi_right_base_source_return_type).
Proof.
  intros registry St Xt tt family.
  destruct (base_square_coordinate_inputs v s S X t G false true Σ Γ registry St Xt tt family)
    as (Wt & Jt & Bt & Vt & invt & pct & _ & _ & legt & ht & _ & _ & _ & betac_t & _).
  destruct (base_square_coordinate_inputs v s S X t G true true Σ Γ registry St Xt tt family)
    as (_ & _ & _ & _ & fwdt & _).
  destruct (Base.pulled_frame_typed v s S X t G Σ Γ registry St Xt tt family) as (Ut & qt & _ & _ & atype & _).
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Jt Wt invt fwdt) as composite_t.
  pose proof (pullback_chi_roundtrip_coordinate_typed v s S X t G Σ Γ false true registry St Xt tt family) as comma_t.
  pose proof (base_arrow_source_pasting_typed Σ Γ W W B V U S composite leg pc a q h h comma_beta comma_return
    Wt Wt Bt Vt Ut St composite_t legt pct atype qt ht ht betac_t comma_t) as pasted.
  pose proof (PullbackChiRightBaseArrowEndpoints.pullback_chi_right_base_arrow_source_endpoint_typed
    v s S X t G Σ Γ registry St Xt tt family) as compared.
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Vt Ut ht atype) as ha.
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Ut St ha qt) as old_source_t.
  pose proof (thenm_typed _ _ _ _ _ _ _ Vt Ut St atype qt) as aqt.
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Vt St ht aqt) as wide_source_t.
  pose proof (assoc3_typed Σ Γ W V U S h a q Wt Vt Ut St ht atype qt) as assoc_t.
  pose proof (reverse_map_equality_typed Σ Γ W S old_source wide_source _ Wt St old_source_t wide_source_t assoc_t)
    as shift_t.
  exact (Pasting.Replace.replace_endpoint_prefix_typed W S flat_source wide_source old_source under_source_route
    raw_source source_normalized source_shift _ _ Σ Γ registry Wt St compared shift_t pasted).
Qed.

Theorem pullback_chi_right_base_target_return_typed Σ Γ :
  definitions_ok Σ -> derivable Σ (j_tm Γ S star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ t (mapT S X)) ->
  Forall (derivable Σ) (families_ok Γ [Fibration X v s G]) ->
  derivable Σ (j_tm Γ pullback_chi_right_base_target_return pullback_chi_right_base_target_return_type).
Proof.
  intros registry St Xt tt family.
  destruct (base_square_coordinate_inputs v s S X t G false false Σ Γ registry St Xt tt family)
    as (Wt & Jt & Bt & _ & invt & ptt & _ & _ & legt & zSt & _ & _ & _ & betat_t & _).
  destruct (base_square_coordinate_inputs v s S X t G true false Σ Γ registry St Xt tt family)
    as (_ & _ & _ & _ & fwdt & _).
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Jt Wt invt fwdt) as composite_t.
  pose proof (pullback_chi_right_base_arrow_target_endpoint_typed v s S X t G Σ Γ registry St Xt tt family) as compared.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry compared)) as comparison_t.
  destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ comparison_t) as (_ & _ & route_t & _).
  destruct (ChiPostMapTriple.triple_inputs Σ Γ false W S _ _ _ _ _ _ _ route_t)
    as (_ & _ & _ & _ & _ & _ & final_t).
  pose proof (Pasting.Target.base_arrow_target_pasting_typed Σ Γ W W B S composite leg pt zS zS total_beta
    pullback_chi_right_base_target_return_path Wt Wt Bt St composite_t legt ptt zSt zSt betat_t final_t) as pasted.
  pose proof (unary_map_refl_typed Σ Γ W S zS Wt St zSt) as shift_t.
  exact (Pasting.Replace.replace_endpoint_prefix_typed W S flat_target zS zS under_target_route
    raw_target target_normalized target_shift _ _ Σ Γ registry Wt St compared shift_t pasted).
Qed.
End Paths.
