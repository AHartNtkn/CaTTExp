(* Normalize the two endpoint paths in the directed right base readback. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ContractionReflexivityTyping Presupposition ProductProjectionTyping ResidualFormation
  ResultTypeFormation.
From CaTTExp.Derived Require Import BaseRoundtripCoordinatePasting BaseSourceCoordinatePosting
  ChiLeftCoordinates ChiRightCoordinatePostcomposition LeftConeArrowAtMap
  PullbackChiBaseRoundtripCoordinates PullbackChiBaseRoundtripTotal PullbackChiBaseSquareCoordinates
  PullbackChiBaseSquares PullbackChiRightRoundtripBaseArrow PullbackChiRoundtripCoordinates.

Module Base := PullbackChiBaseSquares.
Module Square := PullbackChiBaseSquareCoordinates.
Module Arrow := PullbackChiRightRoundtripBaseArrow.
Module Return := PullbackChiBaseRoundtripCoordinates.

Local Opaque thenm postc pre pull_sg glue.
Section Endpoints.
Context (v : sign) (s : side) (S X t : tm) (G : list tm).
Local Definition V := Arrow.V v s S X t G.
Local Definition aq := Base.fq v s S X t G.
Local Definition W := Arrow.W v s S X t G.
Local Definition h := Arrow.h v s S X t G.
Local Definition zS := Arrow.zS v s S X t G.
Local Definition arrow := Arrow.arrow v s S X t G.
Local Definition B := gen (Arrow.B v s S X t G) 0.
Local Definition composite := Arrow.composite v s S X t G.
Local Definition leg := Arrow.leg v s S X t G.
Local Definition beta := Arrow.beta v s S X t G.
Local Definition pc := Square.p v s S X t G true.
Local Definition pt := Square.p v s S X t G false.
Local Definition base_map := thenm W W B composite leg.
Local Definition comma_beta := Square.beta_R v s S X t G true.
Local Definition comma_return :=
  BaseRoundtripCoordinatePasting.via_coord W (Base.Wl v s S X t G) W B V
    (Base.inv v s S X t G) (Base.chi v s S X t G) leg pc h (Base.hl v s S X t G) h
    (Square.ng v s S X t G false true) (Square.ng v s S X t G true true) comma_beta.
Local Definition raw_source :=
  LeftConeArrowAtMap.f_left v s S V aq W h zS arrow base_map beta.
Local Definition raw_target :=
  LeftConeArrowAtMap.f_right v s S V aq W h zS arrow base_map beta.

Definition pullback_chi_right_base_arrow_source_path := post_chi_coordinate W B V S base_map pc aq h comma_return.
Definition pullback_chi_right_base_arrow_target_path :=
  pullback_chi_base_roundtrip_total_route v s S X t G false.
Definition pullback_chi_right_base_arrow_source_endpoint :=
  base_source_coordinate_posting W B V S base_map leg pc aq h beta comma_beta comma_return
    (pullback_chi_base_roundtrip_coordinate v s S X t G false true).
Definition pullback_chi_right_base_arrow_source_endpoint_type :=
  eqq W S (Arrow.at_return v s S X t G (Arrow.source v s S X t G)) (thenm W V S h aq)
    raw_source pullback_chi_right_base_arrow_source_path.
Definition pullback_chi_right_base_arrow_target_endpoint_type :=
  eqq W S (Arrow.at_return v s S X t G (Arrow.target v s S X t G)) zS
    raw_target pullback_chi_right_base_arrow_target_path.

Theorem pullback_chi_right_base_arrow_source_endpoint_typed Σ Γ :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ S star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ t (mapT S X)) ->
  Forall (derivable Σ) (families_ok Γ [Fibration X v s G]) ->
  derivable Σ (j_tm Γ pullback_chi_right_base_arrow_source_endpoint
    pullback_chi_right_base_arrow_source_endpoint_type).
Proof.
  intros registry St Xt tt family.
  destruct (base_square_coordinate_inputs v s S X t G false true Σ Γ registry St Xt tt family)
    as (Wt & _ & Bt & Vt & _ & pct & _ & _ & legt & ht & _ & _ & _ & betac_t & _).
  destruct (Base.pulled_frame_typed v s S X t G Σ Γ registry St Xt tt family)
    as (Ut & qt & _ & _ & atype & _).
  pose proof (thenm_typed _ _ _ _ _ _ _ Vt Ut St atype qt) as aqt.
  pose proof (pullback_chi_base_roundtrip_typed v s S X t G Σ Γ false registry St Xt tt family) as beta_t.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry beta_t)) as beta_type.
  apply typed_cell_endpoints in beta_type as [base_t _].
  pose proof (pullback_chi_base_roundtrip_coordinate_typed v s S X t G false true Σ Γ registry St Xt tt family) as comparison.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry comparison)) as comparison_t.
  destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ comparison_t) as (_ & _ & route_t & _).
  exact (base_source_coordinate_posting_typed Σ Γ W B V S base_map leg pc aq h beta comma_beta comma_return
    _ Wt Bt Vt St base_t legt pct aqt ht beta_t betac_t route_t comparison).
Qed.

Theorem pullback_chi_right_base_arrow_target_endpoint_typed Σ Γ :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ S star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ t (mapT S X)) ->
  Forall (derivable Σ) (families_ok Γ [Fibration X v s G]) ->
  derivable Σ (j_tm Γ (pullback_chi_base_roundtrip_total v s S X t G false)
    pullback_chi_right_base_arrow_target_endpoint_type).
Proof.
  exact (pullback_chi_base_roundtrip_total_typed v s S X t G false Σ Γ).
Qed.
End Endpoints.
