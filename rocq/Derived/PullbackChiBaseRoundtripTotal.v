(* Replace the base roundtrip's total edge by the posted actual coordinate β. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ContractionReflexivityTyping Presupposition PullbackConeComparison
  ResidualFormation ResultTypeFormation UnaryArrowTransport.
From CaTTExp.Derived Require Import BaseRoundtripCoordinatePasting ChiCoordinateRouteCongruence
  ChiRightCoordinatePostcomposition PullbackChiBaseRoundtripCoordinates PullbackChiBaseSquareCoordinates
  PullbackChiBaseSquares PullbackChiRoundtripCoordinates RoundtripCoordinatePosting.

Module Return := PullbackChiBaseRoundtripCoordinates.
Module Square := PullbackChiBaseSquareCoordinates.
Module Base := PullbackChiBaseSquares.
Module Coords := PullbackChiRoundtripCoordinates.

Local Opaque thenm postc pre pull_sg glue.
Section Total.
Context (v : sign) (s : side) (S X t : tm) (G : list tm).
Context (forward : bool).
Local Definition W := Return.W v s S X t G forward.
Local Definition J := Return.J v s S X t G forward.
Local Definition B := gen (Base.B v s S X t G) 0.
Local Definition U := Base.U S X t G.
Local Definition q := Base.q S X t G.
Local Definition p := Square.p v s S X t G false.
Local Definition inv := Return.inv v s S X t G forward.
Local Definition fwd := Return.fwd v s S X t G forward.
Local Definition right := Return.right v s S X t G forward.
Local Definition left := Return.left v s S X t G forward.
Local Definition z := Return.z v s S X t G forward false.
Local Definition y := Return.y v s S X t G forward false.
Local Definition zr := Return.zr v s S X t G forward false.
Local Definition ib := Return.ib v s S X t G forward.
Local Definition fb := Return.fb v s S X t G forward.
Local Definition ic := Return.ic v s S X t G forward false.
Local Definition fc := Return.fc v s S X t G forward false.
Local Definition composite := thenm W J W inv fwd.
Local Definition coord (left : bool) := if left then Base.zl v s S X t G else Base.zr v s S X t G.
Local Definition edge (left : bool) :=
  if left then Coords.forward_coordinate v s S X t G false else Coords.inverse_coordinate v s S X t G false.
Local Definition coord_R := coord forward.
Local Definition coord_L := coord (negb forward).
Local Definition start := thenm W B S (thenm W W B composite right) p.
Local Definition nested := thenm W W S composite (thenm W B S right p).
Local Definition declared := thenm W W S composite z.
Local Definition assoc := assoc3 W W B S composite right p.
Local Definition whisk := wh W W S composite (thenm W B S right p) z zr.
Local Definition raw := BaseRoundtripCoordinatePasting.readback W J W S inv fwd z y z ic fc.
Local Definition posted := post_chi_coordinate W W U S composite coord_R q coord_R
  (pullback_chi_roundtrip_coordinate v s S X t G forward false).
Local Definition posting := roundtrip_coordinate_posting W J W U S inv fwd coord_R coord_L coord_R q
  (edge forward) (edge (negb forward)).
Local Definition projected := BaseRoundtripCoordinatePasting.via_base W J W B S inv fwd right left right p z ib fb zr.
Local Definition raw_route := ChiLeftInverse.chain_three_maps W S start nested declared z assoc whisk raw.
Definition pullback_chi_base_roundtrip_total_route :=
  ChiLeftInverse.chain_three_maps W S start nested declared z assoc whisk posted.
Local Definition adjust := chi_coordinate_route_congruence W S start nested declared z assoc whisk raw posted posting.
Definition pullback_chi_base_roundtrip_total :=
  PullbackConeComparison.square_chain W S start z projected raw_route pullback_chi_base_roundtrip_total_route
    (pullback_chi_base_roundtrip_coordinate v s S X t G forward false) adjust.
Definition pullback_chi_base_roundtrip_total_type :=
  eqq W S start z projected pullback_chi_base_roundtrip_total_route.

Theorem pullback_chi_base_roundtrip_total_typed Σ Γ :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ S star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ t (mapT S X)) ->
  Forall (derivable Σ) (families_ok Γ [Fibration X v s G]) ->
  derivable Σ (j_tm Γ pullback_chi_base_roundtrip_total pullback_chi_base_roundtrip_total_type).
Proof.
  intros registry St Xt tt family.
  destruct (base_square_coordinate_inputs v s S X t G forward false Σ Γ registry St Xt tt family)
    as (Wt & Jt & Bt & _ & invt & _ & _).
  destruct (base_square_coordinate_inputs v s S X t G (negb forward) false Σ Γ registry St Xt tt family)
    as (_ & _ & _ & _ & fwdt & _).
  destruct (Base.pulled_frame_typed v s S X t G Σ Γ registry St Xt tt family)
    as (Ut & qt & _).
  destruct (pullback_chi_coordinate_betas_typed v s S X t G Σ Γ false registry St Xt tt family)
    as [fct ict].
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry fct)) as fctype.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry ict)) as ictype.
  apply typed_cell_endpoints in fctype as [_ coord_Lt].
  apply typed_cell_endpoints in ictype as [_ coord_Rt].
  assert (posted_t : derivable Σ (j_tm Γ posting
    (roundtrip_coordinate_posting_type W J W U S inv fwd coord_R coord_L coord_R q (edge forward) (edge (negb forward))))).
  { unfold posting, W, J, inv, fwd, coord_R, coord_L, coord, edge in *.
    destruct forward.
    - exact (roundtrip_coordinate_posting_typed Σ Γ _ _ _ U S _ _ _ _ _ q _ _
        Wt Jt Wt Ut St invt fwdt coord_Lt coord_Rt coord_Lt qt fct ict).
    - exact (roundtrip_coordinate_posting_typed Σ Γ _ _ _ U S _ _ _ _ _ q _ _
        Wt Jt Wt Ut St invt fwdt coord_Rt coord_Lt coord_Rt qt ict fct). }
  assert (posting_shape : roundtrip_coordinate_posting_type W J W U S inv fwd coord_R coord_L coord_R q
      (edge forward) (edge (negb forward)) = eqq W S declared z raw posted).
  { cbv beta iota zeta delta [W J inv fwd coord_R coord_L coord edge declared z raw posted y ic fc composite
      Return.W Return.J Return.inv Return.fwd Return.z Return.y Return.ic Return.fc].
    destruct forward; reflexivity. }
  rewrite posting_shape in posted_t.
  pose proof (pullback_chi_base_roundtrip_coordinate_typed v s S X t G forward false Σ Γ registry St Xt tt family) as cmp.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry cmp)) as cmp_t.
  destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ cmp_t) as (route_type & projected_t & raw_t & _).
  apply typed_cell_endpoints in route_type as [start_t zt].
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry posted_t)) as posting_t.
  destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ posting_t) as (_ & _ & beta_posted & _).
  pose proof (chi_coordinate_route_congruence_typed Σ Γ W S start nested declared z assoc whisk raw posted
    posting Wt St raw_t beta_posted posted_t) as adjusted.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry adjusted)) as adjust_t.
  destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ adjust_t) as (_ & _ & adjusted_t & _).
  exact (PullbackConeComparison.square_chain_typed Σ Γ W S start z projected raw_route pullback_chi_base_roundtrip_total_route
    (pullback_chi_base_roundtrip_coordinate v s S X t G forward false) adjust Wt St start_t zt projected_t raw_t adjusted_t cmp adjusted).
Qed.
End Total.
