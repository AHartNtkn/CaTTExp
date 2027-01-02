(* The left χ roundtrip retains its directed base field at the actual coordinate βs. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CanonicalCylinderEndpointCancellation ContractionReflexivityTyping DirectedArrowEquality DirectedArrowRebasePasting
  DirectedLiftTransportComposition FibrationUnaryWhiskering Presupposition ProductProjectionTyping
  PullbackLiftTotalArrow ResidualFormation RestrictedLiftProjection ResultTypeFormation
  SelfPullSupportingCoherences.
From CaTTExp.Derived Require Import ChiLeftArrowReadout ChiCoordinateRouteCongruence FibrationCommaTyping ChiCoordinateRouteCongruence LeftConeArrowAtMap PullbackChiBaseSquareCoordinates
  PullbackChiBaseSquares PullbackChiLeftBaseArrowEndpoints PullbackChiLeftBaseReturnPaths
  PullbackChiLeftRoundtripArrowReadback ChiLeftConeBaseProjection RightBaseArrowReturnTransport.
From CaTTExp.Facts Require Import CylinderEvaluationPostcomposition DirectedEndpointTransportLaws TransportFamilyValueTyping SelfPullCellCoherences PullbackConeComparison UnaryPathAlgebra UnaryWhiskPathCongruence.

Module Arrow := PullbackChiLeftRoundtripArrowReadback.
Module Endpoints := PullbackChiLeftBaseArrowEndpoints.
Module Base := PullbackChiBaseSquares.
Module Paths := PullbackChiLeftBaseReturnPaths.
Module Transport := RightBaseArrowReturnTransport.

Local Opaque thenm postc pre pull_sg glue PullbackLiftTotalArrow.move_lift_leg.
Section Return.
Context (v : sign) (s : side) (S X t : tm) (G : list tm).
Local Definition W := Arrow.W v s S X t G.
Local Definition V := Arrow.V v s S X t G.
Local Definition aq := Base.fq v s S X t G.
Local Definition U := Base.U S X t G.
Local Definition q := Base.q S X t G.
Local Definition a := Base.f v s S X t G.
Local Definition h := Arrow.h v s S X t G.
Local Definition zS := Endpoints.zS v s S X t G.
Local Definition k := Base.kl v s S X t G.
Local Definition arrow := Endpoints.arrow v s S X t G.
Local Definition B := Endpoints.B v s S X t G.
Local Definition composite := Endpoints.composite v s S X t G.
Local Definition leg := Endpoints.leg v s S X t G.
Local Definition beta := Endpoints.beta v s S X t G.
Local Definition base_map := thenm W W B composite leg.
Local Definition source := Arrow.source v s S X t G false.
Local Definition target := Arrow.target v s S X t G false.
Local Definition flat_source := Paths.flat_source v s S X t G.
Local Definition flat_target := Paths.flat_target v s S X t G.
Local Definition old_source := Paths.old_source v s S X t G.
Local Definition wide_source := Paths.wide_source v s S X t G.
Local Definition under_source := Paths.under_source v s S X t G.
Local Definition under_target := Paths.under_target v s S X t G.
Local Definition lift_source := thenm W B S leg source.
Local Definition lift_target := thenm W B S leg target.
Local Definition source_shift := ChiLeftConeBaseProjection.change_path W V U S h a q.
Local Definition source_shift_canonical := Paths.source_shift v s S X t G.
Local Definition target_shift := Paths.target_shift v s S X t G.
Local Definition lift_l := left_lift_arrow_source_path v s S V aq W h zS arrow.
Local Definition lift_r := Paths.total_beta v s S X t G.
Local Definition flat_l := assoc3 W W B S composite leg source.
Local Definition flat_r := assoc3 W W B S composite leg target.
Local Definition initial_source := Paths.initial_source v s S X t G.
Local Definition initial_target := Paths.initial_target v s S X t G.
Local Definition raw_source := Paths.raw_source v s S X t G.
Local Definition raw_target := Paths.raw_target v s S X t G.
Local Definition full_source_canonical := Paths.full_source v s S X t G.
Local Definition full_source := cylinder_endpoint_chain W S flat_source wide_source old_source raw_source source_shift.
Local Definition source_shift_compare := ChiLeftConeBaseProjection.source_return W V U S h a q.
Local Definition full_source_compare :=
  unary_path_tail_congruence W S flat_source wide_source old_source raw_source source_shift source_shift_canonical source_shift_compare.
Local Definition source_return_path :=
  PullbackConeComparison.square_chain W S flat_source old_source (Paths.under_source_route v s S X t G)
    full_source_canonical full_source (pullback_chi_left_base_source_return v s S X t G)
    (unary_path_comparison_reverse W S flat_source old_source full_source full_source_canonical full_source_compare).
Local Definition full_target := Paths.full_target v s S X t G.
Local Definition actual_source := pullback_chi_left_base_source_return_path v s S X t G.
Local Definition actual_target := pullback_chi_left_base_target_return_path v s S X t G.
Local Definition moved := PullbackLiftTotalArrow.move_lift_leg v s W S.
Local Definition prefixed := PrefixedLeftConeArrow.prefixed_left_cone_arrow v s S V aq W W composite h zS arrow.
Local Definition compared := PrefixedLeftConeArrow.compared_left_cone_arrow v s S V aq W W composite h zS arrow h zS arrow beta.
Local Definition raw := pre_lift_cell v s W W S composite old_source zS k.
Local Definition prefixed_moved := moved under_source under_target flat_source flat_target initial_source initial_target raw.
Local Definition initial_source_actual :=
  Transport.start W W S composite old_source wide_source lift_source flat_source source_shift lift_l flat_l.
Local Definition prefixed_moved_actual := moved under_source under_target flat_source flat_target initial_source_actual initial_target raw.
Local Definition initial_source_compare :=
  chi_coordinate_route_congruence W S flat_source (thenm W W S composite lift_source)
    (thenm W W S composite wide_source) under_source flat_l
    (wh W W S composite lift_source wide_source lift_l)
    (wh W W S composite wide_source old_source source_shift)
    (wh W W S composite wide_source old_source source_shift_canonical)
    (unary_pre_path_congruence W W S wide_source old_source composite source_shift source_shift_canonical source_shift_compare).
Local Definition normalize_prefix :=
  directed_endpoint_transport_congruence v s W S under_source under_target flat_source flat_target
    initial_source_actual initial_target initial_source initial_target raw raw initial_source_compare
    (reflT (eqm W S flat_target under_target) initial_target) (reflT (arrv v s W S under_source under_target) raw).

Local Definition returned_moved := moved old_source zS flat_source flat_target full_source full_target k.
Local Definition prefixed_eq :=
  Transport.prefixed_three_moves v s W W S composite old_source zS wide_source zS lift_source lift_target
    flat_source flat_target source_shift target_shift lift_l lift_r flat_l flat_r k.
Local Definition compare_eq := pullback_chi_left_roundtrip_arrow_readback v s S X t G false.
Local Definition returned_eq :=
  lift_endpoint_transport_composition v s W S old_source zS wide_source zS flat_source flat_target k
    source_shift target_shift raw_source raw_target.
Local Definition chain := directed_arrow_equality_chain v s W S flat_source flat_target.
Local Definition from_prefixed :=
  chain prefixed_moved prefixed_moved_actual prefixed
    (directed_arrow_equality_reverse v s W S flat_source flat_target prefixed_moved_actual prefixed_moved normalize_prefix)
    (directed_arrow_equality_reverse v s W S flat_source flat_target prefixed prefixed_moved_actual prefixed_eq).
Local Definition flat_equation :=
  chain prefixed_moved compared returned_moved (chain prefixed_moved prefixed compared from_prefixed compare_eq) returned_eq.

Definition pullback_chi_left_base_return :=
  Transport.Cancel.return_transport v s W S flat_source flat_target under_source under_target old_source zS
    initial_source initial_target full_source full_target actual_source actual_target raw k
    source_return_path (pullback_chi_left_base_target_return v s S X t G)
    flat_equation.
Definition pullback_chi_left_base_return_type :=
  eqT (arrv v s W S under_source under_target) raw
    (moved old_source zS under_source under_target actual_source actual_target k).

Local Lemma prefixed_shape :
  Transport.legacy v s W W S composite old_source zS wide_source zS lift_source lift_target flat_source flat_target
    source_shift target_shift lift_l lift_r flat_l flat_r k = prefixed.
Proof. reflexivity. Qed.

Local Lemma compared_shape :
  moved wide_source zS flat_source flat_target raw_source raw_target arrow = compared.
Proof. reflexivity. Qed.

Theorem pullback_chi_left_base_return_typed Σ Γ :
  definitions_ok Σ -> derivable Σ (j_tm Γ S star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ t (mapT S X)) ->
  Forall (derivable Σ) (families_ok Γ [Fibration X v s G]) ->
  derivable Σ (j_tm Γ pullback_chi_left_base_return pullback_chi_left_base_return_type).
Proof.
  intros registry St Xt tt family.
  destruct (base_square_coordinate_inputs v s S X t G true true Σ Γ registry St Xt tt family)
    as (Wt & Jt & Bt & _ & invt & pct & _ & _ & legt & ht & _).
  destruct (base_square_coordinate_inputs v s S X t G false true Σ Γ registry St Xt tt family)
    as (_ & _ & _ & _ & fwdt & _).
  destruct (base_square_coordinate_inputs v s S X t G true false Σ Γ registry St Xt tt family)
    as (_ & _ & _ & _ & _ & ptt & _ & _ & _ & zSt & _ & _ & _ & beta_rt & _).
  destruct (Base.pulled_frame_typed v s S X t G Σ Γ registry St Xt tt family) as (Ut & qt & Vt & _ & atype & _).
  destruct (lax_comma_generators_typed Σ Γ v s V U a registry Vt Ut atype)
    as (_ & _ & zt & wt).
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Vt Ut ht atype) as atU.
  pose proof (post_lift_cell_typed Σ Γ v s W U S (thenm W V U h a) (Base.zl v s S X t G) _ q
    registry Wt Ut St atU zt wt qt) as kt.
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Jt Wt invt fwdt) as composite_t.
  pose proof (thenm_typed _ _ _ _ _ _ _ Vt Ut St atype qt) as aqt.
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Vt St ht aqt) as wide_t.
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Vt Ut ht atype) as ha.
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Ut St ha qt) as old_t.
  pose proof (pullback_chi_left_base_source_return_typed v s S X t G Σ Γ registry St Xt tt family) as source_canonical_t.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry source_canonical_t)) as source_canonical_type.
  destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ source_canonical_type)
    as (span_t & source_under0_t & full_canonical_t & _).
  apply typed_cell_endpoints in span_t as [fsource0 _].
  destruct (CanonicalCylinderEndpointCancellation.chain_inputs_typed Σ Γ W S flat_source wide_source old_source
    raw_source source_shift_canonical full_canonical_t) as [raw_l0_t shift_l0_t].
  pose proof (ChiLeftConeBaseProjection.source_return_typed Σ Γ W V U S h a q Wt Vt Ut St ht atype qt) as shift_comparison_t.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry shift_comparison_t)) as shift_comparison_type.
  apply typed_cell_endpoints in shift_comparison_type as [shift_l1_t _].
  pose proof (unary_path_tail_congruence_typed Σ Γ W S flat_source wide_source old_source raw_source
    source_shift source_shift_canonical source_shift_compare Wt St fsource0 wide_t old_t raw_l0_t shift_l1_t
    shift_l0_t shift_comparison_t) as full_compare_t.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry full_compare_t)) as full_compare_type.
  apply typed_cell_endpoints in full_compare_type as [full_actual_t _].
  pose proof (unary_path_comparison_reverse_typed Σ Γ W S flat_source old_source full_source full_source_canonical full_source_compare
    Wt St fsource0 old_t full_actual_t full_canonical_t full_compare_t) as compare_back.
  pose proof (PullbackConeComparison.square_chain_typed Σ Γ W S flat_source old_source
    (Paths.under_source_route v s S X t G) full_source_canonical full_source _ _
    Wt St fsource0 old_t source_under0_t full_canonical_t full_actual_t source_canonical_t compare_back) as source_return_t.
  pose proof (pullback_chi_left_base_target_return_typed v s S X t G Σ Γ registry St Xt tt family) as target_return_t.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry source_return_t)) as source_return_type.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry target_return_t)) as target_return_type.
  destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ source_return_type) as (sf & source_under_t & full_l_t & _).
  destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ target_return_type) as (tf & target_under_t & full_r_t & _).
  apply typed_cell_endpoints in sf as [fsource _].
  apply typed_cell_endpoints in tf as [ftarget _].
  destruct (CanonicalCylinderEndpointCancellation.chain_inputs_typed Σ Γ W S flat_source under_source old_source
    initial_source actual_source source_under_t) as [initial_l_t actual_l_t].
  destruct (CanonicalCylinderEndpointCancellation.chain_inputs_typed Σ Γ W S flat_target under_target zS
    initial_target actual_target target_under_t) as [initial_r_t actual_r_t].
  destruct (CanonicalCylinderEndpointCancellation.chain_inputs_typed Σ Γ W S flat_source wide_source old_source
    raw_source source_shift full_l_t) as [raw_l_t shift_l_t].
  destruct (CanonicalCylinderEndpointCancellation.chain_inputs_typed Σ Γ W S flat_target zS zS
    raw_target target_shift full_r_t) as [raw_r_t shift_r_t].
  pose proof (PullbackLiftTotalArrow.move_lift_leg_typed Σ Γ v s W S old_source zS wide_source zS
    source_shift target_shift k Wt St old_t zSt wide_t zSt shift_l_t shift_r_t kt) as arrow_t.
  destruct (left_lift_arrow_paths_typed v s S V aq W h zS arrow Σ Γ registry Vt St aqt Wt ht zSt arrow_t)
    as [lift_l_t lift_r_t].
  pose proof (thenm_typed _ _ _ _ _ _ _ Bt Vt St pct aqt) as source_t.
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Bt St legt source_t) as lift_source_t.
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Bt St legt ptt) as lift_target_t.
  pose proof (assoc3_typed Σ Γ W W B S composite leg source Wt Wt Bt St composite_t legt source_t) as flat_l_t.
  pose proof (assoc3_typed Σ Γ W W B S composite leg target Wt Wt Bt St composite_t legt ptt) as flat_r_t.
  pose proof (Transport.prefixed_three_moves_typed Σ Γ v s W W S composite old_source zS wide_source zS lift_source
    lift_target flat_source flat_target source_shift target_shift lift_l lift_r flat_l flat_r k
    Wt Wt St composite_t old_t zSt wide_t zSt lift_source_t lift_target_t fsource ftarget
    shift_l_t shift_r_t lift_l_t lift_r_t flat_l_t flat_r_t kt) as prefixed_t.
  pose proof (pullback_chi_left_roundtrip_arrow_readback_typed v s S X t G Σ Γ false registry St Xt tt family) as compared_t.
  pose proof (lift_endpoint_transport_composition_typed Σ Γ v s W S old_source zS wide_source zS flat_source flat_target
    k source_shift target_shift raw_source raw_target Wt St old_t zSt wide_t zSt fsource ftarget
    kt shift_l_t shift_r_t raw_l_t raw_r_t) as returned_t.
  unfold prefixed_three_moves_type in prefixed_t.
  rewrite prefixed_shape in prefixed_t.
  unfold lift_endpoint_transport_composition_type in returned_t.
  change (derivable Σ (j_tm Γ returned_eq
    (eqT (arrv v s W S flat_source flat_target)
      (moved wide_source zS flat_source flat_target raw_source raw_target arrow) returned_moved))) in returned_t.
  rewrite compared_shape in returned_t.
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Wt St composite_t old_t) as under_l_t.
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Wt St composite_t zSt) as under_r_t.
  pose proof (pre_lift_cell_typed Σ Γ v s W W S composite old_source zS k
    registry Wt Wt St composite_t old_t zSt kt) as raw_t.
  pose proof (unary_pre_path_congruence_typed Σ Γ W W S wide_source old_source composite
    source_shift source_shift_canonical source_shift_compare Wt Wt St wide_t old_t composite_t
    shift_l_t shift_l0_t shift_comparison_t) as shift_post.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry shift_post)) as shift_post_type.
  apply typed_cell_endpoints in shift_post_type as [shift_actual_post shift_canonical_post].
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Wt St composite_t wide_t) as over_wide.
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Wt St composite_t lift_source_t) as over_lift.
  pose proof (wh_typed _ _ _ _ _ _ _ _ _ registry Wt Wt St composite_t lift_source_t wide_t lift_l_t) as middle_shift.
  pose proof (three_endpoint_paths_typed Σ Γ W S under_source (thenm W W S composite wide_source)
    (thenm W W S composite lift_source) flat_source _ _ flat_l
    Wt St under_l_t over_wide over_lift fsource shift_actual_post middle_shift flat_l_t) as init_actual.
  pose proof (chi_coordinate_route_congruence_typed Σ Γ W S flat_source (thenm W W S composite lift_source)
    (thenm W W S composite wide_source) under_source flat_l (wh W W S composite lift_source wide_source lift_l)
    _ _ _ Wt St init_actual shift_canonical_post shift_post) as init_compare.
  pose proof (LiftArrowTransformEquations.map_path_refl_typed Σ Γ W S flat_target under_target initial_target
    registry initial_r_t) as ref_r.
  pose proof (directed_arrow_refl_typed Σ Γ v s W S under_source under_target raw registry raw_t) as ref_m.
  pose proof (directed_endpoint_transport_congruence_typed Σ Γ v s W S under_source under_target flat_source flat_target
    initial_source_actual initial_target initial_source initial_target raw raw initial_source_compare _ _
    Wt St under_l_t under_r_t fsource ftarget init_actual initial_r_t initial_l_t initial_r_t raw_t raw_t init_compare ref_r ref_m)
    as norm.
  pose proof (directed_arrow_reverse_typed Σ Γ v s W S flat_source flat_target prefixed_moved_actual prefixed_moved
    normalize_prefix registry Wt St fsource ftarget norm) as rev_norm.
  pose proof (directed_arrow_reverse_typed Σ Γ v s W S flat_source flat_target prefixed prefixed_moved_actual
    prefixed_eq registry Wt St fsource ftarget prefixed_t) as rev_prefixed.
  pose proof (RestrictedLiftProjection.chain_typed_from_equations v s W Σ Γ S flat_source flat_target
    prefixed_moved prefixed_moved_actual prefixed _ _ registry Wt St fsource ftarget rev_norm rev_prefixed) as from_prefixed_t.
  pose proof (RestrictedLiftProjection.chain_typed_from_equations v s W Σ Γ S flat_source flat_target
    prefixed_moved prefixed compared from_prefixed compare_eq registry Wt St fsource ftarget from_prefixed_t compared_t) as chain1.
  pose proof (RestrictedLiftProjection.chain_typed_from_equations v s W Σ Γ S flat_source flat_target
    prefixed_moved compared returned_moved _ returned_eq registry Wt St fsource ftarget chain1 returned_t) as chain2.
  exact (Transport.Cancel.return_transport_typed v s W S flat_source flat_target under_source under_target old_source zS
    initial_source initial_target full_source full_target actual_source actual_target raw k _ _ flat_equation
    Σ Γ registry Wt St fsource ftarget under_l_t under_r_t old_t zSt initial_l_t initial_r_t full_l_t full_r_t
    actual_l_t actual_r_t raw_t kt source_return_t target_return_t chain2).
Qed.
End Return.
