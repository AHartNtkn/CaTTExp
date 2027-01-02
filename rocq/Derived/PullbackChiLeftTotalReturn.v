(* The left χ roundtrip retains its directed total field at the actual coordinate βs. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CanonicalCylinderEndpointCancellation ContractionReflexivityTyping DirectedArrowEquality DirectedArrowRebasePasting
  DirectedLiftTransportComposition FibrationUnaryWhiskering Presupposition ProductProjectionTyping
  PullbackLiftTotalArrow ResidualFormation RestrictedLiftProjection ResultTypeFormation
  SelfPullSupportingCoherences.
From CaTTExp.Facts Require Import PullbackChiPrefixProjection.
From CaTTExp.Derived Require Import ChiLeftArrowReadout FibrationCommaTyping LeftConeArrowAtMap
  PullbackChiLeftProjection PullbackChiLeftRoundtripArrowReadback PullbackChiLeftTotalArrowEndpoints
  PullbackChiLeftTotalReturnPaths RightBaseArrowReturnTransport.

Module Arrow := PullbackChiLeftRoundtripArrowReadback.
Module Endpoints := PullbackChiLeftTotalArrowEndpoints.
Module Paths := PullbackChiLeftTotalReturnPaths.
Module Transport := RightBaseArrowReturnTransport.

Local Opaque thenm postc pre pull_sg glue PullbackLiftTotalArrow.move_lift_leg.
Section Return.
Context (v : sign) (s : side) (S X t : tm) (G : list tm).
Local Definition W := Paths.W v s S X t G.
Local Definition V := Paths.V v s S X t G.
Local Definition E := Paths.E G.
Local Definition aE := Paths.aE v s S X t G.
Local Definition U := Paths.U S X t G.
Local Definition e := Paths.e S X t G.
Local Definition a := Paths.a v s S X t G.
Local Definition h := Paths.h v s S X t G.
Local Definition zE := Paths.z v s S X t G.
Local Definition w := Arrow.w v s S X t G.
Local Definition z := Arrow.z v s S X t G.
Local Definition k := post_lift_cell v s W U E (thenm W V U h a) z w e.
Local Definition arrow := Arrow.arrow v s S X t G true.
Local Definition B := Paths.B v s S X t G.
Local Definition composite := Paths.r v s S X t G.
Local Definition leg := Paths.leg v s S X t G.
Local Definition beta := Endpoints.beta v s S X t G.
Local Definition base_map := thenm W W B composite leg.
Local Definition source := Arrow.source v s S X t G true.
Local Definition target := Arrow.target v s S X t G true.
Local Definition flat_source := Paths.flat_source v s S X t G.
Local Definition flat_target := Paths.flat_target v s S X t G.
Local Definition old_source := Paths.old_source v s S X t G.
Local Definition wide_source := Paths.wide_source v s S X t G.
Local Definition under_source := Paths.under_source v s S X t G.
Local Definition under_target := Paths.under_target v s S X t G.
Local Definition lift_source := thenm W B E leg source.
Local Definition lift_target := thenm W B E leg target.
Local Definition source_shift := Paths.source_shift v s S X t G.
Local Definition target_shift := Paths.target_shift v s S X t G.
Local Definition lift_l := left_lift_arrow_source_path v s E V aE W h zE arrow.
Local Definition lift_r := Paths.beta_r v s S X t G.
Local Definition flat_l := assoc3 W W B E composite leg source.
Local Definition flat_r := assoc3 W W B E composite leg target.
Local Definition initial_source := Paths.initial_source v s S X t G.
Local Definition initial_target := Paths.initial_target v s S X t G.
Local Definition raw_source := Paths.raw_source v s S X t G.
Local Definition raw_target := Paths.raw_target v s S X t G.
Local Definition full_source := Paths.full_source v s S X t G.
Local Definition full_target := Paths.full_target v s S X t G.
Local Definition actual_source := pullback_chi_left_total_source_return_path v s S X t G.
Local Definition actual_target := pullback_chi_left_total_target_return_path v s S X t G.
Local Definition moved := PullbackLiftTotalArrow.move_lift_leg v s W E.
Local Definition prefixed := PrefixedLeftConeArrow.prefixed_left_cone_arrow v s E V aE W W composite h zE arrow.
Local Definition compared := PrefixedLeftConeArrow.compared_left_cone_arrow v s E V aE W W composite h zE arrow h zE arrow beta.
Local Definition raw := pre_lift_cell v s W W E composite old_source zE k.
Local Definition prefixed_moved := moved under_source under_target flat_source flat_target initial_source initial_target raw.
Local Definition returned_moved := moved old_source zE flat_source flat_target full_source full_target k.
Local Definition prefixed_eq :=
  Transport.prefixed_three_moves v s W W E composite old_source zE wide_source zE lift_source lift_target
    flat_source flat_target source_shift target_shift lift_l lift_r flat_l flat_r k.
Local Definition compare_eq := pullback_chi_left_roundtrip_arrow_readback v s S X t G true.
Local Definition returned_eq :=
  lift_endpoint_transport_composition v s W E old_source zE wide_source zE flat_source flat_target k
    source_shift target_shift raw_source raw_target.
Local Definition chain := directed_arrow_equality_chain v s W E flat_source flat_target.
Local Definition from_prefixed :=
  directed_arrow_equality_reverse v s W E flat_source flat_target prefixed prefixed_moved prefixed_eq.
Local Definition flat_equation :=
  chain prefixed_moved compared returned_moved (chain prefixed_moved prefixed compared from_prefixed compare_eq) returned_eq.

Definition pullback_chi_left_total_return :=
  Transport.Cancel.return_transport v s W E flat_source flat_target under_source under_target old_source zE
    initial_source initial_target full_source full_target actual_source actual_target raw k
    (pullback_chi_left_total_source_return v s S X t G) (pullback_chi_left_total_target_return v s S X t G)
    flat_equation.
Definition pullback_chi_left_total_return_type :=
  eqT (arrv v s W E under_source under_target) raw
    (moved old_source zE under_source under_target actual_source actual_target k).

Local Lemma prefixed_shape :
  Transport.legacy v s W W E composite old_source zE wide_source zE lift_source lift_target flat_source flat_target
    source_shift target_shift lift_l lift_r flat_l flat_r k = prefixed.
Proof. reflexivity. Qed.

Local Lemma compared_shape :
  moved wide_source zE flat_source flat_target raw_source raw_target arrow = compared.
Proof. reflexivity. Qed.

Theorem pullback_chi_left_total_return_typed Σ Γ :
  definitions_ok Σ -> derivable Σ (j_tm Γ S star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ t (mapT S X)) ->
  Forall (derivable Σ) (families_ok Γ [Fibration X v s G]) ->
  derivable Σ (j_tm Γ pullback_chi_left_total_return pullback_chi_left_total_return_type).
Proof.
  intros registry St Xt tt family.
  destruct (PullbackChiLeftProjection.pullback_chi_left_projection_frame_typed v s S X t G Σ Γ registry St Xt tt family)
    as (Ut & Et & Vt & atype & aEt & et & _).
  pose proof (PullbackChiLeftProjection.pullback_chi_left_projection_typed v s S X t G Σ Γ registry St Xt tt family) as legt.
  destruct (Logic.proj1 (maps_formation_iff Σ Γ [W] B)
    (Logic.proj2 (term_presupposition _ _ _ _ registry legt))) as (_ & Bt & Ws).
  pose proof (Forall_inv Ws) as Wt.
  destruct (lax_comma_generators_typed Σ Γ v s V U a registry Vt Ut atype) as (_ & ht & zt & wt).
  destruct (lax_comma_generators_typed Σ Γ v s V E aE registry Vt Et aEt) as (_ & pct & ptt & _).
  pose proof (PullbackChiLeftProjection.pulled_chi_forward_typed Σ Γ v s S X t G registry St Xt tt family) as ft.
  pose proof (PullbackChiInverse.pullback_chi_inverse_typed v s S X t G Σ Γ registry St Xt tt family) as it.
  destruct (Logic.proj1 (maps_formation_iff Σ Γ [W] (Endpoints.H v s S X t G))
    (Logic.proj2 (term_presupposition _ _ _ _ registry ft))) as (_ & Ht & _).
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Ht Wt ft it) as composite_t.
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Vt Ut ht atype) as atU.
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Ut Et atU et) as old_t.
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Ut Et zt et) as zEt.
  pose proof (post_lift_cell_typed Σ Γ v s W U E (thenm W V U h a) z w e
    registry Wt Ut Et atU zt wt et) as kt.
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Vt Et ht aEt) as wide_t.
  destruct (pullback_chi_left_total_return_paths_typed v s S X t G Σ Γ registry St Xt tt family)
    as [source_return_t target_return_t].
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry source_return_t)) as source_return_type.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry target_return_t)) as target_return_type.
  destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ source_return_type) as (sf & source_under_t & full_l_t & _).
  destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ target_return_type) as (tf & target_under_t & full_r_t & _).
  apply typed_cell_endpoints in sf as [fsource _].
  apply typed_cell_endpoints in tf as [ftarget _].
  destruct (CanonicalCylinderEndpointCancellation.chain_inputs_typed Σ Γ W E flat_source under_source old_source
    initial_source actual_source source_under_t) as [initial_l_t actual_l_t].
  destruct (CanonicalCylinderEndpointCancellation.chain_inputs_typed Σ Γ W E flat_target under_target zE
    initial_target actual_target target_under_t) as [initial_r_t actual_r_t].
  destruct (CanonicalCylinderEndpointCancellation.chain_inputs_typed Σ Γ W E flat_source wide_source old_source
    raw_source source_shift full_l_t) as [raw_l_t shift_l_t].
  destruct (CanonicalCylinderEndpointCancellation.chain_inputs_typed Σ Γ W E flat_target zE zE
    raw_target target_shift full_r_t) as [raw_r_t shift_r_t].
  pose proof (PullbackLiftTotalArrow.move_lift_leg_typed Σ Γ v s W E old_source zE wide_source zE
    source_shift target_shift k Wt Et old_t zEt wide_t zEt shift_l_t shift_r_t kt) as arrow_t.
  destruct (left_lift_arrow_paths_typed v s E V aE W h zE arrow Σ Γ registry Vt Et aEt Wt ht zEt arrow_t)
    as [lift_l_t lift_r_t].
  pose proof (thenm_typed _ _ _ _ _ _ _ Bt Vt Et pct aEt) as source_t.
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Bt Et legt source_t) as lift_source_t.
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Bt Et legt ptt) as lift_target_t.
  pose proof (assoc3_typed Σ Γ W W B E composite leg source Wt Wt Bt Et composite_t legt source_t) as flat_l_t.
  pose proof (assoc3_typed Σ Γ W W B E composite leg target Wt Wt Bt Et composite_t legt ptt) as flat_r_t.
  pose proof (Transport.prefixed_three_moves_typed Σ Γ v s W W E composite old_source zE wide_source zE lift_source
    lift_target flat_source flat_target source_shift target_shift lift_l lift_r flat_l flat_r k
    Wt Wt Et composite_t old_t zEt wide_t zEt lift_source_t lift_target_t fsource ftarget
    shift_l_t shift_r_t lift_l_t lift_r_t flat_l_t flat_r_t kt) as prefixed_t.
  pose proof (pullback_chi_left_roundtrip_arrow_readback_typed v s S X t G Σ Γ true registry St Xt tt family) as compared_t.
  pose proof (lift_endpoint_transport_composition_typed Σ Γ v s W E old_source zE wide_source zE flat_source flat_target
    k source_shift target_shift raw_source raw_target Wt Et old_t zEt wide_t zEt fsource ftarget
    kt shift_l_t shift_r_t raw_l_t raw_r_t) as returned_t.
  unfold prefixed_three_moves_type in prefixed_t.
  rewrite prefixed_shape in prefixed_t.
  unfold lift_endpoint_transport_composition_type in returned_t.
  change (derivable Σ (j_tm Γ returned_eq
    (eqT (arrv v s W E flat_source flat_target)
      (moved wide_source zE flat_source flat_target raw_source raw_target arrow) returned_moved))) in returned_t.
  rewrite compared_shape in returned_t.
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Wt Et composite_t old_t) as under_l_t.
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Wt Et composite_t zEt) as under_r_t.
  pose proof (pre_lift_cell_typed Σ Γ v s W W E composite old_source zE k
    registry Wt Wt Et composite_t old_t zEt kt) as raw_t.
  pose proof (directed_arrow_reverse_typed Σ Γ v s W E flat_source flat_target prefixed prefixed_moved
    prefixed_eq registry Wt Et fsource ftarget prefixed_t) as from_prefixed_t.
  pose proof (RestrictedLiftProjection.chain_typed_from_equations v s W Σ Γ E flat_source flat_target
    prefixed_moved prefixed compared from_prefixed compare_eq registry Wt Et fsource ftarget from_prefixed_t compared_t) as chain1.
  pose proof (RestrictedLiftProjection.chain_typed_from_equations v s W Σ Γ E flat_source flat_target
    prefixed_moved compared returned_moved _ returned_eq registry Wt Et fsource ftarget chain1 returned_t) as chain2.
  exact (Transport.Cancel.return_transport_typed v s W E flat_source flat_target under_source under_target old_source zE
    initial_source initial_target full_source full_target actual_source actual_target raw k _ _ flat_equation
    Σ Γ registry Wt Et fsource ftarget under_l_t under_r_t old_t zEt initial_l_t initial_r_t full_l_t full_r_t
    actual_l_t actual_r_t raw_t kt source_return_t target_return_t chain2).
Qed.
End Return.
