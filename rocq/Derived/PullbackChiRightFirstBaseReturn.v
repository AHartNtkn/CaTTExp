(* The base projection of the first directed field returns by the factoring equation. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CanonicalCylinderEndpointCancellation ContractionReflexivityTyping DirectedArrowPrecomposition Presupposition ResultTypeFormation FibrationUnaryWhiskering LaxCommaProjectionTransport
  LiftArrowTransformEquations ProductProjectionTyping RestrictedLiftProjection UnaryWhiskeringEquations.
From CaTTExp.Derived Require Import ChiRightEquationTransport PullbackChiBaseSquareCoordinates PullbackChiBaseSquares
  PullbackChiRightBaseReturn PullbackChiRightBaseReturnPaths PullbackChiRightFields PullbackChiRoundtripCoordinates
  RightBaseFactorReturn.

Module Base := PullbackChiBaseSquares.
Module Paths := PullbackChiRightBaseReturnPaths.
Module Factor := RightBaseFactorReturn.

Local Opaque thenm postc pre glue pull_sg.
Section First.
Context (v : sign) (s : side) (S X t : tm) (G : list tm).
Local Definition W := Paths.W v s S X t G.
Local Definition U := Base.U S X t G.
Local Definition V := Base.V v s S X t G.
Local Definition u := Base.u v s S X t G.
Local Definition a := Base.f v s S X t G.
Local Definition q := Base.q S X t G.
Local Definition ell := Base.ell v s S X t G.
Local Definition h := Paths.h v s S X t G.
Local Definition z := Paths.z v s S X t G.
Local Definition m := PullbackChiRightFields.m v s S X t G.
Local Definition k := PullbackChiRightFields.k v s S X t G.
Local Definition r := PullbackChiRightFields.r v s S X t G.
Local Definition composite := Paths.composite v s S X t G.
Local Definition comma_return := pullback_chi_roundtrip_coordinate v s S X t G false true.
Local Definition base x := thenm W U S x q.
Local Definition hu := thenm W V U h u.
Local Definition ha := thenm W V U h a.
Local Definition source := base hu.
Local Definition middle := base ha.
Local Definition target := base z.
Local Definition under x := thenm W W S composite x.
Local Definition prefix_e := pre_lift_cell v s W V U h u a ell.
Local Definition prefix := post_lift_cell v s W U S hu ha prefix_e q.
Local Definition arrow := post_lift_cell v s W U S hu z m q.
Local Definition compose := DirectedArrowPrecomposition.seq_ v s W S.
Local Definition factored := compose source middle target prefix k.
Local Definition pre := pre_lift_cell v s W W S composite.
Local Definition prefix_u := pre source middle prefix.
Local Definition k_u := pre middle target k.
Local Definition arrow_u := pre source target arrow.
Local Definition factored_u := pre source target factored.
Local Definition composed_u := compose (under source) (under middle) (under target) prefix_u k_u.
Local Definition split_r := pre_lift_arrow_equation v s W W S composite source target arrow factored r.
Local Definition split_seq := precompose_directed_pair v s W W S composite source middle target prefix k.
Local Definition r_u := RestrictedLiftProjection.eq_chain v s W S (under source) (under target)
  arrow_u factored_u composed_u split_r split_seq.
Local Definition prefix_return := Factor.Prefix.prefix_base_return v s W W V U S composite h h u a q ell comma_return.
Local Definition k_return := pullback_chi_right_base_return v s S X t G.
Definition pullback_chi_right_first_base_return_source :=
  Factor.Prefix.path W W V U S composite h h q comma_return u.
Local Definition middle_path := pullback_chi_right_base_source_return_path v s S X t G.
Local Definition target_path := pullback_chi_right_base_target_return_path v s S X t G.

Definition pullback_chi_right_first_base_return :=
  base_factor_return v s W S source middle target (under source) (under middle) (under target)
    pullback_chi_right_first_base_return_source middle_path target_path prefix k arrow prefix_u k_u arrow_u r r_u prefix_return k_return.
Definition pullback_chi_right_first_base_return_type :=
  base_factor_return_type v s W S source target (under source) (under target)
    pullback_chi_right_first_base_return_source target_path arrow arrow_u.

Theorem pullback_chi_right_first_base_return_typed Σ Γ :
  definitions_ok Σ -> derivable Σ (j_tm Γ S star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ t (mapT S X)) ->
  Forall (derivable Σ) (families_ok Γ [Fibration X v s G]) ->
  derivable Σ (j_tm Γ pullback_chi_right_first_base_return pullback_chi_right_first_base_return_type).
Proof.
  intros registry St Xt tt family.
  destruct (pullback_chi_right_fields_typed v s S X t G Σ Γ registry St Xt tt family)
    as (Wt & ht & zt & mt & kt & r_t).
  destruct (base_square_coordinate_inputs v s S X t G false true Σ Γ registry St Xt tt family)
    as (_ & Jt & _ & _ & invt & _).
  destruct (base_square_coordinate_inputs v s S X t G true true Σ Γ registry St Xt tt family)
    as (_ & _ & _ & _ & fwdt & _).
  destruct (Base.pulled_frame_typed v s S X t G Σ Γ registry St Xt tt family) as (Ut & qt & Vt & ut & atype & ellt).
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Jt Wt invt fwdt) as composite_t.
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Vt Ut ht ut) as hut.
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Vt Ut ht atype) as hat.
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Ut St hut qt) as source_t.
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Ut St hat qt) as middle_t.
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Ut St zt qt) as target_t.
  pose proof (fun x tx => thenm_typed Σ Γ W W S composite x Wt Wt St composite_t tx) as under_t.
  pose proof (pre_lift_cell_typed Σ Γ v s W V U h u a ell registry Wt Vt Ut ht ut atype ellt) as prefix_e_t.
  pose proof (post_lift_cell_typed Σ Γ v s W U S hu ha prefix_e q registry
    Wt Ut St hut hat prefix_e_t qt) as prefix_t.
  rewrite right_comparison_shape in r_t.
  change (derivable Σ (j_tm Γ r (eqT (arrv v s W S source target) arrow factored))) in r_t.
  destruct (LaxCommaProjectionTransport.directed_equality_endpoints Σ Γ v s W S source target arrow factored r
    registry r_t) as [arrow_t factored_t].
  pose proof (pre_lift_arrow_equation_typed Σ Γ v s W W S composite source target arrow factored r
    Wt Wt St composite_t source_t target_t arrow_t factored_t r_t) as split_r_t.
  pose proof (precompose_directed_pair_typed Σ Γ v s W W S composite source middle target prefix k
    Wt Wt St composite_t source_t middle_t target_t prefix_t kt) as split_seq_t.
  pose proof (RestrictedLiftProjection.chain_typed_from_equations v s W Σ Γ S (under source) (under target)
    arrow_u factored_u composed_u split_r split_seq registry Wt St (under_t _ source_t) (under_t _ target_t)
    split_r_t split_seq_t) as r_u_t.
  pose proof (pullback_chi_roundtrip_coordinate_typed v s S X t G Σ Γ false true registry St Xt tt family)
    as comma_t.
  pose proof (Factor.Prefix.prefix_base_return_typed Σ Γ v s W W V U S composite h h u a q ell comma_return
    Wt Wt Vt Ut St composite_t ht ht ut atype qt ellt comma_t) as prefix_return_t.
  pose proof (pullback_chi_right_base_return_typed v s S X t G Σ Γ registry St Xt tt family) as k_return_t.
  pose proof (fun a b m atype btype mt => pre_lift_cell_typed Σ Γ v s W W S composite a b m
    registry Wt Wt St composite_t atype btype mt) as pre_t.
  pose proof (pre_t _ _ _ source_t middle_t prefix_t) as prefix_u_t.
  pose proof (pre_t _ _ _ middle_t target_t kt) as k_u_t.
  pose proof (pre_t _ _ _ source_t target_t arrow_t) as arrow_u_t.
  pose proof (Factor.Prefix.prefix_base_return_path_typed Σ Γ W W V U S composite h h q comma_return
    registry Wt Wt Vt Ut St composite_t ht ht qt comma_t u ut) as source_path_t.
  pose proof (Factor.Prefix.prefix_base_return_path_typed Σ Γ W W V U S composite h h q comma_return
    registry Wt Wt Vt Ut St composite_t ht ht qt comma_t a atype) as middle_path_t.
  pose proof (pullback_chi_right_base_target_return_typed v s S X t G Σ Γ registry St Xt tt family) as target_eq_t.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry target_eq_t)) as target_eq_type.
  destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ target_eq_type) as (_ & target_under_t & _ & _).
  destruct (CanonicalCylinderEndpointCancellation.chain_inputs_typed Σ Γ W S
    (Paths.flat_target v s S X t G) (under target) target (Paths.initial_target v s S X t G) target_path target_under_t)
    as [_ target_path_t].
  exact (base_factor_return_typed Σ Γ v s W S source middle target (under source) (under middle) (under target)
    pullback_chi_right_first_base_return_source middle_path target_path prefix k arrow prefix_u k_u arrow_u r r_u
    prefix_return k_return Wt St source_t middle_t target_t (under_t _ source_t) (under_t _ middle_t) (under_t _ target_t)
    source_path_t middle_path_t target_path_t prefix_t kt arrow_t prefix_u_t k_u_t arrow_u_t r_t r_u_t
    prefix_return_t k_return_t).
Qed.
End First.
