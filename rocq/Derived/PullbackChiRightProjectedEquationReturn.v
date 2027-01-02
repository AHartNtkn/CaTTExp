(* Naturality of the terminal directed equation along the actual right projection return. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import FibrationUnaryWhiskering
  LiftCarrierFormation JudgmentPresentations Presupposition ProductProjectionTyping ResidualFormation ResultTypeFormation
  UnaryWhiskeringEquations.
From CaTTExp.Derived Require Import ChiConeStructures ChiForwardNaturality ChiRightConeRebase ChiRightConeTyping
  ChiRightEquationTransport ChiRightPrecomposeNormalizationInstance ChiRightPreWhiskeredEquation ChiRightRestrictionPoint ChiRightUnrestrictionCarriedEquation
  ChiRightUnrestrictionOfMap ChiTransportedEquationReflexivity DirectedEquationPrecompositionAssociativity
  DirectedFactoringPrecompositionNaturality PullbackChiBaseSquareCoordinates PullbackChiRightFirstTotalReadout
  PullbackChiRightProjectedRoundtrip PullbackChiRightProjection.
Import ListNotations.

Module Read := PullbackChiRightFirstTotalReadout.
Module Project := PullbackChiRightProjection.
Local Opaque thenm postc pre glue.

Section Readout.
Context (v : sign) (s : side) (S X t : tm) (G : list tm).
Local Definition WP := Read.W v s S X t G.
Local Definition R := Read.R v s S X t G.
Local Definition B := Read.B v s S X t G.
Local Definition V := Read.V v s S X t G.
Local Definition E := Read.E G.
Local Definition p := Read.p G.
Local Definition u := Read.u v s S X t G.
Local Definition a := Read.a v s S X t G.
Local Definition ell := Read.ell v s S X t G.
Local Definition f := Read.f v s S X t G.
Local Definition i := Read.i v s S X t G.
Local Definition leg := Read.leg v s S X t G.
Local Definition beta := pullback_chi_right_projected_roundtrip v s S X t G.
Local Definition h := gen R 1.
Local Definition z := gen R 2.
Local Definition m := gen R 3.
Local Definition k := gen R 4.
Local Definition r := gen R 5.
Local Definition first := Read.source v s S X t G.
Local Definition middle := thenm B V E h a.
Local Definition base x := thenm B E X x p.
Local Definition prefix := pre_lift_cell v s B V E h u a ell.
Local Definition posted := post_lift_cell v s B E X first z m p.
Local Definition posted_prefix := post_lift_cell v s B E X first middle prefix p.
Local Definition factored := DirectedArrowPrecomposition.seq_ v s B X (base first) (base middle) (base z) posted_prefix k.

Definition pullback_chi_right_projected_equation_return :=
  directed_factoring_precomposition_naturality v s WP B X f leg beta
    (base first) (base middle) (base z) posted posted_prefix k r.

Definition pullback_chi_right_projected_equation_return_type :=
  directed_factoring_precomposition_naturality_type v s WP B X f leg beta
    (base first) (base middle) (base z) posted posted_prefix k r.

Definition pullback_chi_right_projected_equation_reassociation :=
  directed_equation_precomposition_associativity v s WP WP B X i leg (base first) (base z) posted factored r.
Definition pullback_chi_right_projected_equation_reassociation_type :=
  directed_equation_precomposition_associativity_type v s WP WP B X i leg (base first) (base z) posted factored r.

Local Definition point_args :=
  [Read.r v s S X t G; Read.k v s S X t G; Read.m v s S X t G; Read.z v s S X t G; Read.h v s S X t G; WP].
Local Definition carried :=
  carried_ (part_at R point_args 5) (lifts R point_args 5 ++ [k;m;z;h;B]).
Local Definition whiskered :=
  pre_whiskered_directed_equation v s WP B X leg (base first) (base z) posted factored r.
Local Definition lifted x := thenm WP B X leg x.
Local Definition lifted_m := pre_lift_cell v s WP B X leg (base first) (base z) posted.
Local Definition lifted_comp := pre_lift_cell v s WP B X leg (base first) (base z) factored.
Local Definition transported := pre_lift_arrow_equation v s WP B X leg (base first) (base z) posted factored r.
Local Definition bridge :=
  pre_whiskered_directed_equation_comparison v s WP B X leg (base first) (base z) posted factored r.
Definition pullback_chi_right_projected_carried_equation_readout :=
  ChiTransportedEquationReflexivity.equation_chain v s WP X (lifted (base first)) (lifted (base z))
    lifted_m lifted_comp carried whiskered transported (lft R point_args 5) bridge.
Definition pullback_chi_right_projected_carried_equation_readout_type :=
  eqT (eqT (arrv v s WP X (lifted (base first)) (lifted (base z))) lifted_m lifted_comp) carried transported.

Definition pullback_chi_right_projected_equation_normalization (at_composite : bool) :=
  precompose_cone_normalization v s WP B E X V (if at_composite then f else leg) p u a ell h z m k r.
Definition pullback_chi_right_projected_equation_normalization_type (at_composite : bool) :=
  precompose_cone_normalization_type v s WP B E X V (if at_composite then f else leg) p u a ell h z m k r.

Local Lemma signature_shape : R = Rsg v s E X p V u a ell.
Proof. reflexivity. Qed.
Local Lemma carrier_lift_shape : leg = lft R point_args 0.
Proof. reflexivity. Qed.
Local Lemma first_shape : first = thenm B V E h u.
Proof. reflexivity. Qed.
Local Lemma composite_shape :
  factored = ChiRightConeRebase.prefix_compose v s B X (base first) (base middle) (base z) posted_prefix k.
Proof. reflexivity. Qed.

Local Lemma projected_equation_return_data_typed Σ Γ :
  definitions_ok Σ -> derivable Σ (j_tm Γ S star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ t (mapT S X)) ->
  Forall (derivable Σ) (families_ok Γ [Fibration X v s G]) ->
  derivable Σ (j_tm Γ pullback_chi_right_projected_equation_return
    pullback_chi_right_projected_equation_return_type) /\
  derivable Σ (j_tm Γ pullback_chi_right_projected_equation_reassociation
    pullback_chi_right_projected_equation_reassociation_type) /\
  derivable Σ (j_tm Γ pullback_chi_right_projected_carried_equation_readout
    pullback_chi_right_projected_carried_equation_readout_type) /\
  (forall at_composite, derivable Σ (j_tm Γ (pullback_chi_right_projected_equation_normalization at_composite)
    (pullback_chi_right_projected_equation_normalization_type at_composite))).
Proof.
  intros registry St Xt tt family.
  pose proof (pullback_chi_right_projected_roundtrip_typed v s S X t G Σ Γ registry St Xt tt family) as beta_t.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry beta_t)) as beta_type.
  destruct (typed_cell_endpoints _ _ _ _ _ _ _ beta_type) as [ft leg_t].
  change (derivable Σ (j_tm Γ leg (mapT WP B))) in leg_t.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry leg_t)) as leg_type.
  destruct (Logic.proj1 (maps_formation_iff Σ Γ [WP] B) leg_type) as (_ & Bt & sources).
  pose proof (Forall_inv sources) as Wt.
  pose proof leg_t as lifted.
  change (derivable Σ (j_tm Γ (lft R
    [Read.r v s S X t G; Read.k v s S X t G; Read.m v s S X t G;
     Read.z v s S X t G; Read.h v s S X t G; WP] 0) (mapT WP B))) in lifted.
  apply term_derivation_iff in lifted as (ps & row & premises).
  destruct (lift_rule_inputs _ _ _ _ _ _ _ row premises) as (_ & _ & signed & point_fields).
  pose proof (ChiRightUnrestrictionOfMap.generated_cone_typed v s E X p V u a ell Σ Γ signed) as generated.
  destruct (read_right_cone Σ Γ v s E X p V u a ell B h z m k r generated) as (left & kt & rt).
  destruct (read_left_cone Σ Γ v s E V u B h z m left) as (_ & ht & zt & mt).
  destruct (Project.right_projection_frame_typed v s S X t G Σ Γ registry St Xt tt family)
    as (Et & _ & _ & pt & _ & Vt & _ & _ & _ & ut & atype & ellt & _).
  rewrite ChiRightEquationTransport.right_comparison_shape in rt.
  change (derivable Σ (j_tm Γ r (eqT (arrv v s B X (base first) (base z)) posted factored))) in rt.
  destruct (LaxCommaProjectionTransport.directed_equality_endpoints Σ Γ v s B X (base first) (base z)
    posted factored r registry rt) as [posted_t factored_t].
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry posted_t)) as posted_type.
  assert (ends : derivable Σ (j_tm Γ (base first) (mapT B X)) /\
    derivable Σ (j_tm Γ (base z) (mapT B X))).
  { destruct v, s; exact (ltac:(apply typed_cell_endpoints in posted_type; tauto)). }
  destruct ends as [first_t last_t].
  pose proof (thenm_typed _ _ _ _ _ _ _ Bt Vt Et ht ut) as first_map.
  pose proof (thenm_typed _ _ _ _ _ _ _ Bt Vt Et ht atype) as middle_map.
  pose proof (thenm_typed _ _ _ _ _ _ _ Bt Et Xt middle_map pt) as middle_t.
  pose proof (pre_lift_cell_typed _ _ v s B V E h u a ell registry Bt Vt Et ht ut atype ellt) as prefix_t.
  pose proof (post_lift_cell_typed _ _ v s B E X first middle prefix p registry Bt Et Xt first_map middle_map prefix_t pt)
    as posted_prefix_t.
  change (derivable Σ (j_tm Γ k (arrv v s B X (base middle) (base z)))) in kt.
  split.
  - exact (directed_factoring_precomposition_naturality_typed Σ Γ v s WP B X f leg beta
      (base first) (base middle) (base z) posted posted_prefix k r
      Wt Bt Xt ft leg_t beta_t first_t middle_t last_t posted_t posted_prefix_t kt rt).
  - split.
    + destruct (base_square_coordinate_inputs v s S X t G false true Σ Γ registry St Xt tt family)
        as (_ & Jt & _ & _ & invt & _).
      destruct (base_square_coordinate_inputs v s S X t G true true Σ Γ registry St Xt tt family)
        as (_ & _ & _ & _ & fwdt & _).
      pose proof (thenm_typed _ _ _ _ _ _ _ Wt Jt Wt invt fwdt) as i_t.
      exact (directed_equation_precomposition_associativity_typed Σ Γ v s WP WP B X i leg (base first)
        (base z) posted factored r Wt Wt Bt Xt i_t leg_t first_t last_t posted_t factored_t rt).
    + split.
      * unfold pullback_chi_right_projected_carried_equation_readout,
        pullback_chi_right_projected_carried_equation_readout_type, carried, whiskered, lifted,
        lifted_m, lifted_comp, transported, bridge.
      rewrite composite_shape.
      unfold posted, posted_prefix, base, middle, prefix, m, k, r.
      rewrite first_shape, carrier_lift_shape.
      unfold h, z, B. rewrite !signature_shape.
      unfold point_args.
      exact (carried_replacement_typed v s E X p V u a ell WP (Read.h v s S X t G) (Read.z v s S X t G)
        (Read.m v s S X t G) (Read.k v s S X t G) (Read.r v s S X t G) Σ Γ
        registry Et Xt pt Vt ut atype ellt signed point_fields).
      * intro at_composite.
        unfold pullback_chi_right_projected_equation_normalization, pullback_chi_right_projected_equation_normalization_type.
        assert (fmap : derivable Σ (j_tm Γ (if at_composite then f else leg) (mapT WP B))).
        { destruct at_composite; assumption. }
        exact (precompose_cone_normalization_data_typed v s WP B E X V (if at_composite then f else leg)
          p u a ell h z m k r Σ Γ registry Wt Bt Et Xt Vt fmap pt ut atype ellt ht zt mt kt rt).
Qed.

Theorem pullback_chi_right_projected_equation_return_typed Σ Γ :
  definitions_ok Σ -> derivable Σ (j_tm Γ S star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ t (mapT S X)) ->
  Forall (derivable Σ) (families_ok Γ [Fibration X v s G]) ->
  derivable Σ (j_tm Γ pullback_chi_right_projected_equation_return
    pullback_chi_right_projected_equation_return_type).
Proof.
  intros registry St Xt tt family.
  exact (Logic.proj1 (projected_equation_return_data_typed Σ Γ registry St Xt tt family)).
Qed.

Theorem pullback_chi_right_projected_equation_reassociation_typed Σ Γ :
  definitions_ok Σ -> derivable Σ (j_tm Γ S star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ t (mapT S X)) ->
  Forall (derivable Σ) (families_ok Γ [Fibration X v s G]) ->
  derivable Σ (j_tm Γ pullback_chi_right_projected_equation_reassociation
    pullback_chi_right_projected_equation_reassociation_type).
Proof.
  intros registry St Xt tt family.
  exact (Logic.proj1 (Logic.proj2 (projected_equation_return_data_typed Σ Γ registry St Xt tt family))).
Qed.

Theorem pullback_chi_right_projected_carried_equation_readout_typed Σ Γ :
  definitions_ok Σ -> derivable Σ (j_tm Γ S star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ t (mapT S X)) ->
  Forall (derivable Σ) (families_ok Γ [Fibration X v s G]) ->
  derivable Σ (j_tm Γ pullback_chi_right_projected_carried_equation_readout
    pullback_chi_right_projected_carried_equation_readout_type).
Proof.
  intros registry St Xt tt family.
  exact (Logic.proj1 (Logic.proj2 (Logic.proj2 (projected_equation_return_data_typed Σ Γ registry St Xt tt family)))).
Qed.
Theorem pullback_chi_right_projected_equation_normalization_typed Σ Γ at_composite :
  definitions_ok Σ -> derivable Σ (j_tm Γ S star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ t (mapT S X)) ->
  Forall (derivable Σ) (families_ok Γ [Fibration X v s G]) ->
  derivable Σ (j_tm Γ (pullback_chi_right_projected_equation_normalization at_composite)
    (pullback_chi_right_projected_equation_normalization_type at_composite)).
Proof.
  intros registry St Xt tt family.
  exact (Logic.proj2 (Logic.proj2 (Logic.proj2
    (projected_equation_return_data_typed Σ Γ registry St Xt tt family))) at_composite).
Qed.
End Readout.
