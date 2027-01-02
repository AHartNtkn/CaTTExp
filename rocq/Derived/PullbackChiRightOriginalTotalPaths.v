(* Compare the projected E-arrow endpoints with those of the original E leg. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ContractionReflexivityTyping CylinderEvaluationPostcomposition JudgmentPresentations
  LiftCarrierFormation Presupposition ProductProjectionTyping PullbackChiPrefixProjection ResidualFormation ResultTypeFormation.
From CaTTExp.Derived Require Import ChiRightCanonicalCoordinate ChiRightCanonicalTotalCoordinate
  PullbackChiBaseSquares PullbackChiInverseTriangleCoordinates PullbackChiRightFirstTotalReadout
  PullbackChiRightProjectedRoundtripTotal PullbackChiRightProjection PullbackChiRightTotalArrowEndpoints
  PullbackChiRoundtripCoordinates RoundtripCoordinatePosting RightBaseArrowEndpointPasting RightTotalArrowEndpointPasting RightTotalArrowSourcePasting.
Module Read := PullbackChiRightFirstTotalReadout.
Module Endp := PullbackChiRightTotalArrowEndpoints.
Module Project := PullbackChiRightProjection.
Module Base := PullbackChiBaseSquares.
Module Total := PullbackChiRightProjectedRoundtripTotal.
Module Raw := PullbackChiRoundtripCoordinates.
Import ListNotations.
Local Opaque thenm postc glue pre.

Section Paths.
Context (v : sign) (s : side) (S X t : tm) (G : list tm).
Local Definition W := Read.W v s S X t G.
Local Definition V := Read.V v s S X t G.
Local Definition U := Project.U S X t G.
Local Definition E := Read.E G.
Local Definition B := Read.B v s S X t G.
Local Definition h := Read.h v s S X t G.
Local Definition z := Project.z v s S X t G.
Local Definition e := Project.e S X t G.
Local Definition u := Project.u v s S X t G.
Local Definition uE := Read.u v s S X t G.
Local Definition cmp := Project.source_beta v s S X t G.
Local Definition composite := Read.i v s S X t G.
Local Definition leg := Read.leg v s S X t G.
Local Definition pi := gen (Read.R v s S X t G) 1.
Local Definition pi2 := gen (Read.R v s S X t G) 2.
Local Definition beta_h := Read.comma_beta v s S X t G.
Local Definition beta_z := Read.total_beta v s S X t G.
Local Definition comma := pullback_chi_roundtrip_coordinate v s S X t G false true.
Local Definition full_source := thenm W U E (thenm W V U h u) e.
Local Definition full_target := Read.z v s S X t G.
Local Definition projected_source := Read.old v s S X t G.
Local Definition projected_target := full_target.
Local Definition under x := thenm W W E composite x.
Local Definition source_shift := pullback_chi_source_change W V U E h u uE e cmp.
Local Definition target_shift := reflT (mapT W E) full_target.
Local Definition flat_source := Read.result_source v s S X t G.
Local Definition flat_target := Read.result_target v s S X t G.
Local Definition initial_source := RightTotalArrowSourcePasting.before W W B V U E composite leg pi u e h beta_h uE cmp.
Local Definition initial_target := RightTotalArrowEndpointPasting.before W W B E composite leg pi2 full_target beta_z.
Local Definition ret_source := pullback_chi_right_total_arrow_source_path v s S X t G.
Local Definition ret_target := pullback_chi_right_total_arrow_target_path v s S X t G.
Definition pullback_chi_right_original_total_source_path :=
  base_arrow_source_return_path W W V U E composite u e h h comma.
Definition pullback_chi_right_original_total_target_path := Total.posted_roundtrip v s S X t G.

Definition pullback_chi_right_original_total_source :=
  total_arrow_source_pasting W W B V U E composite leg pi u e h h beta_h comma uE cmp
    (Endp.natural_br v s S X t G) (Endp.adjust_br v s S X t G).
Definition pullback_chi_right_original_total_target :=
  total_arrow_target_pasting W W B E composite leg pi2 full_target full_target beta_z
    pullback_chi_right_original_total_target_path (Endp.natural_target v s S X t G) (Endp.adj_target v s S X t G).
Definition pullback_chi_right_original_total_source_type :=
  eqq W E flat_source full_source
    (cylinder_endpoint_chain W E flat_source (under full_source) full_source initial_source pullback_chi_right_original_total_source_path)
    (cylinder_endpoint_chain W E flat_source projected_source full_source ret_source source_shift).
Definition pullback_chi_right_original_total_target_type :=
  eqq W E flat_target full_target
    (cylinder_endpoint_chain W E flat_target (under full_target) full_target initial_target pullback_chi_right_original_total_target_path)
    (cylinder_endpoint_chain W E flat_target full_target full_target ret_target target_shift).

Local Lemma source_form :
  total_arrow_source_pasting_type W W B V U E composite leg pi u e h h beta_h comma uE cmp
    (Endp.natural_br v s S X t G) = pullback_chi_right_original_total_source_type.
Proof. reflexivity. Qed.
Local Lemma target_form :
  total_arrow_target_pasting_type W W B E composite leg pi2 full_target full_target beta_z
    pullback_chi_right_original_total_target_path (Endp.natural_target v s S X t G) =
  pullback_chi_right_original_total_target_type.
Proof. reflexivity. Qed.
Theorem pullback_chi_right_original_total_paths_typed Σ Γ :
  definitions_ok Σ -> derivable Σ (j_tm Γ S star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ t (mapT S X)) ->
  Forall (derivable Σ) (families_ok Γ [Fibration X v s G]) ->
  derivable Σ (j_tm Γ pullback_chi_right_original_total_source pullback_chi_right_original_total_source_type) /\
  derivable Σ (j_tm Γ pullback_chi_right_original_total_target pullback_chi_right_original_total_target_type).
Proof.
  intros registry St Xt tt family.
  destruct (Project.right_projection_frame_typed v s S X t G Σ Γ registry St Xt tt family)
    as (Et & _ & _ & _ & _ & Vt & ut & _ & _ & uEt & _ & _ & cmpt & _).
  destruct (PullbackChiLeftProjection.pullback_chi_left_projection_frame_typed v s S X t G Σ Γ registry St Xt tt family)
    as (Ut & _ & _ & _ & _ & et & _).
  destruct (PullbackChiInverseTriangleCoordinates.inverse_triangle_coordinate_data_typed v s S X t G true Σ Γ registry St Xt tt family)
    as (Wt & _ & Bt & _ & _ & _ & legt & pi_t & _ & ht & _ & _ & _).
  destruct (PullbackChiInverseTriangleCoordinates.inverse_triangle_coordinate_data_typed v s S X t G false Σ Γ registry St Xt tt family)
    as (_ & _ & _ & _ & _ & _ & _ & pi2_t & _ & zEt & _ & _ & _).
  pose proof (PullbackChiInverse.pullback_chi_inverse_typed v s S X t G Σ Γ registry St Xt tt family) as it.
  pose proof (PullbackChiLeftProjection.pulled_chi_forward_typed Σ Γ v s S X t G registry St Xt tt family) as ft.
  destruct (Logic.proj1 (maps_formation_iff Σ Γ [W] (Raw.A v s S X t G))
    (Logic.proj2 (term_presupposition _ _ _ _ registry it))) as (_ & Jt & _).
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Jt Wt it ft) as composite_t.
  pose proof (pullback_chi_roundtrip_coordinate_typed v s S X t G Σ Γ false true registry St Xt tt family) as comma_t.
  destruct (pullback_chi_coordinate_betas_typed v s S X t G Σ Γ false registry St Xt tt family) as [fct ict].
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry fct)) as fct_type.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry ict)) as ict_type.
  apply typed_cell_endpoints in fct_type as [_ coord_lt].
  apply typed_cell_endpoints in ict_type as [_ coord_rt].
  pose proof (roundtrip_coordinate_posting_typed Σ Γ W (Raw.A v s S X t G) W U E
    (Raw.g v s S X t G) (Raw.f v s S X t G) (Raw.r v s S X t G false) (Raw.p v s S X t G false)
    (Raw.r v s S X t G false) e (Raw.inverse_coordinate v s S X t G false) (Raw.forward_coordinate v s S X t G false)
    Wt Jt Wt Ut Et it ft coord_rt coord_lt coord_rt et ict fct) as posting.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry posting)) as posting_form.
  destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ posting_form) as (_ & _ & post_t & _).
  pose proof legt as carrier.
  change (derivable Σ (j_tm Γ (lft (Read.R v s S X t G)
    [Read.r v s S X t G;Read.k v s S X t G;Read.m v s S X t G;full_target;h;W] 0) (mapT W B))) in carrier.
  apply term_derivation_iff in carrier as (ps & rule & proofs).
  destruct (lift_rule_inputs _ _ _ _ _ _ _ rule proofs) as (_ & _ & sig & fields).
  pose proof (right_canonical_coordinate_comparison_typed v s E X (Read.p G) V uE
    (Read.a v s S X t G) (Read.ell v s S X t G) W h full_target
    (Read.m v s S X t G) (Read.k v s S X t G) (Read.r v s S X t G)
    Σ Γ registry Vt sig fields) as eq_h.
  pose proof (right_canonical_total_coordinate_typed v s E X (Read.p G) V uE
    (Read.a v s S X t G) (Read.ell v s S X t G) W h full_target
    (Read.m v s S X t G) (Read.k v s S X t G) (Read.r v s S X t G)
    Σ Γ registry Vt Et sig fields) as eq_z.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry eq_h)) as eq_ht.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry eq_z)) as eq_zt.
  destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ eq_ht) as (_ & natural_ht & beta_ht & _).
  destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ eq_zt) as (_ & natural_zt & beta_zt & _).
  split.
  - rewrite <- source_form.
    exact (total_arrow_source_pasting_typed Σ Γ W W B V U E composite leg pi u e h h beta_h comma uE cmp
      (Endp.natural_br v s S X t G) (Endp.adjust_br v s S X t G)
      Wt Wt Bt Vt Ut Et composite_t legt pi_t ut et ht ht beta_ht comma_t uEt cmpt natural_ht eq_h).
  - rewrite <- target_form.
    exact (total_arrow_target_pasting_typed Σ Γ W W B E composite leg pi2 full_target full_target beta_z
      pullback_chi_right_original_total_target_path (Endp.natural_target v s S X t G) (Endp.adj_target v s S X t G)
      Wt Wt Bt Et composite_t legt pi2_t zEt zEt beta_zt post_t natural_zt eq_z).
Qed.
End Paths.
