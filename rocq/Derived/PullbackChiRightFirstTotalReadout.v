(* Read the first total arrow through the right projected roundtrip. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ConeProjectionFormation TermFormation MorphismTelescopeFormation FibrationCommaFormation PullbackMorphismFormation SelfPullPasteFormation PullbackSquarePastingLaws DirectedArrowRebasePasting DirectedArrowEquality FibrationUnaryWhiskering CanonicalCylinderPostcomposition ContractionReflexivityTyping
  CylinderEvaluationPostcomposition JudgmentPresentations LiftCarrierFormation Presupposition
  ProductProjectionTyping PullbackEndpointProjectionPasting PullbackLiftTotalArrow
  ResidualFormation RestrictedLiftProjection ResultTypeFormation SelfPullSupportingCoherences UnaryArrowTransport.
From CaTTExp.Derived Require Import ChiRightRestrictionPoint ChiForwardNaturality ChiRightRestrictionNaturality ChiRightConeTyping ChiConeStructures ChiRightFirstArrowReadout DirectedArrowAtEqualMap
  FamilyChiTriangleArrows PullbackChiBaseSquareCoordinates PullbackChiRightProjectedRoundtrip PullbackChiRightProjection
  PullbackChiRightRoundtripBaseArrow.

Module Arrow := PullbackChiRightRoundtripBaseArrow.
Module Project := PullbackChiRightProjection.
Module Triangle := FamilyChiTriangleArrows.ChiTriangleArrowPasting.
Import ListNotations.

Local Opaque thenm postc glue pre.
Section Readout.
Context (v : sign) (s : side) (S X t : tm) (G : list tm).
Local Definition E := Project.E G.
Local Definition V := Project.V v s S X t G.
Local Definition p := Project.p G.
Local Definition u := Project.uE v s S X t G.
Local Definition a := Project.aE v s S X t G.
Local Definition ell := Project.ellE v s S X t G.
Local Definition W := Arrow.W v s S X t G.
Local Definition h := Arrow.h v s S X t G.
Local Definition z := Project.zE v s S X t G.
Local Definition m := pullback_chi_right_projected_arrow v s S X t G.
Local Definition k := pullback_chi_right_projected_base v s S X t G.
Local Definition r := pullback_chi_right_projected_equation v s S X t G.
Local Definition R := Project.projected_right_signature v s S X t G.
Local Definition B := gen R 0.
Local Definition i := Arrow.composite v s S X t G.
Local Definition leg := pullback_chi_right_projection v s S X t G.
Local Definition f := thenm W W B i leg.
Local Definition source := thenm B V E (gen R 1) u.
Local Definition target := gen R 2.
Local Definition old := thenm W V E h u.
Local Definition eta := gen R 3.
Local Definition start := thenm W B E leg source.
Local Definition flat := thenm W V E (thenm W B V leg (gen R 1)) u.
Local Definition comma_beta := right_first_arrow_coordinate_beta v s E X p V u a ell W h z m k r.
Local Definition total_beta := right_first_arrow_total_beta v s E X p V u a ell W h z m k r.
Local Definition source_path :=
  glue (mH W E) [start;flat;old]
    [(1,0,assoc3 W B V E leg (gen R 1) u);
      (1,2,PullbackEndpointProjectionPasting.post_path W V E u (thenm W B V leg (gen R 1)) h comma_beta)] 0 2.
Local Definition moved := right_first_arrow_moved v s E X p V u a ell W h z m k r.
Local Definition readout := right_first_arrow_normalized v s E X p V u a ell W h z m k r.
Local Definition beta := pullback_chi_right_projected_roundtrip v s S X t G.
Definition pullback_chi_right_first_total_prefixed :=
  Triangle.chi_triangle_reassociated_arrow v s W W B E i leg source target moved.
Definition pullback_chi_right_first_total_compared :=
  directed_arrow_at_equal_map v s W B E f leg source target old z m source_path total_beta beta.
Local Definition prefixed_compare :=
  Triangle.chi_triangle_arrow_pasting v s W W B E i leg source target eta moved readout.
Local Definition right_compare :=
  directed_arrow_at_equal_map_comparison v s W B E f leg source target old z eta m source_path total_beta beta readout.
Local Definition result_source := thenm W B E f source.
Local Definition result_target := thenm W B E f target.
Local Definition raw := FibrationUnaryWhiskering.pre_lift_cell v s W B E f source target eta.
Definition pullback_chi_right_first_total_readout :=
  RestrictedLiftProjection.eq_chain v s W E result_source result_target pullback_chi_right_first_total_prefixed
    raw pullback_chi_right_first_total_compared
    (DirectedArrowEquality.directed_arrow_equality_reverse v s W E result_source result_target
      raw pullback_chi_right_first_total_prefixed prefixed_compare) right_compare.
Definition pullback_chi_right_first_total_readout_type :=
  eqT (arrv v s W E result_source result_target)
    pullback_chi_right_first_total_prefixed pullback_chi_right_first_total_compared.

Local Definition first_part := LaxCommaTransport.part v s V E u W h z m 1.
Local Definition first_args := [leg; B].
Local Definition first_cell := lft R [r;k;m;z;h;W] 1.

Local Lemma source_shape :
  pasted_pullback_leg W B V E leg (gen R 1) u (carried_ first_part first_args) h first_cell
    (drop_ first_part first_args) = source_path.
Proof. reflexivity. Qed.

Local Lemma moved_shape :
  moved = PullbackLiftTotalArrow.move_lift_leg v s W E old z start (thenm W B E leg target)
    source_path total_beta m.
Proof. reflexivity. Qed.

Definition pullback_chi_right_first_total_raw_type :=
  eqT (arrv v s W E result_source result_target) raw pullback_chi_right_first_total_compared.

Local Lemma pullback_chi_right_first_total_readout_data_typed Σ Γ :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ S star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ t (mapT S X)) ->
  Forall (derivable Σ) (families_ok Γ [Fibration X v s G]) ->
  derivable Σ (j_tm Γ pullback_chi_right_first_total_readout pullback_chi_right_first_total_readout_type) /\
  derivable Σ (j_tm Γ right_compare pullback_chi_right_first_total_raw_type) /\
  derivable Σ (j_tm Γ source_path (eqm W E start old)) /\
  derivable Σ (j_tm Γ total_beta (eqm W E (thenm W B E leg target) z)).
Proof.
  intros registry St Xt tt family.
  destruct (pullback_chi_right_projection_coordinates_typed v s S X t G Σ Γ registry St Xt tt family)
    as (mt & _ & _ & leg_t).
  destruct (Logic.proj1 (maps_formation_iff Σ Γ [W] B)
    (Logic.proj2 (term_presupposition _ _ _ _ registry leg_t))) as (_ & Bt & Ws).
  pose proof (Forall_inv Ws) as Wt.
  pose proof (pullback_chi_right_projected_roundtrip_typed v s S X t G Σ Γ registry St Xt tt family) as return_t.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry return_t)) as return_type.
  apply typed_cell_endpoints in return_type as [f_t _].
  destruct (base_square_coordinate_inputs v s S X t G false true Σ Γ registry St Xt tt family)
    as (_ & Jt & _ & _ & invt & _).
  destruct (base_square_coordinate_inputs v s S X t G true true Σ Γ registry St Xt tt family)
    as (_ & _ & _ & _ & fwdt & _).
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Jt Wt invt fwdt) as i_t.
  destruct (Project.right_projection_frame_typed v s S X t G Σ Γ registry St Xt tt family)
    as (Et & _ & _ & pt & _ & Vt & _ & _ & _ & ut & atype & ellt & _).
  pose proof leg_t as lifted.
  change (derivable Σ (j_tm Γ (lft R [r;k;m;z;h;W] 0) (mapT W B))) in lifted.
  apply term_derivation_iff in lifted as (ps & row & premises).
  destruct (lift_rule_inputs _ _ _ _ _ _ _ row premises) as (_ & _ & signed & fields).
  pose proof (right_first_arrow_normalized_typed v s E X p V u a ell W h z m k r
    Σ Γ registry Vt Et ut signed fields) as normalized.
  destruct normalized as (comma_t & total_t & readout_t).
  destruct (read_right_cone Σ Γ v s E X p V u a ell W h z m k r fields) as (left_fields & _).
  destruct (read_left_cone Σ Γ v s E V u W h z m left_fields) as (_ & ht & zt & _).
  pose proof (generated_structure_typed Σ Γ Last (entries R) signed) as gen_fields.
  assert (R_shape : R = Rsg v s E X p V u a ell) by reflexivity.
  assert (shape : Sg Last (entries R) = R) by (rewrite R_shape, ChiConeStructures.right_cone_shape; reflexivity).
  rewrite shape in gen_fields.
  assert (gen_shape : gens R = [gen R 5;gen R 4;gen R 3;gen R 2;gen R 1;gen R 0]).
  { assert (width : sg_size R = 6) by (rewrite R_shape; apply (Logic.proj1 (ChiRightRestrictionNaturality.right_cone_widths _ _ _ _ _ _ _ _ _))).
    unfold gens. now rewrite width. }
  rewrite gen_shape in gen_fields.
  destruct (read_right_cone Σ Γ v s E X p V u a ell B (gen R 1) target eta (gen R 4) (gen R 5) gen_fields)
    as (gen_left & _).
  destruct (read_left_cone Σ Γ v s E V u B (gen R 1) target eta gen_left) as (_ & d1t & target_t & eta_t).
  pose proof (thenm_typed _ _ _ _ _ _ _ Bt Vt Et d1t ut) as source_t.
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Vt Et ht ut) as old_t.
  pose proof (ChiRightFirstArrowReadout.component_typed v s E X p V u a ell W h z m k r
    Σ Γ 1 ltac:(Lia.lia) leg_t) as component.
  rewrite ChiRightFirstArrowReadout.first_shape in component.
  destruct (pull_first_part_drop_typed Σ Γ V E (var 0) W h z (var 0) B leg
    registry Vt Wt ht Bt leg_t) as (carried_t & drop_t).
  pose proof (pasted_pullback_leg_comparison_typed Σ Γ W B V E leg (gen R 1) u (carried_ first_part first_args) h first_cell (drop_ first_part first_args)
    Wt Bt Vt Et leg_t d1t ut carried_t ht component drop_t) as source_comparison.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry source_comparison)) as source_comparison_type.
  destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ source_comparison_type) as (_ & _ & source_path_t & _).
  pose proof (Triangle.chi_triangle_arrow_pasting_typed v s W W B E i leg source target eta moved readout
    Σ Γ registry Wt Wt Bt Et i_t leg_t source_t target_t eta_t readout_t) as prefixed_t.
  assert (readout_shape_t : derivable Σ (j_tm Γ readout
    (eqT (arrv v s W E start (thenm W B E leg target))
      (pre_lift_cell v s W B E leg source target eta)
      (PullbackLiftTotalArrow.move_lift_leg v s W E old z start (thenm W B E leg target)
        source_path total_beta m)))).
  { rewrite <- moved_shape. exact readout_t. }
  rewrite source_shape in source_path_t.
  pose proof (directed_arrow_at_equal_map_comparison_typed v s W B E f leg source target old z eta m
    source_path total_beta beta readout Σ Γ registry Wt Bt Et f_t leg_t source_t target_t old_t zt
    eta_t mt source_path_t total_t return_t readout_shape_t) as right_t.
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Bt Et f_t source_t) as result_source_t.
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Bt Et f_t target_t) as result_target_t.
  pose proof (directed_arrow_reverse_typed Σ Γ v s W E result_source result_target raw pullback_chi_right_first_total_prefixed
    prefixed_compare registry Wt Et result_source_t result_target_t prefixed_t) as reverse_t.
  split; [|exact (conj right_t (conj source_path_t total_t))].
  exact (RestrictedLiftProjection.chain_typed_from_equations v s W Σ Γ E result_source result_target
    pullback_chi_right_first_total_prefixed raw pullback_chi_right_first_total_compared _ right_compare
    registry Wt Et result_source_t result_target_t reverse_t right_t).
Qed.
Theorem pullback_chi_right_first_total_readout_typed Σ Γ :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ S star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ t (mapT S X)) ->
  Forall (derivable Σ) (families_ok Γ [Fibration X v s G]) ->
  derivable Σ (j_tm Γ pullback_chi_right_first_total_readout pullback_chi_right_first_total_readout_type).
Proof.
  intros registry St Xt tt family.
  exact (Logic.proj1 (pullback_chi_right_first_total_readout_data_typed Σ Γ registry St Xt tt family)).
Qed.

Theorem pullback_chi_right_first_total_raw_typed Σ Γ :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ S star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ t (mapT S X)) ->
  Forall (derivable Σ) (families_ok Γ [Fibration X v s G]) ->
  derivable Σ (j_tm Γ right_compare pullback_chi_right_first_total_raw_type).
Proof.
  intros registry St Xt tt family.
  exact (Logic.proj1 (Logic.proj2 (pullback_chi_right_first_total_readout_data_typed Σ Γ registry St Xt tt family))).
Qed.
Theorem pullback_chi_right_first_total_projection_paths_typed Σ Γ :
  definitions_ok Σ -> derivable Σ (j_tm Γ S star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ t (mapT S X)) ->
  Forall (derivable Σ) (families_ok Γ [Fibration X v s G]) ->
  derivable Σ (j_tm Γ source_path (eqm W E start old)) /\
  derivable Σ (j_tm Γ total_beta (eqm W E (thenm W B E leg target) z)).
Proof.
  intros registry St Xt tt family.
  exact (Logic.proj2 (Logic.proj2 (pullback_chi_right_first_total_readout_data_typed Σ Γ registry St Xt tt family))).
Qed.
End Readout.
