(* The E leg of the first directed arrow returns along its original coordinate paths. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CanonicalCylinderEndpointCancellation ContractionReflexivityTyping CylinderEvaluationPostcomposition DirectedArrowEquality DirectedArrowRebasePasting
  DirectedLiftTransportComposition FibrationUnaryWhiskering LaxCommaProjectionTransport Presupposition ProductProjectionTyping PullbackLiftTotalArrow
  ResidualFormation RestrictedLiftProjection ResultTypeFormation SelfPullSupportingCoherences.
From CaTTExp.Derived Require Import ChiRightFirstArrowReadout PullbackChiInverseTriangleCoordinates PullbackChiRightFirstTotalReadout PullbackChiRightOriginalTotalPaths
  PullbackChiRightFields PullbackChiRightProjection PullbackChiRightTotalArrowReturn RightBaseArrowReturnTransport.
Module Read := PullbackChiRightFirstTotalReadout.
Module Paths := PullbackChiRightOriginalTotalPaths.
Module Transport := RightBaseArrowReturnTransport.
Module Project := PullbackChiRightProjection.
Local Opaque thenm postc glue pre PullbackLiftTotalArrow.move_lift_leg.
Section Return.
Context (v : sign) (s : side) (S X t : tm) (G : list tm).
Local Definition W := Read.W v s S X t G.
Local Definition V := Read.V v s S X t G.
Local Definition E := Read.E G.
Local Definition U := Project.U S X t G.
Local Definition e := Project.e S X t G.
Local Definition B := Read.B v s S X t G.
Local Definition f := Read.i v s S X t G.
Local Definition leg := Read.leg v s S X t G.
Local Definition h := Read.h v s S X t G.
Local Definition z := Project.z v s S X t G.
Local Definition u := Project.u v s S X t G.
Local Definition hor := thenm W V U h u.
Local Definition a := Paths.full_source v s S X t G.
Local Definition b := Paths.full_target v s S X t G.
Local Definition A := Paths.projected_source v s S X t G.
Local Definition B0 := Paths.projected_target v s S X t G.
Local Definition C := Read.start v s S X t G.
Local Definition D := thenm W B E leg (Read.target v s S X t G).
Local Definition x := Read.result_source v s S X t G.
Local Definition y := Read.result_target v s S X t G.
Local Definition under t0 := thenm W W E f t0.
Local Definition l := Paths.source_shift v s S X t G.
Local Definition r := Paths.target_shift v s S X t G.
Local Definition lc := Read.source_path v s S X t G.
Local Definition rc := Read.total_beta v s S X t G.
Local Definition al := assoc3 W W B E f leg (Read.source v s S X t G).
Local Definition ar := assoc3 W W B E f leg (Read.target v s S X t G).
Local Definition init_l := Paths.initial_source v s S X t G.
Local Definition init_r := Paths.initial_target v s S X t G.
Local Definition ret_l := Paths.ret_source v s S X t G.
Local Definition ret_r := Paths.ret_target v s S X t G.
Local Definition final_l := cylinder_endpoint_chain W E x A a ret_l l.
Local Definition final_r := cylinder_endpoint_chain W E y B0 b ret_r r.
Local Definition actual_l := pullback_chi_right_original_total_source_path v s S X t G.
Local Definition actual_r := pullback_chi_right_original_total_target_path v s S X t G.
Local Definition original := post_lift_cell v s W U E hor z (Project.m v s S X t G) e.
Local Definition pre0 := pre_lift_cell v s W W E f a b original.
Local Definition raw := Read.raw v s S X t G.
Local Definition prefixed := pullback_chi_right_first_total_prefixed v s S X t G.
Local Definition compared := pullback_chi_right_first_total_compared v s S X t G.
Local Definition move := PullbackLiftTotalArrow.move_lift_leg v s W E.
Local Definition left := move (under a) (under b) x y init_l init_r pre0.
Local Definition right := move a b x y final_l final_r original.
Local Definition read := RightBaseArrowReturnTransport.prefixed_three_moves v s W W E f a b A B0 C D x y l r lc rc al ar original.
Local Definition chain := directed_arrow_equality_chain v s W E x y.
Local Definition reverse := directed_arrow_equality_reverse v s W E x y.
Local Definition prefix := chain left prefixed raw (reverse prefixed left read)
  (chain prefixed compared raw (pullback_chi_right_first_total_readout v s S X t G)
    (reverse raw compared (Read.right_compare v s S X t G))).
Local Definition projected_result := PullbackChiRightTotalArrowReturn.moved v s S X t G.
Local Definition regroup := lift_endpoint_transport_composition v s W E a b A B0 x y original l r ret_l ret_r.
Local Definition equation :=
  chain left raw right prefix
    (chain raw projected_result right (pullback_chi_right_total_arrow_return v s S X t G) regroup).

Definition pullback_chi_right_original_total_return :=
  Transport.Cancel.return_transport v s W E x y (under a) (under b) a b
    init_l init_r final_l final_r actual_l actual_r pre0 original
    (pullback_chi_right_original_total_source v s S X t G)
    (pullback_chi_right_original_total_target v s S X t G) equation.
Definition pullback_chi_right_original_total_return_type :=
  eqT (arrv v s W E (under a) (under b)) pre0 (move a b (under a) (under b) actual_l actual_r original).

Local Lemma prefixed_shape :
  Transport.legacy v s W W E f a b A B0 C D x y l r lc rc al ar original = prefixed.
Proof. reflexivity.
Qed.
Theorem pullback_chi_right_original_total_return_typed Σ Γ :
  definitions_ok Σ -> derivable Σ (j_tm Γ S star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ t (mapT S X)) ->
  Forall (derivable Σ) (families_ok Γ [Fibration X v s G]) ->
  derivable Σ (j_tm Γ pullback_chi_right_original_total_return pullback_chi_right_original_total_return_type).
Proof.
  intros registry St Xt tt family.
  destruct (pullback_chi_right_original_total_paths_typed v s S X t G Σ Γ registry St Xt tt family) as [source_t target_t].
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry source_t)) as source_form.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry target_t)) as target_form.
  destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ source_form) as (x_type & source_under_t & final_lt & _).
  destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ target_form) as (y_type & target_under_t & final_rt & _).
  apply typed_cell_endpoints in x_type as [xt atype].
  apply typed_cell_endpoints in y_type as [yt btype].
  destruct (CanonicalCylinderEndpointCancellation.chain_inputs_typed Σ Γ W E x (under a) a init_l actual_l source_under_t)
    as [ilt alt].
  destruct (CanonicalCylinderEndpointCancellation.chain_inputs_typed Σ Γ W E y (under b) b init_r actual_r target_under_t)
    as [irt art].
  destruct (CanonicalCylinderEndpointCancellation.chain_inputs_typed Σ Γ W E x A a ret_l l final_lt) as [rlt lt].
  destruct (CanonicalCylinderEndpointCancellation.chain_inputs_typed Σ Γ W E y B0 b ret_r r final_rt) as [rrt rt].
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry lt)) as l_type.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry rt)) as r_type.
  apply typed_cell_endpoints in l_type as [At _].
  apply typed_cell_endpoints in r_type as [B0t _].
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry ilt)) as il_type.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry irt)) as ir_type.
  apply typed_cell_endpoints in il_type as [_ under_at].
  apply typed_cell_endpoints in ir_type as [_ under_bt].
  destruct (pullback_chi_right_fields_typed v s S X t G Σ Γ registry St Xt tt family) as (Wt & ht & zt & mt & _).
  destruct (Project.right_projection_frame_typed v s S X t G Σ Γ registry St Xt tt family)
    as (Et & _ & _ & _ & _ & Vt & ut & _).
  destruct (PullbackChiLeftProjection.pullback_chi_left_projection_frame_typed v s S X t G Σ Γ registry St Xt tt family)
    as (Ut & _ & _ & _ & _ & et & _).
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Vt Ut ht ut) as hor_t.
  pose proof (post_lift_cell_typed Σ Γ v s W U E hor z (Project.m v s S X t G) e registry Wt Ut Et hor_t zt mt et) as original_t.
  pose proof (PullbackChiInverse.pullback_chi_inverse_typed v s S X t G Σ Γ registry St Xt tt family) as it.
  pose proof (PullbackChiLeftProjection.pulled_chi_forward_typed Σ Γ v s S X t G registry St Xt tt family) as ft.
  destruct (Logic.proj1 (maps_formation_iff Σ Γ [W] (PullbackChiRoundtripCoordinates.A v s S X t G))
    (Logic.proj2 (term_presupposition _ _ _ _ registry it))) as (_ & Jt & _).
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Jt Wt it ft) as f_t.
  pose proof (pre_lift_cell_typed Σ Γ v s W W E f a b original registry Wt Wt Et f_t atype btype original_t) as pre_t.
  pose proof (Read.pullback_chi_right_first_total_readout_typed v s S X t G Σ Γ registry St Xt tt family) as reads.
  pose proof (Read.pullback_chi_right_first_total_raw_typed v s S X t G Σ Γ registry St Xt tt family) as reads_raw.
  pose proof (pullback_chi_right_total_arrow_return_typed v s S X t G Σ Γ registry St Xt tt family) as normalized.
  destruct (PullbackChiInverseTriangleCoordinates.inverse_triangle_coordinate_data_typed v s S X t G true Σ Γ registry St Xt tt family)
    as (_ & _ & Bt & _ & _ & _ & legt & hpi_t & _ & _ & _ & _ & _).
  destruct (PullbackChiInverseTriangleCoordinates.inverse_triangle_coordinate_data_typed v s S X t G false Σ Γ registry St Xt tt family)
    as (_ & _ & _ & _ & _ & _ & _ & pi2_t & _ & _ & _ & _ & _).
  destruct (Project.right_projection_frame_typed v s S X t G Σ Γ registry St Xt tt family)
    as (_ & _ & _ & _ & _ & _ & _ & _ & _ & uEt & _).
  pose proof (thenm_typed _ _ _ _ _ _ _ Bt Vt Et hpi_t uEt) as src_t.
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Bt Et legt src_t) as Ct.
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Bt Et legt pi2_t) as Dt.
  pose proof (assoc3_typed Σ Γ W W B E f leg (Read.source v s S X t G) Wt Wt Bt Et f_t legt src_t) as alt_assoc.
  pose proof (assoc3_typed Σ Γ W W B E f leg (Read.target v s S X t G) Wt Wt Bt Et f_t legt pi2_t) as art_assoc.
  destruct (Read.pullback_chi_right_first_total_projection_paths_typed v s S X t G Σ Γ registry St Xt tt family) as [lct rct].
  pose proof (Transport.prefixed_three_moves_typed Σ Γ v s W W E f a b A B0 C D x y l r lc rc al ar original
    Wt Wt Et f_t atype btype At B0t Ct Dt xt yt lt rt lct rct alt_assoc art_assoc original_t) as prefix_read.
  unfold Transport.prefixed_three_moves_type in prefix_read. rewrite prefixed_shape in prefix_read.
  pose proof (directed_arrow_reverse_typed Σ Γ v s W E x y prefixed left read
    registry Wt Et xt yt prefix_read) as read_back.
  pose proof (directed_arrow_reverse_typed Σ Γ v s W E x y raw compared (Read.right_compare v s S X t G)
    registry Wt Et xt yt reads_raw) as right_back.
  pose proof (RestrictedLiftProjection.chain_typed_from_equations v s W Σ Γ E x y prefixed compared raw _ _
    registry Wt Et xt yt reads right_back) as prefix_raw.
  pose proof (RestrictedLiftProjection.chain_typed_from_equations v s W Σ Γ E x y left prefixed raw _ _
    registry Wt Et xt yt read_back prefix_raw) as left_raw.
  pose proof (lift_endpoint_transport_composition_typed Σ Γ v s W E a b A B0 x y original l r ret_l ret_r
    Wt Et atype btype At B0t xt yt original_t lt rt rlt rrt) as regroup_t.
  change (derivable Σ (j_tm Γ regroup (eqT (arrv v s W E x y) projected_result right))) in regroup_t.
  pose proof (RestrictedLiftProjection.chain_typed_from_equations v s W Σ Γ E x y raw projected_result right _ _
    registry Wt Et xt yt normalized regroup_t) as raw_right.
  pose proof (RestrictedLiftProjection.chain_typed_from_equations v s W Σ Γ E x y left raw right _ _
    registry Wt Et xt yt left_raw raw_right) as equation_t.
  exact (Transport.Cancel.return_transport_typed v s W E x y (under a) (under b) a b
    init_l init_r final_l final_r actual_l actual_r pre0 original
    (pullback_chi_right_original_total_source v s S X t G) (pullback_chi_right_original_total_target v s S X t G) equation Σ Γ
    registry Wt Et xt yt under_at under_bt atype btype ilt irt final_lt final_rt alt art pre_t original_t source_t target_t equation_t).
Qed.
End Return.
