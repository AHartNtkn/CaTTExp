(* Identify the actual left coordinate return with its canonical roundtrip. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CanonicalCylinderEndpointCancellation CanonicalCylinderPostcomposition ContractionReflexivityTyping
  CylinderEvaluationPostcomposition FibrationCommaFormation LiftCarrierFormation Presupposition
  ProductProjectionTyping ProjectedCoordinatePrefixReassociation ProjectedCoordinateTailReassociation PullbackConeComparison
  ResidualFormation ResultTypeFormation TermFormation UnaryPathAlgebra UnaryPathUnrebase UnaryWhiskPathCongruence.
From CaTTExp.Derived Require Import BaseRoundtripCoordinatePasting ChiPostMapTriple FibrationCommaTyping PullbackChiLeftPostedReturnReassociation
  PullbackChiLeftRoundtripArrowReadback
  PullbackChiLeftTotalReturnCoordinates PullbackChiProjectedRoundtripCoordinates.
Import ListNotations.
Module Ar := PullbackChiLeftRoundtripArrowReadback.
Module Raw := PullbackChiLeftTotalReturnCoordinates.
Module P := PullbackChiLeftPostedReturnReassociation.
Module C := PullbackChiProjectedRoundtripCoordinates.
Local Opaque thenm pre glue postc.
Section Coordinate.
Context (v : sign) (s : side) (S X t : tm) (G : list tm) (first : bool).
Local Definition A := P.A v s S X t G.
Local Definition B := P.B v s S X t G.
Local Definition L := P.C v s S X t G.
Local Definition R := P.D v s S X t G.
Local Definition F := P.F v s S X t G.
Local Definition E := C.C v s S X t G first.
Local Definition k := P.composite v s S X t G.
Local Definition p := P.p v s S X t G.
Local Definition q := P.q v s S X t G.
Local Definition l := Raw.l v s S X t G first.
Local Definition r := Raw.r v s S X t G first.
Local Definition z := C.y v s S X t G first.
Local Definition eta := Raw.beta v s S X t G first.
Local Definition bp := C.Inv.beta_l v s S X t G first.
Local Definition at_L := Raw.source v s S X t G.
Local Definition at_R := P.start v s S X t G.
Local Definition at_R_associated := P.associated v s S X t G.
Local Definition end_R := P.finish v s S X t G.
Local Definition a := thenm A R E at_R r.
Local Definition b := thenm A L E at_L l.
Local Definition c := thenm A R E end_R r.
Local Definition d := thenm A L E p l.
Local Definition before := thenm A R E at_R_associated r.
Local Definition from_path := Raw.source_path v s S X t G first.
Local Definition into_path := Raw.target_path v s S X t G first.
Local Definition actual := Raw.original_coordinate v s S X t G first.
Local Definition route := Raw.route v s S X t G.
Local Definition associated_route := pullback_chi_left_posted_return_reassociated v s S X t G.
Local Definition rr := P.normalized_roundtrip v s S X t G.
Local Definition assoc := P.assoc v s S X t G.
Local Definition post x := term (postc (Cel (Hm A R at_R end_R) x) E r).
Local Definition post_assoc := term (postc (Cel (Hm A R at_R at_R_associated) assoc) E r).
Local Definition chain := cylinder_endpoint_chain A E.
Local Definition square := PullbackConeComparison.square_chain A E a z.
Local Definition posted_actual := chain a c d (post route) into_path.
Local Definition posted_assoc := chain a c d (post associated_route) into_path.
Local Definition direct := chain a b d from_path actual.
Local Definition direct_attached := chain a d z direct bp.
Local Definition attach := unary_path_head_congruence A E a d z direct posted_actual bp
  (pullback_chi_left_total_return_coordinate v s S X t G first).
Local Definition replace_route := unary_path_head_congruence A E a c d (post route) (post associated_route) into_path
  (unary_post_path_congruence A R E at_R end_R r route associated_route
    (pullback_chi_left_posted_return_reassociation v s S X t G)).
Local Definition replace_attached := unary_path_head_congruence A E a d z posted_actual posted_assoc bp replace_route.
Local Definition reassociated_tail := projected_coordinate_tail_reassociation A L R E
  at_R at_R_associated p F r l z eta bp assoc rr.
Local Definition along_base := BaseRoundtripCoordinatePasting.via_base A B A R E (P.f v s S X t G) (P.g v s S X t G)
  end_R q end_R r z (C.fsq v s S X t G) (C.isq v s S X t G) (C.beta_l v s S X t G first).
Local Definition canonical := BaseRoundtripCoordinatePasting.coord_return A B A E (P.f v s S X t G) (P.g v s S X t G)
  z (C.z v s S X t G first) z (C.beta_f v s S X t G first) (C.beta_i v s S X t G first).
Local Definition across := projected_coordinate_prefix_associated A A L R E k p F r l z eta bp z canonical.
Local Definition on_left := projected_coordinate_prefix A A L E k p l z bp z canonical.
Local Definition backed := chain a before z post_assoc along_base.
Local Definition backed_across := chain a before z post_assoc across.
Local Definition from_left := chain a b z from_path on_left.
Local Definition corresponding :=
  unary_path_tail_congruence A E a before z post_assoc along_base across
    (pullback_chi_projected_roundtrip_coordinate v s S X t G first true).
Local Definition reassociated_prefix :=
  projected_coordinate_prefix_reassociation A A L R E k p F r l z eta bp z canonical.
Local Definition prefix_reverse :=
  unary_path_comparison_reverse A E a z from_left backed_across reassociated_prefix.
Local Definition actual_attached := chain b d z actual bp.
Local Definition pull_inside := unary_path_associativity_reverse A E a b d z from_path actual bp.
Local Definition combined :=
  square (chain a b z from_path actual_attached) direct_attached from_left pull_inside
    (square direct_attached (chain a d z posted_actual bp) from_left attach
      (square (chain a d z posted_actual bp) (chain a d z posted_assoc bp) from_left replace_attached
        (square (chain a d z posted_assoc bp) backed from_left reassociated_tail
          (square backed backed_across from_left corresponding prefix_reverse)))).
Definition pullback_chi_left_total_coordinate_normalization :=
  unary_path_compare_suffix A E a b z from_path actual_attached on_left combined.
Definition pullback_chi_left_total_coordinate_normalization_type :=
  eqq A E b z actual_attached on_left.

Local Ltac endpoints registry h lhs rhs :=
  let formed := fresh in
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry h)) as formed;
  apply typed_cell_endpoints in formed as [lhs rhs].
Local Ltac unchain h first last :=
  destruct (CanonicalCylinderEndpointCancellation.chain_inputs_typed _ _ _ _ _ _ _ _ _ h) as [first last].
Local Ltac concatenate Wt Et start_t end_t first middle last first_eq last_eq :=
  exact (PullbackConeComparison.square_chain_typed _ _ _ _ _ _ _ _ _ _ _
    Wt Et start_t end_t first middle last first_eq last_eq).

Theorem pullback_chi_left_total_coordinate_normalization_typed Σ Γ :
  definitions_ok Σ -> derivable Σ (j_tm Γ S star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ t (mapT S X)) -> Forall (derivable Σ) (families_ok Γ [Fibration X v s G]) ->
  derivable Σ (j_tm Γ pullback_chi_left_total_coordinate_normalization pullback_chi_left_total_coordinate_normalization_type).
Proof.
  intros registry St Xt tt family.
  pose proof (pullback_chi_left_total_return_coordinate_typed v s S X t G first Σ Γ registry St Xt tt family) as actual_t.
  endpoints registry actual_t direct_t raw_t.
  endpoints registry direct_t at_a_t at_d_t.
  unchain direct_t from_t coord_t.
  endpoints registry from_t unused_at_113 at_b_t.
  unchain raw_t post_route_t into_t.
  endpoints registry into_t at_c_t unused1.
  pose proof (pullback_chi_left_posted_return_reassociation_typed v s S X t G Σ Γ registry St Xt tt family) as reassoc.
  endpoints registry reassoc route_t associated_t.
  endpoints registry route_t at_R_t end_R_t.
  unchain associated_t assoc_t rr_t.
  endpoints registry assoc_t unused_at_120 at_R_assoc_t.
  destruct (PullbackChiInverseTriangleCoordinates.inverse_triangle_coordinate_data_typed v s S X t G first
    Σ Γ registry St Xt tt family) as (_ & Lt & Rt & Et & _ & Ft & _ & rt & lt & _ & _ & eta_t & _).
  destruct (Logic.proj1 (maps_formation_iff Σ Γ [A] R)
    (Logic.proj2 (term_presupposition _ _ _ _ registry end_R_t))) as (_ & _ & As).
  pose proof (Forall_inv As) as At.
  pose proof (PullbackChiLeftProjection.pullback_chi_left_projection_typed v s S X t G Σ Γ registry St Xt tt family) as pt.
  pose proof (PullbackChiLeftProjection.pulled_chi_forward_typed Σ Γ v s S X t G registry St Xt tt family) as ft.
  pose proof (PullbackChiInverse.pullback_chi_inverse_typed v s S X t G Σ Γ registry St Xt tt family) as gt.
  destruct (Logic.proj1 (maps_formation_iff Σ Γ [A] B)
    (Logic.proj2 (term_presupposition _ _ _ _ registry ft))) as (_ & Bt & _).
  pose proof (thenm_typed _ _ _ _ _ _ _ At Bt At ft gt) as kt.
  destruct (PullbackChiLeftProjection.pullback_chi_left_projection_frame_typed v s S X t G Σ Γ registry St Xt tt family)
    as (_ & E0t & Vt & _ & lifted_t & _).
  pose proof pt as fields.
  change (derivable Σ (j_tm Γ (lft (Ar.cone v s S X t G true)
    [Ar.arrow v s S X t G true;Ar.z_leg v s S X t G true;Ar.h v s S X t G;A] 0) (mapT A L))) in fields.
  apply term_derivation_iff in fields as (premises & rule & proofs).
  destruct (lift_rule_inputs _ _ _ _ _ _ _ rule proofs) as (_ & _ & _ & args).
  destruct (ChiForwardNaturality.read_left_cone Σ Γ v s (Ar.object S G true) (Ar.V v s S X t G) (Ar.prefix v s S X t G true)
    A (Ar.h v s S X t G) (Ar.z_leg v s S X t G true) (Ar.arrow v s S X t G true) args) as (_ & ht & z0t & mt).
  destruct (fibration_comma_lift_typed Σ Γ v s (Ar.V v s S X t G) (Ar.object S G true) (Ar.prefix v s S X t G true)
    A (Ar.h v s S X t G) (Ar.z_leg v s S X t G true) (Ar.arrow v s S X t G true)
    registry Vt E0t lifted_t At ht z0t mt) as (_ & first_beta & last_beta).
  assert (bp_t : derivable Σ (j_tm Γ bp (eqm A E d z))).
  { unfold bp, d, z, E, p, l, P.p, Raw.l, Raw.C.piL, Raw.C.j, C.y, C.C, C.Inv.C, C.Inv.y, C.Inv.beta_l,
      C.Inv.Point.beta, C.Inv.Point.coord.
    destruct first; [exact first_beta|exact last_beta]. }
  endpoints registry bp_t unused_at_148 zt.
  pose proof (unary_path_head_congruence_typed _ _ _ _ _ _ _ _ _ _ _ At Et at_a_t at_d_t zt
    direct_t raw_t bp_t actual_t) as attach_t.
  endpoints registry attach_t direct_end raw_end.
  pose proof (unary_post_path_congruence_typed _ _ _ _ _ _ _ _ _ _ _ At Rt Et at_R_t end_R_t rt
    route_t associated_t reassoc) as post_reassoc.
  endpoints registry post_reassoc unused_at_154 post_assoc_t.
  pose proof (unary_path_head_congruence_typed _ _ _ _ _ _ _ _ _ _ _ At Et at_a_t at_c_t at_d_t
    post_route_t post_assoc_t into_t post_reassoc) as replace_t.
  endpoints registry replace_t unused_at_157 replace_target.
  pose proof (unary_path_head_congruence_typed _ _ _ _ _ _ _ _ _ _ _ At Et at_a_t at_d_t zt
    raw_t replace_target bp_t replace_t) as replace_attached_t.
  endpoints registry replace_attached_t unused_at_160 reassoc_end.
  pose proof (projected_coordinate_tail_reassociation_typed Σ Γ A L R E at_R at_R_associated p F r l z eta bp assoc rr
    At Lt Rt Et at_R_t at_R_assoc_t pt Ft rt lt zt eta_t bp_t assoc_t rr_t) as tail_reassoc_t.
  endpoints registry tail_reassoc_t unused_at_163 packed.
  unchain packed post_first_t unused2.
  endpoints registry post_first_t unused_at_165 before_t.
  pose proof (pullback_chi_projected_roundtrip_coordinate_typed v s S X t G first Σ Γ true registry St Xt tt family) as base_compare.
  endpoints registry base_compare base_t across_t.
  pose proof (ChiPostMapTriple.triple_inputs _ _ false _ _ _ _ _ _ _ _ _ across_t) as big.
  destruct big as (_ & _ & _ & _ & _ & _ & canonical_t).
  pose proof (unary_path_tail_congruence_typed _ _ _ _ _ _ _ _ _ _ _ At Et at_a_t before_t zt
    post_first_t base_t across_t base_compare) as corresponding_t.
  endpoints registry corresponding_t unused_at_172 across_end.
  pose proof (projected_coordinate_prefix_reassociation_typed Σ Γ A A L R E k p F r l z eta bp z canonical
    At At Lt Rt Et kt pt Ft rt lt zt eta_t bp_t zt canonical_t) as prefix_reassoc_t.
  endpoints registry prefix_reassoc_t left_end unused3.
  unchain left_end unused_at_176 left_t.
  pose proof (unary_path_comparison_reverse_typed _ _ _ _ _ _ _ _ _ At Et at_a_t zt
    left_end across_end prefix_reassoc_t) as reverse_t.
  pose proof (unary_path_associativity_reverse_typed _ _ _ _ _ _ _ _ _ _ _ At Et at_a_t at_b_t at_d_t zt
    from_t coord_t bp_t) as inside_t.
  endpoints registry inside_t initial unused4.
  unchain initial unused_at_182 original_t.
  assert (all_t : derivable Σ (j_tm Γ combined (eqq A E a z (chain a b z from_path actual_attached) from_left))).
  { unfold combined, square.
    refine (PullbackConeComparison.square_chain_typed _ _ _ _ _ _ _ _ _ _ _
      At Et at_a_t zt initial direct_end left_end inside_t _).
    refine (PullbackConeComparison.square_chain_typed _ _ _ _ _ _ _ _ _ _ _
      At Et at_a_t zt direct_end raw_end left_end attach_t _).
    refine (PullbackConeComparison.square_chain_typed _ _ _ _ _ _ _ _ _ _ _
      At Et at_a_t zt raw_end reassoc_end left_end replace_attached_t _).
    refine (PullbackConeComparison.square_chain_typed _ _ _ _ _ _ _ _ _ _ _
      At Et at_a_t zt reassoc_end packed left_end tail_reassoc_t _).
    concatenate At Et at_a_t zt packed across_end left_end corresponding_t reverse_t. }
  exact (unary_path_compare_suffix_typed _ _ _ _ _ _ _ _ _ _ _ At Et at_a_t at_b_t zt
    from_t original_t left_t all_t).
Qed.
End Coordinate.
