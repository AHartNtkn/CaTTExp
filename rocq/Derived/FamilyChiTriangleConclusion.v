From CaTTExp.Kernel Require Judgments.
From CaTTExp.Facts Require DirectedArrowEquality.
From CaTTExp.Facts Require LaxCommaProjectionTransport.
From CaTTExp.Facts Require PullbackLiftTotalArrow.
From CaTTExp.Facts Require UnaryArrowTransport.
From CaTTExp.Derived Require ChiLeftArrowReadout.
From CaTTExp.Derived Require ChiLeftCoordinates.
From CaTTExp.Derived Require ChiRestrictionEquation.
From CaTTExp.Derived Require ChiTriangleTransportCancellation.
From CaTTExp.Derived Require FamilyChiLeftRestriction.
From CaTTExp.Derived Require FamilyChiTriangleCoordinates.
From CaTTExp.Derived Require ChiTriangleUpperCoordinates.
From CaTTExp.Derived Require FamilyChiTriangleArrows.
From CaTTExp.Derived Require ChiTriangleSourceCoordinates.
From CaTTExp.Derived Require FamilyChiRestrictionCones.
From CaTTExp.Facts Require ProductProjectionTyping.
From CaTTExp.Derived Require ChiCommaMorphismEndpoints.
From CaTTExp.Derived Require ChiCommaReturn.

Module FamilyChiTriangleGenerator.
(* The transported first composite has the original directed generator. *)
Import Judgments.
Import DirectedArrowEquality LaxCommaProjectionTransport PullbackLiftTotalArrow UnaryArrowTransport.
Import ChiLeftArrowReadout ChiLeftCoordinates ChiRestrictionEquation ChiTriangleTransportCancellation FamilyChiLeftRestriction FamilyChiTriangleCoordinates.
Import ChiTriangleUpperCoordinates FamilyChiTriangleArrows ChiTriangleSourceCoordinates FamilyChiRestrictionCones.
Import ChiTriangleCommaReturn ChiTriangleOldArrow ChiTriangleSourcePosting ChiTriangleSourceReturn ChiTriangleUpperSource FamilyChiRestrictionReverse FamilyChiTriangleArrow FamilyChiTriangleForwardArrow.
Import ListNotations.

Section Generator.
Context (variance : sign) (side : side) (S X t : tm) (G : list tm).
Local Abbreviation E := (part_of G 0).
Local Abbreviation a := (part_of G 2).
Local Abbreviation W := (FamilyChiTriangleCoordinates.W variance side S X t G).
Local Abbreviation A := (FamilyChiTriangleCoordinates.A variance side S X t G).
Local Abbreviation T := (FamilyChiTriangleCoordinates.T variance side X G).
Local Abbreviation L := (FamilyChiTriangleCoordinates.L variance side X G).
Local Abbreviation J := (FamilyChiTriangleCoordinates.J variance side S X t G).
Local Abbreviation U := (gen L 0).
Local Abbreviation Q := (FamilyChiTriangleCoordinates.Q variance side S X t G).
Local Abbreviation f := (FamilyChiTriangleCoordinates.forward variance side S X t G).
Local Abbreviation d := (gen Q 2).
Local Abbreviation left := (FamilyChiTriangleCoordinates.restrict_left variance side S X t G).
Local Abbreviation left_t := (FamilyChiTriangleCoordinates.left_t variance side S X t G).
Local Abbreviation left_w := (FamilyChiTriangleCoordinates.left_w variance side S X t G).
Local Abbreviation c := (FamilyChiTriangleCoordinates.first_end variance side S X t G).
Local Abbreviation z := (gen J 2).
Local Abbreviation w := (gen J 3).
Local Abbreviation source_L := (ChiTriangleOldArrow.old_source variance side X G).
Local Abbreviation target_L := (gen L 2).
Local Abbreviation reverse_source := (FamilyChiTriangleArrow.old_source variance side S X t G).
Local Abbreviation reverse_target := (FamilyChiTriangleCoordinates.reverse_z variance side S X t G).
Local Abbreviation nested := (FamilyChiTriangleArrow.nested variance side S X t G).
Local Abbreviation carried := (FamilyChiTriangleArrow.carried variance side S X t G).
Local Abbreviation flat := (FamilyChiTriangleArrow.flat variance side S X t G).

Local Definition a1 := thenm W T E left_t a.
Local Definition a2 := thenm W U E left source_L.
Local Definition a3 := ChiTriangleOldArrow.projected variance side S X t G source_L.
Local Definition a4 := FamilyChiTriangleForwardArrow.double W A U E f d source_L.
Local Definition a5 := nested reverse_source.
Local Definition a6 := nested (carried c).
Local Definition a7 := flat c.
Local Definition b2 := thenm W U E left target_L.
Local Definition b3 := ChiTriangleOldArrow.projected variance side S X t G target_L.
Local Definition b4 := nested reverse_target.
Local Definition b6 := nested (carried z).
Local Definition b7 := flat z.

Local Definition l1 := FamilyChiTriangleCoordinates.lower_source_last variance side S X t G.
Local Definition l2 := left_lift_arrow_source_path variance side E T a W left_t z left_w.
Local Definition l3 := ChiTriangleOldArrow.projected_path variance side S X t G source_L.
Local Definition l4 := FamilyChiTriangleForwardArrow.back W A U E f d source_L.
Local Definition l5 := wh W A E f reverse_source (thenm A U E d source_L)
  (FamilyChiRestrictionReverse.source_path variance side S X t G).
Local Definition l6 := FamilyChiTriangleArrow.whiskered_source variance side S X t G.
Local Definition l7 := FamilyChiTriangleArrow.reassociate variance side S X t G c.
Local Definition l8 := family_chi_first_triangle_normalized_source_path variance side S X t G.
Local Definition r1 := reflT (mapT W E) z.
Local Definition r2 := FamilyChiTriangleCoordinates.left_beta variance side S X t G false.
Local Definition r3 := ChiTriangleOldArrow.projected_path variance side S X t G target_L.
Local Definition r4 := FamilyChiTriangleForwardArrow.back W A U E f d target_L.
Local Definition r5 := wh W A E f reverse_target reverse_target (reflT (mapT A E) reverse_target).
Local Definition r6 := FamilyChiTriangleArrow.whiskered_target variance side S X t G.
Local Definition r7 := FamilyChiTriangleArrow.reassociate variance side S X t G z.
Local Definition r8 := FamilyChiTriangleCoordinates.finish_path variance side S X t G.

Local Definition expanded_stack :=
  eight_moves variance side W E c a1 a2 a3 a4 a5 a6 a7 z z b2 b3 b4 b4 b6 b7
    l1 r1 l2 r2 l3 r3 l4 r4 l5 r5 l6 r6 l7 r7 l8 r8 w.
Local Definition source_loop :=
  ChiTriangleTransportCancellation.source_loop W E c a1 a2 a3 a4 a5 a6 a7 l1 l2 l3 l4 l5 l6 l7 l8.
Local Definition target_loop :=
  ChiTriangleTransportCancellation.target_loop W E z z b2 b3 b4 b4 b6 b7 r1 r2 r3 r4 r5 r6 r7 r8.

Local Opaque thenm assoc3 wh postc glue cone_beta PullbackLiftTotalArrow.move_lift_leg.

Local Lemma expanded_shape :
  family_chi_first_triangle_expanded_arrow variance side S X t G = expanded_stack.
Proof.
  unfold family_chi_first_triangle_expanded_arrow, FamilyChiTriangleForwardArrow.end_move,
    FamilyChiTriangleForwardArrow.assoc_move, FamilyChiTriangleForwardArrow.whisker_move,
    family_chi_first_triangle_returned_forward_arrow, FamilyChiTriangleForwardArrow.read_as_return,
    FamilyChiTriangleForwardArrow.reassociation, FamilyChiTriangleForwardArrow.source_move,
    family_chi_first_triangle_projected_old_arrow, ChiTriangleOldArrow.projection_move, ChiTriangleOldArrow.lifted_arrow,
    left_lift_arrow_moved, FamilyChiTriangleCoordinates.left_w, FamilyChiLeftRestriction.w_old,
    ChiRestrictionEquation.restrict_m, ChiRestrictionEquation.source, ChiRestrictionEquation.target,
    ChiRestrictionEquation.restrict, ChiRestrictionEquation.tt_, ChiRestrictionEquation.reassociate,
    expanded_stack, eight_moves, ChiTriangleTransportCancellation.lower_stack, four_moves,
    ChiTriangleTransportCancellation.step1, ChiTriangleTransportCancellation.step2, ChiTriangleTransportCancellation.step3.
  cbv [a1 a2 a3 a4 a5 a6 a7 b2 b3 b4 b6 b7
    l1 l2 l3 l4 l5 l6 l7 l8 r1 r2 r3 r4 r5 r6 r7 r8
    FamilyChiTriangleForwardArrow.on_f FamilyChiTriangleForwardArrow.on_d FamilyChiTriangleForwardArrow.double
    FamilyChiTriangleForwardArrow.projected FamilyChiTriangleForwardArrow.back FamilyChiTriangleForwardArrow.composite
    FamilyChiTriangleForwardArrow.untouched ChiTriangleOldArrow.projected_path ChiTriangleOldArrow.projected ChiTriangleOldArrow.restricted
    FamilyChiTriangleArrow.old_source FamilyChiTriangleCoordinates.reverse_t FamilyChiTriangleCoordinates.reverse_z
    FamilyChiRestrictionReverse.restricted_start FamilyChiRestrictionReverse.z FamilyChiRestrictionReverse.d
    FamilyChiTriangleCoordinates.endpoint FamilyChiTriangleCoordinates.left_t FamilyChiTriangleCoordinates.lower_source_last
    ChiLeftArrowReadout.old_start ChiLeftArrowReadout.new_start ChiLeftArrowReadout.new_finish].
  rewrite (FamilyChiTriangleCoordinates.left_restriction_shape variance side S X t G).
  reflexivity.
Qed.

Local Lemma source_shape :
  family_chi_first_triangle_source_loop variance side S X t G = source_loop.
Proof.
  unfold family_chi_first_triangle_source_loop, FamilyChiTriangleCoordinates.upper_loop_piece,
    FamilyChiTriangleCoordinates.lower_loop_piece, ChiTriangleUpperSource.actual, ChiTriangleUpperSource.normalized_source,
    chi_triangle_lower_source_path, ChiTriangleSourceReturn.through_k, chi_triangle_source_loop,
    source_loop, ChiTriangleTransportCancellation.source_loop.
  cbv [a1 a2 a3 a4 a5 a6 a7 l1 l2 l3 l4 l5 l6 l7 l8
    ChiTriangleUpperSource.on ChiTriangleUpperSource.old ChiTriangleUpperSource.new ChiTriangleUpperSource.moved
    ChiTriangleUpperSource.carried ChiTriangleUpperSource.c ChiTriangleUpperSource.cn ChiTriangleUpperSource.rt
    ChiTriangleUpperSource.finish ChiTriangleUpperSource.through ChiTriangleUpperSource.bx ChiTriangleUpperSource.backward
    ChiTriangleUpperSource.ah ChiTriangleUpperSource.dh ChiTriangleUpperSource.ph ChiTriangleUpperSource.qh
    ChiTriangleUpperSource.reverse_source ChiTriangleUpperSource.post_h ChiTriangleUpperSource.x0 ChiTriangleUpperSource.x1
    ChiTriangleUpperSource.x2 ChiTriangleUpperSource.after_prefix ChiTriangleUpperSource.after_center
    ChiTriangleUpperSource.prefix ChiTriangleUpperSource.normalized
    ChiTriangleSourceReturn.start ChiTriangleSourceReturn.x1 ChiTriangleSourceReturn.x2 ChiTriangleSourceReturn.x3
    ChiTriangleSourceReturn.raw ChiTriangleSourceReturn.ta ChiTriangleSourceReturn.gta ChiTriangleSourceReturn.y1
    ChiTriangleSourceReturn.with_k
    FamilyChiTriangleArrow.whiskered_source FamilyChiTriangleArrow.source_path FamilyChiTriangleArrow.old_source
    FamilyChiTriangleArrow.nested FamilyChiTriangleArrow.carried FamilyChiTriangleArrow.flat FamilyChiTriangleArrow.roundtrip
    FamilyChiTriangleArrow.reassociate FamilyChiTriangleCoordinates.reverse_t FamilyChiTriangleCoordinates.reverse_w
    FamilyChiTriangleCoordinates.first_end FamilyChiTriangleCoordinates.endpoint FamilyChiTriangleCoordinates.roundtrip
    FamilyChiTriangleCoordinates.lower_source_last FamilyChiTriangleCoordinates.left_t
    FamilyChiTriangleCoordinates.left_beta FamilyChiTriangleCoordinates.reverse_beta left_coordinate_beta
    FamilyChiTriangleCoordinates.comma_post_start FamilyChiTriangleCoordinates.comma_post_end
    FamilyChiTriangleCoordinates.comma_post_corner FamilyChiTriangleCoordinates.comma_post_left
    FamilyChiTriangleCoordinates.comma_post_prefix FamilyChiTriangleCoordinates.pulled_middle
    FamilyChiRestrictionReverse.restricted_start FamilyChiRestrictionReverse.source_path FamilyChiRestrictionReverse.start_path
    FamilyChiRestrictionReverse.end_path FamilyChiRestrictionReverse.original_start FamilyChiRestrictionReverse.through_T
    FamilyChiRestrictionReverse.nested_start FamilyChiRestrictionReverse.t_T FamilyChiRestrictionReverse.d
    FamilyChiRestrictionReverse.t_V FamilyChiRestrictionReverse.restricted_end
    FamilyChiTriangleForwardArrow.double FamilyChiTriangleForwardArrow.back FamilyChiTriangleForwardArrow.projected
    FamilyChiTriangleForwardArrow.composite FamilyChiTriangleForwardArrow.on_f FamilyChiTriangleForwardArrow.on_d
    ChiTriangleOldArrow.projected ChiTriangleOldArrow.projected_path ChiTriangleOldArrow.old_source
    left_lift_arrow_source_path ChiLeftArrowReadout.new_start ChiLeftArrowReadout.flat_start ChiLeftArrowReadout.old_start
    family_chi_first_triangle_normalized_source_path family_chi_first_triangle_posted_comma_return
    chi_triangle_normalized_source_path ChiTriangleSourcePosting.before ChiTriangleSourcePosting.first
    ChiTriangleSourcePosting.second ChiTriangleSourcePosting.original ChiTriangleSourcePosting.after
    ChiTriangleSourcePosting.normalize ChiTriangleSourcePosting.moved ChiTriangleSourcePosting.restricted].
  rewrite (FamilyChiTriangleCoordinates.left_restriction_shape variance side S X t G).
  reflexivity.
Qed.

Local Lemma target_shape :
  family_chi_first_triangle_total_operational_paste variance side S X t G = target_loop.
Proof.
  unfold family_chi_first_triangle_total_operational_paste, ChiTriangleCoordinatePasting.chi_triangle_coordinate_operational_paste,
    ChiTriangleCoordinatePasting.operational_paste, target_loop, ChiTriangleTransportCancellation.target_loop.
  reflexivity.
Qed.

Local Definition simplified :=
  chi_triangle_eight_transport_return variance side W E c a1 a2 a3 a4 a5 a6 a7 z z b2 b3 b4 b4 b6 b7
    l1 r1 l2 r2 l3 r3 l4 r4 l5 r5 l6 r6 l7 r7 l8 r8 w (family_chi_first_triangle_source_return variance side S X t G)
    (family_chi_first_triangle_total_operational_return variance side S X t G).

Definition family_chi_first_triangle_directed_comparison :=
  directed_arrow_equality_chain variance side W E c z (family_chi_first_triangle_transported_arrow variance side S X t G)
    expanded_stack w (family_chi_first_triangle_expanded_arrow_readout variance side S X t G) simplified.

Theorem family_chi_first_triangle_directed_comparison_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma S star) ->
  derivable Sigma (j_tm Gamma t (mapT S X)) ->
  Forall (derivable Sigma) (families_ok Gamma [Fibration X variance side G]) ->
  derivable Sigma (j_tm Gamma family_chi_first_triangle_directed_comparison
    (eqT (arrv variance side W E c z) (family_chi_first_triangle_transported_arrow variance side S X t G) w)).
Proof.
  intros registry X_type S_type t_type family.
  destruct (FamilyChiTriangleArrow.triangle_inputs_typed variance side S X t G Sigma Gamma registry X_type S_type t_type family)
    as (E_type & _ & W_type & _ & _ & c_type & z_type & w_type & _).
  pose proof (family_chi_first_triangle_expanded_arrow_readout_typed variance side S X t G Sigma Gamma
    registry X_type S_type t_type family) as expanded.
  rewrite expanded_shape in expanded.
  destruct (LaxCommaProjectionTransport.directed_equality_endpoints Sigma Gamma variance side W E c z _ _ _
    registry expanded) as (transported_type & stack_type).
  pose proof (family_chi_first_triangle_source_return_typed variance side S X t G Sigma Gamma
    registry X_type S_type t_type family) as source.
  pose proof (family_chi_first_triangle_total_operational_return_typed variance side S X t G Sigma Gamma
    registry X_type S_type t_type family) as target.
  change (derivable Sigma (j_tm Gamma (family_chi_first_triangle_source_return variance side S X t G)
    (eqq W E c c (family_chi_first_triangle_source_loop variance side S X t G) (reflT (mapT W E) c)))) in source.
  change (derivable Sigma (j_tm Gamma (family_chi_first_triangle_total_operational_return variance side S X t G)
    (eqq W E z z (family_chi_first_triangle_total_operational_paste variance side S X t G) r1))) in target.
  rewrite source_shape in source. rewrite target_shape in target.
  pose proof (chi_triangle_eight_transport_return_typed variance side W E c a1 a2 a3 a4 a5 a6 a7
    z z b2 b3 b4 b4 b6 b7 l1 r1 l2 r2 l3 r3 l4 r4 l5 r5 l6 r6 l7 r7 l8 r8 w
    Sigma Gamma _ _ registry W_type E_type stack_type source target) as simplified_type.
  exact (directed_arrow_equality_chain_typed Sigma Gamma variance side W E c z _ _ _ _ _ registry W_type E_type
    c_type z_type transported_type stack_type w_type expanded simplified_type).
Qed.
End Generator.
End FamilyChiTriangleGenerator.

Module FamilyChiFirstTriangle.
(* The reverse after the forward χ restriction is the identity. *)
Import Judgments.
Import ProductProjectionTyping.
Import ChiCommaMorphismEndpoints ChiCommaReturn FamilyChiTriangleCoordinates.
Import FamilyChiTriangleArrows.
Import FamilyChiTriangleArrow FamilyChiTriangleGenerator.

Section FirstTriangle.
Context (variance : sign) (side : side) (S X t : tm) (G : list tm).
Local Abbreviation E := (part_of G 0).
Local Abbreviation V := (FamilyChiTriangleCoordinates.V variance side S X t G).
Local Abbreviation W := (FamilyChiTriangleCoordinates.W variance side S X t G).
Local Abbreviation J := (FamilyChiTriangleCoordinates.J variance side S X t G).
Local Abbreviation endpoint := (FamilyChiTriangleCoordinates.endpoint variance side S X t G).
Local Abbreviation roundtrip := (FamilyChiTriangleCoordinates.roundtrip variance side S X t G).
Local Abbreviation source := (FamilyChiTriangleCoordinates.first_end variance side S X t G).
Local Abbreviation beta_first := (family_chi_first_triangle_comma_coordinate variance side S X t G).
Local Abbreviation beta_second := (family_chi_first_triangle_total_coordinate variance side S X t G).
Local Abbreviation arrow_comparison := (family_chi_first_triangle_directed_comparison variance side S X t G).

Definition family_chi_first_triangle :=
  chi_comma_return variance side V E endpoint roundtrip beta_first beta_second arrow_comparison.

Local Opaque thenm assoc3 wh postc glue cone_beta.

Local Lemma directed_type_shape :
  ChiCommaReturn.directed_type variance side V E endpoint roundtrip beta_first beta_second =
  eqT (arrv variance side W E source (gen J 2))
    (family_chi_first_triangle_transported_arrow variance side S X t G) (gen J 3).
Proof.
  unfold ChiCommaReturn.directed_type, ChiCommaReturn.directed_cone_type, ChiCommaReturn.source_of_generator,
    ChiCommaReturn.restricted_arrow, ChiCommaReturn.start, ChiCommaReturn.finish,
    ChiCommaReturn.old_source, ChiCommaReturn.new_source, ChiCommaReturn.new_target, chi_comma_source_back,
    family_chi_first_triangle_transported_arrow,
    FamilyChiTriangleCoordinates.start_path, FamilyChiTriangleCoordinates.finish_path,
    FamilyChiTriangleCoordinates.carried_start, FamilyChiTriangleCoordinates.carried_finish, FamilyChiTriangleCoordinates.flat_start,
    FamilyChiTriangleCoordinates.posted_path.
  reflexivity.
Qed.

Theorem family_chi_first_triangle_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma S star) ->
  derivable Sigma (j_tm Gamma t (mapT S X)) ->
  Forall (derivable Sigma) (families_ok Gamma [Fibration X variance side G]) ->
  derivable Sigma (j_tm Gamma family_chi_first_triangle (eqm W W roundtrip (id_ob W))).
Proof.
  intros registry X_type S_type t_type family.
  destruct (FamilyChiTriangleArrow.triangle_inputs_typed variance side S X t G Sigma Gamma registry X_type S_type t_type family)
    as (E_type & V_type & W_type & A_type & endpoint_type & _ & _ & _ & forward_type & backward_type).
  pose proof (thenm_typed Sigma Gamma W _ W _ _ W_type A_type W_type forward_type backward_type) as roundtrip_type.
  destruct (family_chi_first_triangle_coordinates_typed variance side S X t G Sigma Gamma
    registry X_type S_type t_type family) as (first_coordinate & second_coordinate & _).
  pose proof (family_chi_first_triangle_directed_comparison_typed variance side S X t G Sigma Gamma
    registry X_type S_type t_type family) as directed.
  rewrite <- directed_type_shape in directed.
  exact (chi_comma_return_typed variance side V E endpoint roundtrip beta_first beta_second arrow_comparison
    Sigma Gamma registry V_type E_type endpoint_type roundtrip_type first_coordinate second_coordinate directed).
Qed.
End FirstTriangle.
End FamilyChiFirstTriangle.
