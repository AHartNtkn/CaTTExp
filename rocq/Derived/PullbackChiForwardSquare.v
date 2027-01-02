(* Definition 21. The forward χ square for the canonical pullback. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CanonicalCylinderPostcomposition CylinderEvaluationPostcomposition
  DirectedArrowPrecomposition DirectedPostcompositionPair FibrationSubstitution FibrationUnaryWhiskering
  LaxCommaProjectionTransport PullbackLiftBaseEquation ReflexivityEquality PullbackRebasedArrowProjection PullbackFormation PullbackChiPrefixProjection ProductProjectionTyping UnaryWhiskeringEquations LiftCarrierFormation Presupposition PullbackChiFrame ResidualFormation ResultTypeFormation TermFormation UnaryArrowTransport UnaryMapEquations.
From CaTTExp.Derived Require Import ChiConeAction ChiConeStructures ChiRightCarrierProjections ChiRightConeLiftEquality
  ChiRightRestrictionPoint FamilyChiLeftRestriction PullbackChiForwardArrowComparison PullbackChiLeftProjection
  PullbackChiRightProjection RebasedSquareDirectedPairDistribution FibrationCommaTyping
  DirectedPairDoublePosting.
From CaTTExp.Derived Require ChiRightProjectionFrame DirectedPairPostEndpointRebase ChiLeftConeProjection ChiRestrictionEquation
  ChiRightConeRebase ChiRightEquationTransport.
Import ListNotations.
Module Forward := PullbackChiForwardArrowComparison.
Module Rb := RebasedSquareDirectedPairDistribution.

Local Opaque thenm pull_sg precompose_directed_transport Lsg Rsg comma
  DirectedArrowEquality.directed_arrow_equality_chain square_rebased_arrow_projection
  pullback_chi_source_change pullback_chi_prefix_projection post_lift_arrow_equation.
Local Ltac align_displayed_terms :=
  let rec head t := lazymatch t with ?f ?x => head f | _ => t end in
  let rec align :=
    lazymatch goal with |- ?lhs = ?rhs =>
      first [constr_eq lhs rhs; exact (eq_refl lhs) |
        let lf := head lhs in let rf := head rhs in
        constr_eq lf rf;
        lazymatch lhs with ?f ?x =>
          lazymatch rhs with ?g ?y =>
            refine (f_equal2 (fun f x => f x) (_ : f = g) (_ : x = y));
            align
          end
        end |
        reflexivity ]
    end
  in align.

Local Lemma displayed_chi_rows v s E X p V u a ell W h z w :
  let first := thenm W V E h u in
  let second := thenm W V E h a in
  let pref := pre_lift_cell v s W V E h u a ell in
  chi_cone_arguments v s E X p V u a ell W h z w =
    [distr v s W E first second pref z w X p;
     post_lift_cell v s W E X second z w p;
     DirectedPostcompositionPair.seq_ v s W E first second z pref w; z; h; W].
Proof.
  cbv zeta. unfold chi_cone_arguments, DirectedPostcompositionPair.seq_, pre_lift_cell. cbv zeta.
  set (j := pre W h (celv v s V E u a ell)).
  assert (arrow : celv v s W E (thenm W V E h u) (thenm W V E h a) (term j) = j).
  { unfold celv at 1.
    rewrite <- (LaxCommaProjectionTransport.restricted_cell_type v s W V E h u a ell).
    fold j. rewrite positive_view_ty_of.
    - apply PullbackLiftBaseEquation.cel_eta.
    - unfold j. rewrite pre_celv_dimension. exact (Nat.lt_0_succ 0). }
  now rewrite arrow.
Qed.

Section Square.
Context (v : sign) (s : side) (S X t : tm) (G : list tm).
Local Definition E := part_of G 0.
Local Definition p := part_of G 1.
Local Definition V := PullbackChiFrame.V v s S X t G.
Local Definition u := PullbackChiRightProjection.uE v s S X t G.
Local Definition a := PullbackChiRightProjection.aE v s S X t G.
Local Definition ell := PullbackChiRightProjection.ellE v s S X t G.
Local Definition W := PullbackChiForwardArrowComparison.W v s S X t G.
Local Definition h := PullbackChiForwardArrowComparison.h v s S X t G.
Local Definition z := PullbackChiForwardArrowComparison.z v s S X t G.
Local Definition zE := PullbackChiForwardArrowComparison.zE v s S X t G.
Local Definition suffix := PullbackChiForwardArrowComparison.suffix v s S X t G.
Local Definition L := pulled_chi_left v s S X t G.
Local Definition R := pulled_chi_right v s S X t G.
Local Definition LE := pulled_chi_restricted_left v s S X t G.
Local Definition RE := pulled_chi_restricted_right v s S X t G.
Local Definition projected := thenm W (gen R 0) (gen RE 0)
  (pulled_chi_forward v s S X t G) (pullback_chi_right_projection v s S X t G).
Local Definition restricted := thenm W (gen LE 0) (gen RE 0)
  (pullback_chi_left_projection v s S X t G) (family_restricted_chi v s S X t G).

Local Definition ml := PullbackChiRightProjection.ml v s S X t G.
Local Definition kl := PullbackChiRightProjection.kl v s S X t G.
Local Definition rl := PullbackChiRightProjection.rl v s S X t G.
Local Definition m := pullback_chi_projected_cone_arrow v s S X t G W h z ml.
Local Definition k := pullback_chi_projected_cone_base v s S X t G W h z kl.
Local Definition r := pullback_chi_projected_cone_equation v s S X t G W h z ml kl rl.
Local Definition m' := nth 2 (chi_cone_arguments v s E X p V u a ell W h zE suffix) (var 0).
Local Definition k' := nth 1 (chi_cone_arguments v s E X p V u a ell W h zE suffix) (var 0).
Local Definition r' := nth 0 (chi_cone_arguments v s E X p V u a ell W h zE suffix) (var 0).
Local Definition mp := pullback_chi_forward_total_arrow_comparison v s S X t G.
Local Definition kp := pullback_chi_forward_base_arrow_comparison v s S X t G.
Local Definition r_rebased := right_cone_rebase v s E X p V u a ell W h zE m m' k k' r mp kp.
Local Definition left := pullback_chi_project_cone v s S X t G W h z ml kl rl.
Local Definition right := chi_cone_lift v s E X p V u a ell W h zE suffix.
Local Definition first := pullback_chi_forward_right_readback v s S X t G.
Local Definition last := pullback_chi_forward_left_readback v s S X t G.
Local Definition C := right_cone_comparison_type v s E X p V u a ell W h zE m' k'.
Definition pullback_chi_forward_top_type := eqT C r_rebased r'.

Local Definition U := Forward.U S X t G.
Local Definition e := Forward.e S X t G.
Local Definition q := Forward.q S X t G.
Local Definition sq := gen (pull_sg E S X p t) 3.
Local Definition uU := Forward.u v s S X t G.
Local Definition aU := Forward.aU v s S X t G.
Local Definition ellU := Forward.ellU v s S X t G.
Local Definition w := Forward.w v s S X t G.
Local Definition hu := Forward.hu v s S X t G.
Local Definition ha := Forward.ha v s S X t G.
Local Definition hU := Forward.old_source v s S X t G.
Local Definition hA := Forward.old_middle v s S X t G.
Local Definition ls := Forward.l v s S X t G.
Local Definition lt := Forward.r v s S X t G.
Local Definition lz := Forward.id v s S X t G.
Local Definition preU := Forward.preU v s S X t G.
Local Definition pref := Forward.prefix v s S X t G.
Local Definition pref_cmp := Forward.prefix_readback v s S X t G.

Definition pullback_chi_forward_top_comparison :=
  rebased_square_directed_pair_distribution v s W U E S X e q p t sq
    hu ha z hU hA zE ls lt lz preU w pref pref_cmp.


Local Lemma forward_rows_exact :
  ml = Forward.compositeU v s S X t G /\
  kl = Forward.kU v s S X t G /\
  rl = distr v s W U hu ha preU z w S q.
Proof.
  cbv [ml kl rl PullbackChiRightProjection.ml PullbackChiRightProjection.kl PullbackChiRightProjection.rl
    PullbackChiRightProjection.forward_args chi_arguments].
  rewrite chi_at_generators. unfold chi_cone_lift.
  rewrite displayed_chi_rows.
  cbv [nth Forward.compositeU Forward.kU Forward.preU Forward.hu Forward.ha Forward.q Forward.U Forward.W Forward.h Forward.z Forward.w
    Forward.L Forward.V Forward.u Forward.aU Forward.ellU Forward.E Forward.p
    pulled_chi_left PullbackChiFrame.V PullbackChiFrame.U PullbackChiFrame.q PullbackChiFrame.u
    PullbackChiFrame.target PullbackChiFrame.lift PullbackChiFrame.E PullbackChiFrame.P PullbackChiFrame.p
    PullbackChiFrame.a PullbackChiFrame.o PullbackChiFrame.ell PullbackChiFrame.c
    PullbackChiRightProjection.V PullbackChiRightProjection.u PullbackChiRightProjection.a' PullbackChiRightProjection.ell'
    PullbackChiRightProjection.U PullbackChiRightProjection.q PullbackChiRightProjection.P
    PullbackChiRightProjection.E PullbackChiRightProjection.p PullbackChiRightProjection.a PullbackChiRightProjection.o
    PullbackChiRightProjection.ell PullbackChiRightProjection.c W U hu ha preU z w q].
  split; [align_displayed_terms|split; align_displayed_terms].
Qed.

Local Ltac normalize_forward_frame :=
  cbv [
    Forward.compositeU Forward.kU Forward.preU Forward.w Forward.u Forward.aU Forward.uE Forward.aE Forward.ellU Forward.ellE
    Forward.hu Forward.ha Forward.old_source Forward.old_middle Forward.l Forward.r Forward.id Forward.prefix Forward.prefix_readback
    Forward.comparison Forward.zE Forward.U Forward.e Forward.q Forward.V Forward.L Forward.W Forward.h Forward.z Forward.E Forward.p
    PullbackChiFrame.U PullbackChiFrame.P PullbackChiFrame.E PullbackChiFrame.p PullbackChiFrame.q PullbackChiFrame.V
    PullbackChiFrame.u PullbackChiFrame.target PullbackChiFrame.lift
    PullbackChiRightProjection.E PullbackChiRightProjection.p PullbackChiRightProjection.P PullbackChiRightProjection.U PullbackChiRightProjection.q
    PullbackChiRightProjection.u PullbackChiRightProjection.V PullbackChiRightProjection.a' PullbackChiRightProjection.ell'
    DirectedPairDoublePosting.through_S DirectedPairDoublePosting.prefix DirectedPairDoublePosting.outgoing
    Rb.move SquareDirectedPairDistribution.post0 SquareDirectedPairDistribution.post SquareDirectedPairDistribution.sq0
    PullbackChiRightProjection.source_beta PullbackChiRightProjection.target_beta PullbackChiRightProjection.comparison
    PullbackChiRightProjection.a PullbackChiRightProjection.o PullbackChiRightProjection.ell PullbackChiRightProjection.c
    Forward.source_beta Forward.target_beta PullbackChiFrame.a PullbackChiFrame.o PullbackChiFrame.ell PullbackChiFrame.c
    pulled_chi_left U E p e q sq hu ha hU hA W h z zE ls lt lz preU pref w pref_cmp V].

Local Lemma projected_equation_exact :
  Rb.r_projected v s W U E S X e q p t sq hu ha z hU hA zE ls lt lz preU w pref pref_cmp = r.
Proof.
  destruct forward_rows_exact as [ml_eq [kl_eq rl_eq]].
  unfold r. rewrite ml_eq, kl_eq, rl_eq.
  cbv [pullback_chi_projected_cone_equation ChiRightProjectionFrame.pullback_chi_projected_cone_equation
    Rb.r_projected Rb.from Rb.into Rb.AB Rb.BC Rb.CD Rb.x Rb.pp Rb.kk Rb.image_m Rb.image_prefix Rb.r0
    Rb.mx Rb.compare_prefix Rb.post Rb.post_S Rb.raw Rb.pair Rb.mapped Rb.raw_pref Rb.prefix_post Rb.px Rb.move_prefix
    ChiRightProjectionFrame.start ChiRightProjectionFrame.midpoint ChiRightProjectionFrame.finish
    ChiRightProjectionFrame.mX ChiRightProjectionFrame.pX ChiRightProjectionFrame.kX ChiRightProjectionFrame.good_m
    ChiRightProjectionFrame.good_prefix ChiRightProjectionFrame.eq_old ChiRightProjectionFrame.eq_m ChiRightProjectionFrame.eq_prefix
    PullbackRebasedArrowProjection.left PullbackRebasedArrowProjection.right
    PullbackRebasedArrowProjection.rebased pullback_rebased_arrow_projection
    PullbackRebasedArrowProjection.square_left PullbackRebasedArrowProjection.square_right PullbackRebasedArrowProjection.left_square PullbackRebasedArrowProjection.right_square PullbackRebasedArrowProjection.l' PullbackRebasedArrowProjection.r'
    PullbackRebasedArrowProjection.onE PullbackRebasedArrowProjection.onS PullbackRebasedArrowProjection.aE PullbackRebasedArrowProjection.bE PullbackRebasedArrowProjection.aS PullbackRebasedArrowProjection.bS PullbackRebasedArrowProjection.sq PullbackRebasedArrowProjection.U
    PullbackRebasedArrowProjection.e PullbackRebasedArrowProjection.q PullbackRebasedArrowProjection.P SquareDirectedPairDistribution.sq0 SquareDirectedPairDistribution.post0
    SquareDirectedPairDistribution.post SquareDirectedPairDistribution.r0
    DirectedPairDoublePosting.double DirectedPairDoublePosting.chain DirectedPairDoublePosting.lhs DirectedPairDoublePosting.rhs
    DirectedPairDoublePosting.intermediate DirectedPairDoublePosting.first_path DirectedPairDoublePosting.second_path
    DirectedPairDoublePosting.initial DirectedPairDoublePosting.left DirectedPairDoublePosting.twice DirectedPairDoublePosting.post
    DirectedPairDoublePosting.seq_
    ChiRightProjectionFrame.hu ChiRightProjectionFrame.ha_on_cone ChiRightProjectionFrame.huE_on_cone ChiRightProjectionFrame.haE_on_cone
    ChiRightProjectionFrame.zE_on_cone ChiRightProjectionFrame.source_change ChiRightProjectionFrame.lift_change_on_cone
    ChiRightProjectionFrame.refl_Z ChiRightProjectionFrame.onS ChiRightProjectionFrame.onU ChiRightProjectionFrame.onE
    ChiRightProjectionFrame.old_m ChiRightProjectionFrame.old_prefix ChiRightProjectionFrame.old_lift ChiRightProjectionFrame.post_q
    ChiRightProjectionFrame.post_t ChiRightProjectionFrame.posted_composite ChiRightProjectionFrame.composed_X
    ChiRightProjectionFrame.composite_S ChiRightProjectionFrame.post_r ChiRightProjectionFrame.post_pair ChiRightProjectionFrame.seq
    ChiRightProjectionFrame.new_prefix ChiRightProjectionFrame.pullback_chi_projected_cone_arrow
    ChiRightProjectionFrame.rebased_prefix ChiRightProjectionFrame.posted_readback ChiRightProjectionFrame.projected_prefix
    ChiRightProjectionFrame.prefix_readback ChiRightProjectionFrame.proj_p ChiRightProjectionFrame.moved_prefix
    ChiRightProjectionFrame.q ChiRightProjectionFrame.e ChiRightProjectionFrame.U ChiRightProjectionFrame.P].
  normalize_forward_frame.
  align_displayed_terms.
Qed.

Local Lemma suffix_exact :
  Rb.mapped_outgoing v s W U E e ha z hA zE lt lz w = suffix.
Proof.
  cbv [Rb.mapped_outgoing suffix Forward.suffix PullbackChiLeftProjection.arrow
    ChiLeftConeProjection.pullback_chi_left_cone_arrow ChiLeftConeProjection.pullback_chi_left_rebase_arrow PullbackRebasedArrowProjection.square_rebased].
  normalize_forward_frame. align_displayed_terms.
Qed.

Local Lemma total_path_exact :
  Rb.compare_m v s W U E e hu ha z hU hA zE ls lt lz preU w pref pref_cmp = mp.
Proof.
  cbv [Rb.compare_m DirectedPairPostEndpointRebase.m_path DirectedPairPostEndpointRebase.raw_m
    DirectedPairPostEndpointRebase.raw_prefix DirectedPairPostEndpointRebase.raw_w DirectedPairPostEndpointRebase.moved
    DirectedPairPostEndpointRebase.moved_prefix DirectedPairPostEndpointRebase.raw_post DirectedPairPostEndpointRebase.raw
    DirectedPairPostEndpointRebase.seq_ DirectedPairPostEndpointRebase.move_E DirectedPairPostEndpointRebase.img
    DirectedPairPostEndpointRebase.prefix_back mp pullback_chi_forward_total_arrow_comparison
    Forward.projected Forward.projected_prefix Forward.prefix_path Forward.mU Forward.pU Forward.wU Forward.pair
    Forward.post Forward.move Forward.u_actual Forward.a_actual pullback_chi_projected_cone_arrow
    ChiRightProjectionFrame.pullback_chi_projected_cone_arrow ChiRightProjectionFrame.hu ChiRightProjectionFrame.huE_on_cone
    ChiRightProjectionFrame.zE_on_cone ChiRightProjectionFrame.source_change ChiRightProjectionFrame.U ChiRightProjectionFrame.e
    ChiRightProjectionFrame.P].
  normalize_forward_frame. align_displayed_terms.
Qed.

Local Lemma total_path_type_exact :
  eqT (arrv v s W E hU zE)
    (Rb.mapped v s W U E e hu ha z hU zE ls lz preU w)
    (Rb.expected v s W U E e ha z hU hA zE lt lz w pref) =
  pullback_chi_forward_total_arrow_comparison_type v s S X t G.
Proof.
  unfold pullback_chi_forward_total_arrow_comparison_type.
  fold suffix. rewrite <- suffix_exact.
  cbv [Rb.mapped Rb.expected Rb.raw Rb.pair PullbackRebasedArrowProjection.square_rebased
    PullbackRebasedArrowProjection.zE PullbackRebasedArrowProjection.aE PullbackRebasedArrowProjection.bE
    Forward.projected Forward.seq pullback_chi_projected_cone_arrow
    ChiRightProjectionFrame.pullback_chi_projected_cone_arrow ChiRightProjectionFrame.hu ChiRightProjectionFrame.huE_on_cone
    ChiRightProjectionFrame.zE_on_cone ChiRightProjectionFrame.source_change ChiRightProjectionFrame.U ChiRightProjectionFrame.e
    ChiRightProjectionFrame.P].
  normalize_forward_frame. align_displayed_terms.
Qed.

Local Lemma rebased_equation_exact :
  Rb.rebased v s W U E S X e q p t sq hu ha z hU hA zE ls lt lz preU w pref pref_cmp = r_rebased.
Proof.
  destruct forward_rows_exact as [ml_eq [kl_eq _]].
  unfold Rb.rebased, r_rebased. rewrite projected_equation_exact.
  unfold m, k. rewrite ml_eq, kl_eq.
  unfold m', k'. rewrite displayed_chi_rows. cbn [nth].
  rewrite <- suffix_exact. rewrite total_path_exact.
  cbv [right_cone_rebase Rb.mapped Rb.expected Rb.mapped_outgoing Rb.image_k Rb.image_k'
    Rb.image_prefix Rb.reverse_k Rb.kx Rb.raw Rb.pair Rb.post Rb.move Rb.into Rb.BC Rb.CD Rb.kk
    Rb.from Rb.post_S SquareDirectedPairDistribution.sq0 SquareDirectedPairDistribution.post0 SquareDirectedPairDistribution.post
    Forward.compositeU Forward.kU
    kp pullback_chi_forward_base_arrow_comparison
    pullback_chi_projected_cone_arrow pullback_chi_projected_cone_base
    ChiRightProjectionFrame.pullback_chi_projected_cone_arrow ChiRightProjectionFrame.pullback_chi_projected_cone_base
    ChiRightProjectionFrame.onU ChiRightProjectionFrame.onS ChiRightProjectionFrame.onE ChiRightProjectionFrame.kX
    ChiRightProjectionFrame.post_t ChiRightProjectionFrame.finish ChiRightProjectionFrame.midpoint
    ChiRightProjectionFrame.hu ChiRightProjectionFrame.ha_on_cone ChiRightProjectionFrame.huE_on_cone ChiRightProjectionFrame.haE_on_cone
    ChiRightProjectionFrame.zE_on_cone ChiRightProjectionFrame.source_change ChiRightProjectionFrame.lift_change_on_cone
    ChiRightProjectionFrame.refl_Z ChiRightProjectionFrame.q ChiRightProjectionFrame.e ChiRightProjectionFrame.U
    ChiRightProjectionFrame.P PullbackRebasedArrowProjection.right PullbackRebasedArrowProjection.left
    PullbackRebasedArrowProjection.square_left PullbackRebasedArrowProjection.square_right
    PullbackRebasedArrowProjection.left_square PullbackRebasedArrowProjection.right_square
    PullbackRebasedArrowProjection.aE PullbackRebasedArrowProjection.bE PullbackRebasedArrowProjection.aS
    PullbackRebasedArrowProjection.bS PullbackRebasedArrowProjection.onE PullbackRebasedArrowProjection.onS
    PullbackRebasedArrowProjection.l' PullbackRebasedArrowProjection.r' PullbackRebasedArrowProjection.P
    PullbackRebasedArrowProjection.U PullbackRebasedArrowProjection.e PullbackRebasedArrowProjection.q
    PullbackRebasedArrowProjection.sq pullback_rebased_arrow_projection
    Forward.projected Forward.projected_prefix Forward.k_expected Forward.kE Forward.k_path Forward.prefix_path
    Forward.mU Forward.pU Forward.wU Forward.pair Forward.post Forward.move Forward.u_actual Forward.a_actual].
  normalize_forward_frame.
  align_displayed_terms.
Qed.

Local Lemma desired_equation_exact :
  Rb.desired v s W U E X e p ha z hU hA zE lt lz w pref = r'.
Proof.
  unfold r'. rewrite displayed_chi_rows. cbn [nth].
  rewrite <- suffix_exact. unfold Rb.desired. normalize_forward_frame. align_displayed_terms.
Qed.

Local Lemma carrier_exact :
  Rb.equation v s W U E X e p ha z hU hA zE lt lz w pref = C.
Proof.
  unfold C. rewrite ChiRightEquationTransport.right_comparison_shape.
  unfold m', k'. rewrite displayed_chi_rows. cbn [nth].
  rewrite <- suffix_exact.
  cbv [Rb.equation Rb.image_m' Rb.image_prefix Rb.image_k' Rb.pair Rb.expected Rb.into Rb.post
    ChiRightEquationTransport.old_equation_type ChiRightEquationTransport.old_prefix
    ChiRightConeRebase.right_cone_equation ChiRightConeRebase.image ChiRightConeRebase.composite
    ChiRightConeRebase.on ChiRightConeRebase.prefix_compose ChiRestrictionEquation.seq_].
  normalize_forward_frame. align_displayed_terms.
Qed.

Local Lemma forward_top_shape :
  rebased_square_directed_pair_distribution_type v s W U E S X e q p t sq
    hu ha z hU hA zE ls lt lz preU w pref pref_cmp = pullback_chi_forward_top_type.
Proof.
  unfold rebased_square_directed_pair_distribution_type, pullback_chi_forward_top_type.
  now rewrite rebased_equation_exact, desired_equation_exact, carrier_exact.
Qed.

Local Lemma prefix_path_type_exact :
  pullback_chi_prefix_projection_type v s W V U E h e uU aU u a
    (Forward.source_beta v s S X t G) (Forward.target_beta v s S X t G) ellU ell =
  eqT (arrv v s W E hU hA) (Rb.raw_pref v s W U E e hu ha hU hA ls lt preU) pref.
Proof.
  pose proof (ChiRightProjectionFrame.prefix_readback_shape v s E S X p t V uU aU ellU u a ell
    (Forward.source_beta v s S X t G) (Forward.target_beta v s S X t G) W h) as shape.
  cbv [U e Forward.U Forward.e Forward.E Forward.p E p PullbackChiFrame.U
    PullbackChiFrame.P PullbackChiFrame.E PullbackChiFrame.p
    ChiRightProjectionFrame.U ChiRightProjectionFrame.e ChiRightProjectionFrame.P] in shape |- *.
  rewrite shape.
  cbv [Rb.raw_pref ChiRightProjectionFrame.projected_prefix ChiRightProjectionFrame.new_prefix
    ChiRightProjectionFrame.old_lift ChiRightProjectionFrame.source_change ChiRightProjectionFrame.lift_change_on_cone
    ChiRightProjectionFrame.hu ChiRightProjectionFrame.ha_on_cone ChiRightProjectionFrame.huE_on_cone
    ChiRightProjectionFrame.haE_on_cone ChiRightProjectionFrame.e ChiRightProjectionFrame.P ChiRightProjectionFrame.U
    PullbackRebasedArrowProjection.rebased PullbackRebasedArrowProjection.e PullbackRebasedArrowProjection.U
    PullbackRebasedArrowProjection.P].
  normalize_forward_frame. align_displayed_terms.
Qed.

Theorem pullback_chi_forward_top_comparison_typed Σ Γ :
  definitions_ok Σ -> derivable Σ (j_tm Γ S star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ t (mapT S X)) -> Forall (derivable Σ) (families_ok Γ [Fibration X v s G]) ->
  derivable Σ (j_tm Γ pullback_chi_forward_top_comparison pullback_chi_forward_top_type).
Proof.
  intros registry St Xt tt family.
  destruct (PullbackChiRightProjection.right_projection_frame_typed v s S X t G Σ Γ registry St Xt tt family)
    as (Et & _ & _ & pt & _ & Vt & uUt & aUt & ellUt & ut & atype & ellt & src & dst & comparison).
  pose proof (pull_typed Σ Γ E S X p t registry Et St Xt pt tt) as Ut.
  pose proof (pull_first_projection_typed Σ Γ E S X p t registry Et St Xt pt tt) as et.
  destruct (pull_second_projection_and_cell_typed Σ Γ E S X p t registry Et St Xt pt tt) as [qt sqt].
  destruct (lax_comma_generators_typed Σ Γ v s V U aU registry Vt Ut aUt) as (Wt & ht & zt & wt).
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Vt Ut ht uUt) as hut.
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Vt Ut ht aUt) as hat.
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Vt Et ht ut) as hUt.
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Vt Et ht atype) as hAt.
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Ut Et zt et) as zEt.
  pose proof (pullback_chi_source_change_typed Σ Γ W V U E h uU u e
    (Forward.source_beta v s S X t G) registry Wt Vt Ut Et ht uUt ut et src) as lst.
  pose proof (pullback_chi_source_change_typed Σ Γ W V U E h aU a e
    (Forward.target_beta v s S X t G) registry Wt Vt Ut Et ht aUt atype et dst) as ltt.
  pose proof (unary_map_refl_typed _ _ _ _ _ Wt Et zEt) as lzt.
  pose proof (pre_lift_cell_typed Σ Γ v s W V U h uU aU ellU registry Wt Vt Ut ht uUt aUt ellUt) as preUt.
  pose proof (pre_lift_cell_typed Σ Γ v s W V E h u a ell registry Wt Vt Et ht ut atype ellt) as preft.
  pose proof (pullback_chi_prefix_projection_typed v s W V U E h e uU aU u a
    (Forward.source_beta v s S X t G) (Forward.target_beta v s S X t G) ellU ell
    (Forward.comparison v s S X t G) Σ Γ registry Wt Vt Ut Et ht et uUt aUt ut atype src dst ellUt ellt comparison) as prefc.
  destruct (pullback_chi_forward_total_arrow_comparison_typed v s S X t G Σ Γ registry St Xt tt family) as [mpt _].
  fold mp in mpt.
  rewrite <- total_path_type_exact, <- total_path_exact in mpt.
  rewrite <- forward_top_shape.
  refine (rebased_square_directed_pair_distribution_typed v s W U E S X e q p t sq
    hu ha z hU hA zE ls lt lz preU w pref pref_cmp Σ Γ
    registry Wt Ut Et St Xt et qt pt tt sqt hut hat zt hUt hAt zEt lst ltt lzt preUt wt preft _ mpt).
  rewrite prefix_path_type_exact in prefc.
  exact prefc.
Qed.

Local Lemma carrier_total_arrow_type_exact :
  pullback_chi_forward_total_arrow_comparison_type v s S X t G =
  eqT (arrv v s W E (thenm W V E h u) zE) m m'.
Proof.
  destruct forward_rows_exact as [ml_eq _].
  unfold m, m'. rewrite ml_eq, displayed_chi_rows. cbn [nth].
  cbv [pullback_chi_forward_total_arrow_comparison_type Forward.projected Forward.seq
    pullback_chi_projected_cone_arrow ChiRightProjectionFrame.pullback_chi_projected_cone_arrow
    ChiRightProjectionFrame.hu ChiRightProjectionFrame.huE_on_cone ChiRightProjectionFrame.zE_on_cone
    ChiRightProjectionFrame.source_change ChiRightProjectionFrame.U ChiRightProjectionFrame.e ChiRightProjectionFrame.P].
  normalize_forward_frame. align_displayed_terms.
Qed.

Local Lemma carrier_base_arrow_type_exact :
  pullback_chi_forward_base_arrow_comparison_type v s S X t G =
  eqT (right_cone_base_type v s E X p V a W h zE) k k'.
Proof.
  destruct forward_rows_exact as [_ [kl_eq _]].
  unfold k, k'. rewrite kl_eq, displayed_chi_rows. cbn [nth].
  cbv [pullback_chi_forward_base_arrow_comparison_type right_cone_base_type Forward.kE Forward.k_expected].
  normalize_forward_frame. align_displayed_terms.
Qed.

Local Definition forward_square_from_top rp :=
  let middle := ChiRightConeCarrierComparison.right_cone_carrier_comparison
    v s E X p V u a ell W h zE m k r m' k' r' mp kp rp in
  let back := reverse_map_equality W (gen RE 0) restricted right last in
  let chain := cylinder_endpoint_chain W (gen RE 0) in
  chain projected right restricted (chain projected left right first middle) back.

Local Lemma forward_square_from_top_typed Σ Γ rp :
  definitions_ok Σ -> derivable Σ (j_tm Γ S star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ t (mapT S X)) -> Forall (derivable Σ) (families_ok Γ [Fibration X v s G]) ->
  derivable Σ (j_tm Γ rp pullback_chi_forward_top_type) ->
  derivable Σ (j_tm Γ (forward_square_from_top rp) (eqm W (gen RE 0) projected restricted)).
Proof.
  intros registry St Xt tt family rp_t.
  destruct (PullbackChiRightProjection.right_projection_frame_typed v s S X t G Σ Γ registry St Xt tt family)
    as (Et & _ & _ & pt & _ & Vt & _ & _ & _ & ut & atype & ellt & _).
  pose proof (pullback_chi_forward_right_readback_typed v s S X t G Σ Γ registry St Xt tt family) as first_t.
  pose proof (pullback_chi_forward_left_readback_typed v s S X t G Σ Γ registry St Xt tt family) as last_t.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry first_t)) as left_eq.
  apply typed_cell_endpoints in left_eq as [projected_t left_t].
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry last_t)) as right_eq.
  apply typed_cell_endpoints in right_eq as [restricted_t right_t].
  pose proof left_t as lrows. pose proof right_t as rrows.
  change (derivable Σ (j_tm Γ (lft RE [r;k;m;zE;h;W] 0) (mapT W (gen RE 0)))) in lrows.
  change (derivable Σ (j_tm Γ (lft RE [r';k';m';zE;h;W] 0) (mapT W (gen RE 0)))) in rrows.
  apply term_derivation_iff in lrows as (pls & lr & lps).
  apply term_derivation_iff in rrows as (prs & rr & rps).
  destruct (lift_rule_inputs _ _ _ _ _ _ _ lr lps) as (_ & _ & _ & largs).
  destruct (lift_rule_inputs _ _ _ _ _ _ _ rr rps) as (_ & _ & _ & rargs).
  destruct (read_right_cone Σ Γ v s E X p V u a ell W h zE m k r largs) as (lbase & kt & rt).
  destruct (read_right_cone Σ Γ v s E X p V u a ell W h zE m' k' r' rargs) as (rbase & k't & _).
  destruct (pullback_chi_forward_total_arrow_comparison_typed v s S X t G Σ Γ registry St Xt tt family)
    as [mpt kpt].
  fold mp in mpt. fold kp in kpt.
  rewrite carrier_total_arrow_type_exact in mpt.
  rewrite carrier_base_arrow_type_exact in kpt.
  pose proof (ChiRightConeCarrierComparison.right_cone_carrier_comparison_typed
    v s E X p V u a ell W h zE m k r m' k' r' mp kp rp Σ Γ
    registry Et Xt pt Vt ut atype ellt lbase kt rt rbase k't mpt kpt rp_t) as middle.
  destruct (Logic.proj1 (maps_formation_iff Σ Γ [W] (gen RE 0))
    (Logic.proj2 (term_presupposition _ _ _ _ registry left_t))) as (_ & REt & Ws).
  pose proof (Forall_inv Ws) as Wt.
  pose proof (reverse_map_equality_typed Σ Γ W (gen RE 0) restricted right last Wt REt restricted_t right_t last_t) as back.
  pose proof (cylinder_endpoint_chain_typed _ _ W (gen RE 0) projected left right _ _
    Wt REt projected_t left_t right_t first_t middle) as prefix.
  exact (cylinder_endpoint_chain_typed _ _ W (gen RE 0) projected right restricted _ _
    Wt REt projected_t right_t restricted_t prefix back).
Qed.
Definition pullback_chi_forward_square :=
  forward_square_from_top pullback_chi_forward_top_comparison.

Theorem pullback_chi_forward_square_typed Σ Γ :
  definitions_ok Σ -> derivable Σ (j_tm Γ S star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ t (mapT S X)) -> Forall (derivable Σ) (families_ok Γ [Fibration X v s G]) ->
  derivable Σ (j_tm Γ pullback_chi_forward_square (eqm W (gen RE 0) projected restricted)).
Proof.
  intros registry St Xt tt family.
  exact (forward_square_from_top_typed Σ Γ pullback_chi_forward_top_comparison registry St Xt tt family
    (pullback_chi_forward_top_comparison_typed Σ Γ registry St Xt tt family)).
Qed.
End Square.
