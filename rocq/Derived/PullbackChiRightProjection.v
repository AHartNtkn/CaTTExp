(* The projected arrow coordinates of the actual right cone. *)
From Stdlib Require Import Lia.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import DirectedArrowEquality DirectedPostcompositionPair
  FamilyPullbackCommaTyping FamilyPullbackDirectedLift FamilyPullbackLifts
  FibrationPremiseTyping FibrationUnaryWhiskering ProductProjectionTyping
  PullbackChiFrame PullbackChiPrefixProjection LiftCarrierFormation TermFormation Presupposition PullbackFormation PullbackLiftTotalArrow PullbackRebasedArrowProjection RestrictedLiftProjection
  DirectedArrowPrecomposition UnaryArrowTransport UnaryMapEquations UnaryWhiskeringEquations LaxCommaProjectionTransport.
From CaTTExp.Derived Require Import ChiRightConeTyping ChiSourceChange ChiRightEquationTransport ChiConeStructures FibrationCommaTyping PullbackChiLeftProjection PullbackChiRightFields.
Import ListNotations.

Local Opaque thenm postc pre glue reverse_map_equality.
Section RightProjection.
Context (v : sign) (s : side) (S X t : tm) (G : list tm).
Local Definition E := part_of G 0.
Local Definition p := part_of G 1.
Local Definition a := part_of G 2.
Local Definition o := part_of G 3.
Local Definition ell := part_of G 4.
Local Definition c := part_of G 5.
Local Definition P := pull_sg E S X p t.
Local Definition U := gen P 0.
Local Definition q := gen P 2.
Local Definition V := comma v s U S q 0.
Local Definition u := comma v s U S q 1.
Local Definition a' := pullback_lift_target v s E S X p t a o.
Local Definition ell' := family_pullback_directed_lift v s E S X p t a o ell c.
Local Definition H := PullbackChiRightFields.H v s S X t G.
Local Definition e := gen P 1.
Local Definition T := comma v s E X p 0.
Local Definition h0 := pullback_comma_map v s E S X p t.
Local Definition uE := thenm V T E h0 (comma v s E X p 1).
Local Definition aE := thenm V T E h0 a.
Local Definition beta := cone_beta (comma_sg v s E X p) (pullback_comma_args v s E S X p t) 1.
Local Definition ellE := pre_lift_cell v s V T E h0 (comma v s E X p 1) a ell.
Local Definition projected_right_signature := pulled_chi_restricted_right v s S X t G.

Section Cone.
Context (W h z m k r : tm).
Local Definition zE_on_cone := thenm W U E z e.
Local Definition hu := thenm W V U h u.
Local Definition ha_on_cone := thenm W V U h a'.
Local Definition huE_on_cone := thenm W V E h uE.
Local Definition haE_on_cone := thenm W V E h aE.
Local Definition source_change := pullback_chi_source_change W V U E h u uE e
  (reverse_map_equality V E uE (thenm V U E u e) beta).
Local Definition lift_change_on_cone := pullback_chi_source_change W V U E h a' aE e
  (pullback_lift_target_to_total v s E S X p t a o).

Definition pullback_chi_projected_cone_arrow :=
  PullbackLiftTotalArrow.move_lift_leg v s W E (thenm W U E hu e) zE_on_cone huE_on_cone zE_on_cone
    source_change (reflT (mapT W E) zE_on_cone) (post_lift_cell v s W U E hu z m e).
Local Definition new_prefix := pre_lift_cell v s W V E h uE aE ellE.
Local Definition onU f := thenm W U S f q.
Local Definition onS f := thenm W S X f t.
Local Definition onE f := thenm W E X f p.
Local Definition old_lift := pre_lift_cell v s W V U h u a' ell'.
Local Definition post_q a b cell := post_lift_cell v s W U S a b cell q.
Local Definition post_t a b cell := post_lift_cell v s W S X a b cell t.
Local Definition old_m := post_q hu z m.
Local Definition old_prefix := post_q hu ha_on_cone old_lift.
Local Definition mX := post_t (onU hu) (onU z) old_m.
Local Definition pX := post_t (onU hu) (onU ha_on_cone) old_prefix.
Local Definition kX := post_t (onU ha_on_cone) (onU z) k.
Local Definition good_m := post_lift_cell v s W E X huE_on_cone zE_on_cone pullback_chi_projected_cone_arrow p.
Local Definition good_prefix := post_lift_cell v s W E X huE_on_cone haE_on_cone new_prefix p.
Local Definition refl_Z := reflT (mapT W E) zE_on_cone.
Local Definition start := PullbackRebasedArrowProjection.left W E S X p t hu huE_on_cone source_change.
Local Definition midpoint := PullbackRebasedArrowProjection.right W E S X p t ha_on_cone haE_on_cone lift_change_on_cone.
Local Definition finish := PullbackRebasedArrowProjection.right W E S X p t z zE_on_cone refl_Z.
Definition pullback_chi_projected_cone_base :=
  PullbackLiftTotalArrow.move_lift_leg v s W X (onS (onU ha_on_cone)) (onS (onU z))
    (onE haE_on_cone) (onE zE_on_cone) midpoint finish kX.

Local Definition seq := DirectedPostcompositionPair.seq_ v s W.
Local Definition composite_S := seq S (onU hu) (onU ha_on_cone) (onU z) old_prefix k.
Local Definition composed_X := seq X (onS (onU hu)) (onS (onU ha_on_cone)) (onS (onU z)) pX kX.
Local Definition posted_composite := post_t (onU hu) (onU z) composite_S.
Local Definition post_r := post_lift_arrow_equation v s W S X t (onU hu) (onU z) old_m composite_S r.
Local Definition post_pair := postcompose_directed_pair v s W S X t (onU hu) (onU ha_on_cone) (onU z) old_prefix k.
Local Definition eq_old := directed_arrow_equality_chain v s W X (onS (onU hu)) (onS (onU z))
  mX posted_composite composed_X post_r post_pair.
Local Definition eq_m := pullback_rebased_arrow_projection v s W E S X p t hu z huE_on_cone zE_on_cone source_change refl_Z m.
Local Definition projected_prefix :=
  PullbackRebasedArrowProjection.rebased v s W E S X p t hu ha_on_cone huE_on_cone haE_on_cone source_change lift_change_on_cone old_lift.
Local Definition source_beta := reverse_map_equality V E uE (thenm V U E u e) beta.
Local Definition target_beta := pullback_lift_target_to_total v s E S X p t a o.
Local Definition prefix_readback :=
  pullback_chi_prefix_projection v s W V U E h e u a' uE aE source_beta target_beta ell' ellE
    (family_pullback_directed_lift_comparison v s E S X p t a o ell c).
Local Definition posted_readback := post_lift_arrow_equation v s W E X p huE_on_cone haE_on_cone projected_prefix new_prefix prefix_readback.
Local Definition rebased_prefix := post_lift_cell v s W E X huE_on_cone haE_on_cone projected_prefix p.
Local Definition proj_p := pullback_rebased_arrow_projection v s W E S X p t hu ha_on_cone huE_on_cone haE_on_cone source_change lift_change_on_cone old_lift.
Local Definition moved_prefix := PullbackLiftTotalArrow.move_lift_leg v s W X
  (onS (onU hu)) (onS (onU ha_on_cone)) (onE huE_on_cone) (onE haE_on_cone) start midpoint pX.
Local Definition eq_prefix := LaxCommaProjectionTransport.chain v s W X (onE huE_on_cone) (onE haE_on_cone)
  rebased_prefix good_prefix moved_prefix posted_readback proj_p.

Definition pullback_chi_projected_cone_equation :=
  precompose_directed_transport v s W X (onS (onU hu)) (onS (onU ha_on_cone)) (onS (onU z))
    (onE huE_on_cone) (onE haE_on_cone) (onE zE_on_cone) start midpoint finish mX pX kX good_m good_prefix eq_old eq_m eq_prefix.

Local Lemma old_equation_shape :
  right_cone_comparison_type v s U S q V u a' ell' W h z m k =
  eqT (arrv v s W S (onU hu) (onU z)) old_m composite_S.
Proof.
  rewrite right_comparison_shape.
  cbv [ChiRightEquationTransport.old_equation_type ChiRightEquationTransport.old_prefix
    ChiRightConeRebase.right_cone_equation ChiRightConeRebase.image ChiRightConeRebase.composite
    ChiRightConeRebase.on ChiRightConeRebase.prefix_compose ChiRestrictionEquation.seq_
    onU hu ha_on_cone old_lift old_m old_prefix post_q composite_S seq DirectedPostcompositionPair.seq_].
  reflexivity.
Qed.

Local Lemma projected_equation_shape :
  right_cone_comparison_type v s E X p V uE aE ellE W h zE_on_cone
    pullback_chi_projected_cone_arrow pullback_chi_projected_cone_base =
  precompose_directed_transport_type v s W X (onS (onU hu)) (onS (onU ha_on_cone)) (onS (onU z))
    (onE huE_on_cone) (onE haE_on_cone) (onE zE_on_cone) start midpoint finish mX pX kX good_m good_prefix.
Proof.
  rewrite right_comparison_shape.
  cbv [ChiRightEquationTransport.old_equation_type ChiRightEquationTransport.old_prefix
    ChiRightConeRebase.right_cone_equation ChiRightConeRebase.image ChiRightConeRebase.composite
    ChiRightConeRebase.on ChiRightConeRebase.prefix_compose ChiRestrictionEquation.seq_
    DirectedArrowPrecomposition.precompose_directed_transport_type DirectedArrowPrecomposition.seq_
    pullback_chi_projected_cone_base
    good_m good_prefix zE_on_cone huE_on_cone haE_on_cone onE onS onU start midpoint finish refl_Z kX post_t new_prefix].
  reflexivity.
Qed.

Local Lemma comma_prefix_comparison_shape :
  family_pullback_directed_lift_comparison_type v s E S X p t a o ell c =
  eqT (arrv v s V E (thenm V U E u e) (thenm V U E a' e))
    (post_lift_cell v s V U E u a' ell' e)
    (PullbackLiftTotalArrow.move_lift_leg v s V E uE aE (thenm V U E u e) (thenm V U E a' e)
      source_beta target_beta ellE).
Proof.
  cbv [family_pullback_directed_lift_comparison_type pullback_lift_total_arrow
    PullbackLiftTotalArrow.start PullbackLiftTotalArrow.finish PullbackLiftTotalArrow.arrow
    PullbackLiftTotalArrow.old_source PullbackLiftTotalArrow.old_target PullbackLiftTotalArrow.new_source
    PullbackLiftTotalArrow.new_target PullbackLiftTotalArrow.h PullbackLiftTotalArrow.R PullbackLiftTotalArrow.T
    PullbackLiftTotalArrow.W PullbackLiftTotalArrow.Q PullbackLiftTotalArrow.g PullbackLiftTotalArrow.B
    PullbackLiftTotalArrow.q PullbackLiftTotalArrow.e PullbackLiftTotalArrow.P PullbackLiftTotalArrow.target
    FamilyPullbackDirectedLift.Q FamilyPullbackDirectedLift.W FamilyPullbackDirectedLift.target
    FamilyPullbackDirectedLift.U FamilyPullbackDirectedLift.e FamilyPullbackDirectedLift.q FamilyPullbackDirectedLift.P
    uE aE h0 ellE source_beta target_beta beta u V U a' P q e T ell'
    comma pullback_comma_first_beta].
  reflexivity.
Qed.

Local Lemma prefix_readback_shape :
  pullback_chi_prefix_projection_type v s W V U E h e u a' uE aE source_beta target_beta ell' ellE =
  eqT (arrv v s W E huE_on_cone haE_on_cone) projected_prefix new_prefix.
Proof.
  cbv [pullback_chi_prefix_projection_type PullbackChiPrefixProjection.step0
    PullbackChiPrefixProjection.on PullbackChiPrefixProjection.move_end PullbackChiPrefixProjection.move
    PullbackChiPrefixProjection.raw_a PullbackChiPrefixProjection.raw_b PullbackChiPrefixProjection.ha PullbackChiPrefixProjection.hb
    PullbackChiPrefixProjection.first PullbackChiPrefixProjection.left PullbackChiPrefixProjection.right
    PullbackChiPrefixProjection.post PullbackChiPrefixProjection.pre PullbackChiPrefixProjection.old
    PullbackRebasedArrowProjection.rebased PullbackRebasedArrowProjection.aE PullbackRebasedArrowProjection.bE
    PullbackRebasedArrowProjection.zE PullbackRebasedArrowProjection.U PullbackRebasedArrowProjection.e PullbackRebasedArrowProjection.P
    projected_prefix old_lift new_prefix source_change lift_change_on_cone source_beta target_beta hu ha_on_cone huE_on_cone haE_on_cone].
  reflexivity.
Qed.

Local Ltac unfold_rebased_projection :=
  cbv [pullback_rebased_arrow_projection_type PullbackRebasedArrowProjection.projected
    PullbackRebasedArrowProjection.result PullbackRebasedArrowProjection.move PullbackRebasedArrowProjection.X_arrow_S
    PullbackRebasedArrowProjection.onE PullbackRebasedArrowProjection.onS PullbackRebasedArrowProjection.aS PullbackRebasedArrowProjection.bS
    PullbackRebasedArrowProjection.zS PullbackRebasedArrowProjection.q PullbackRebasedArrowProjection.P PullbackRebasedArrowProjection.U
    moved_prefix start midpoint finish pX mX onU onS onE post_t post_q old_prefix old_m good_m
    pullback_chi_projected_cone_arrow PullbackRebasedArrowProjection.rebased PullbackRebasedArrowProjection.zE
    PullbackRebasedArrowProjection.aE PullbackRebasedArrowProjection.bE PullbackRebasedArrowProjection.e
    rebased_prefix projected_prefix refl_Z e q U P PullbackRebasedArrowProjection.left PullbackRebasedArrowProjection.right
    PullbackRebasedArrowProjection.left_square PullbackRebasedArrowProjection.right_square
    PullbackRebasedArrowProjection.l' PullbackRebasedArrowProjection.r'].

Local Lemma rebased_prefix_type_shape :
  pullback_rebased_arrow_projection_type v s W E S X p t hu ha_on_cone huE_on_cone haE_on_cone source_change lift_change_on_cone old_lift =
  eqT (arrv v s W X (onE huE_on_cone) (onE haE_on_cone)) rebased_prefix moved_prefix.
Proof. unfold_rebased_projection. reflexivity. Qed.

Local Lemma rebased_m_type_shape :
  pullback_rebased_arrow_projection_type v s W E S X p t hu z huE_on_cone zE_on_cone source_change refl_Z m =
  eqT (arrv v s W X (onE huE_on_cone) (onE zE_on_cone)) good_m
    (PullbackLiftTotalArrow.move_lift_leg v s W X (onS (onU hu)) (onS (onU z))
      (onE huE_on_cone) (onE zE_on_cone) start finish mX).
Proof. unfold_rebased_projection. reflexivity. Qed.

Local Definition projected_right_args := [pullback_chi_projected_cone_equation;
  pullback_chi_projected_cone_base; pullback_chi_projected_cone_arrow; zE_on_cone; h; W].
Definition pullback_chi_project_cone := lft projected_right_signature projected_right_args 0.

Local Lemma pullback_chi_project_cone_from_coordinates Σ Γ :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ E star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ p (mapT E X)) -> derivable Σ (j_tm Γ V star) ->
  derivable Σ (j_tm Γ uE (mapT V E)) -> derivable Σ (j_tm Γ aE (mapT V E)) ->
  derivable Σ (j_tm Γ ellE (arrv v s V E uE aE)) ->
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ h (mapT W V)) ->
  derivable Σ (j_tm Γ zE_on_cone (mapT W E)) ->
  derivable Σ (j_tm Γ pullback_chi_projected_cone_arrow (arrv v s W E huE_on_cone zE_on_cone)) ->
  derivable Σ (j_tm Γ pullback_chi_projected_cone_base (right_cone_base_type v s E X p V aE W h zE_on_cone)) ->
  derivable Σ (j_tm Γ pullback_chi_projected_cone_equation
    (right_cone_comparison_type v s E X p V uE aE ellE W h zE_on_cone
      pullback_chi_projected_cone_arrow pullback_chi_projected_cone_base)) ->
  derivable Σ (j_tm Γ pullback_chi_project_cone (mapT W (gen projected_right_signature 0))).
Proof.
  intros checked Et Xt pt Vt uEt aEt liftEt Wt ht zEt projected_m_type projected_k_type typed_equation.
  destruct (chi_right_structure Σ Γ v s E X p V uE aE ellE checked Et Xt pt Vt uEt aEt liftEt)
    as [formed _].
  pose proof (chi_into_left_typed Σ Γ v s E V uE W h zE_on_cone pullback_chi_projected_cone_arrow
    checked Et Vt uEt Wt ht zEt projected_m_type) as left_form.
  apply term_derivation_iff in left_form as (ps & row & premises).
  set (L := Lsg v s V E uE).
  set (ls := [pullback_chi_projected_cone_arrow;zE_on_cone;h;W]).
  change (rule_tm Σ Γ (lft L ls 0) = Some (ps, mapT W (gen L 0))) in row.
  destruct (lift_rule_inputs Σ Γ L ls 0 _ ps row premises) as (_ & _ & _ & left_args).
  exact (right_cone_lift_typed Σ Γ v s E X p V uE aE ellE W h zE_on_cone
    pullback_chi_projected_cone_arrow pullback_chi_projected_cone_base pullback_chi_projected_cone_equation
    formed left_args projected_k_type typed_equation).
Qed.

Theorem pullback_chi_project_cone_coordinates_typed Σ Γ :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ S star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ t (mapT S X)) ->
  Forall (derivable Σ) (families_ok Γ [Fibration X v s G]) ->
  derivable Σ (j_tm Γ W star) ->
  derivable Σ (j_tm Γ h (mapT W V)) ->
  derivable Σ (j_tm Γ z (mapT W U)) ->
  derivable Σ (j_tm Γ m (arrv v s W U hu z)) ->
  derivable Σ (j_tm Γ k (right_cone_base_type v s U S q V a' W h z)) ->
  derivable Σ (j_tm Γ r (right_cone_comparison_type v s U S q V u a' ell' W h z m k)) ->
  derivable Σ (j_tm Γ pullback_chi_projected_cone_arrow (arrv v s W E huE_on_cone zE_on_cone)) /\
  derivable Σ (j_tm Γ pullback_chi_projected_cone_base (right_cone_base_type v s E X p V aE W h zE_on_cone)) /\
  derivable Σ (j_tm Γ pullback_chi_projected_cone_equation
    (right_cone_comparison_type v s E X p V uE aE ellE W h zE_on_cone
      pullback_chi_projected_cone_arrow pullback_chi_projected_cone_base)) /\
  derivable Σ (j_tm Γ pullback_chi_project_cone (mapT W (gen projected_right_signature 0))).
Proof.
  intros checked St Xt tt family Wt ht zt mt kt rt.
  pose proof (fun i => fibration_part_typed Σ Γ X v s G i family) as fields.
  pose proof (fields 0 ltac:(cbv; lia)) as Et.
  pose proof (fields 1 ltac:(cbv; lia)) as pt.
  pose proof (fields 2 ltac:(cbv; lia)) as a_type.
  destruct (ordinary_family_pullback_lift_targets_typed Σ Γ v s S X t G checked Xt St tt family)
    as (Ut & qt & a't & _ & target_eq).
  destruct (family_pullback_comma_typed Σ Γ v s E S X p t checked Et St Xt pt tt)
    as (Vt & Tt & _ & _ & h0t & bt & _).
  destruct (lax_comma_generators_typed Σ Γ v s U S q checked Ut St qt) as (_ & ut & _).
  destruct (lax_comma_generators_typed Σ Γ v s E X p checked Et Xt pt) as (_ & old_u_type & _).
  pose proof (pull_first_projection_typed Σ Γ E S X p t checked Et St Xt pt tt) as et.
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Vt Ut ht ut) as hut.
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Vt Ut ht a't) as hat.
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Ut Et zt et) as zEt.
  pose proof (thenm_typed _ _ _ _ _ _ _ Vt Tt Et h0t old_u_type) as uEt.
  pose proof (thenm_typed _ _ _ _ _ _ _ Vt Tt Et h0t a_type) as aEt.
  pose proof (thenm_typed _ _ _ _ _ _ _ Vt Ut Et ut et) as ue_type.
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Vt Et ht uEt) as huEt.
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Vt Et ht aEt) as haEt.
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Ut Et hut et) as actual_source_type.
  pose proof (reverse_map_equality_typed Σ Γ V E uE (thenm V U E u e) beta Vt Et uEt ue_type bt) as old_source.
  pose proof (pullback_chi_source_change_typed Σ Γ W V U E h u uE e _
    checked Wt Vt Ut Et ht ut uEt et old_source) as source_change_type.
  pose proof (pullback_chi_source_change_typed Σ Γ W V U E h a' aE e _
    checked Wt Vt Ut Et ht a't aEt et target_eq) as lift_change_type.
  pose proof (post_lift_cell_typed Σ Γ v s W U E hu z m e checked Wt Ut Et hut zt mt et) as posted.
  pose proof (unary_map_refl_typed Σ Γ W E zE_on_cone Wt Et zEt) as refl_Z_type.
  pose proof (PullbackLiftTotalArrow.move_lift_leg_typed Σ Γ v s W E (thenm W U E hu e) zE_on_cone huE_on_cone zE_on_cone
    source_change refl_Z _ Wt Et actual_source_type zEt huEt zEt source_change_type refl_Z_type posted)
    as projected_m_type.
  destruct (pull_second_projection_and_cell_typed Σ Γ E S X p t checked Et St Xt pt tt) as [q_type _].
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Ut St hut q_type) as huSt.
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Ut St hat q_type) as haSt.
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Ut St zt q_type) as zSt.
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt St Xt huSt tt) as start_old.
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt St Xt haSt tt) as middle_old.
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt St Xt zSt tt) as finish_old.
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Et Xt huEt pt) as start_new.
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Et Xt haEt pt) as middle_new.
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Et Xt zEt pt) as finish_new.
  pose proof (fields 3 ltac:(cbv; lia)) as ot.
  pose proof (fields 4 ltac:(cbv; lia)) as ellt.
  pose proof (fields 5 ltac:(cbv; lia)) as ct.
  destruct (family_pullback_lift_and_projection_equation_typed v s E S X p t a o ell c Σ Γ
    checked Et St Xt pt tt a_type ot ellt ct) as [ell't _].
  pose proof (pre_lift_cell_typed Σ Γ v s W V U h u a' ell' checked Wt Vt Ut ht ut a't ell't) as liftUt.
  pose proof (pre_lift_cell_typed Σ Γ v s V T E h0 (comma v s E X p 1) a ell
    checked Vt Tt Et h0t old_u_type a_type ellt) as liftEt.
  pose proof (pre_lift_cell_typed Σ Γ v s W V E h uE aE ellE checked Wt Vt Et ht uEt aEt liftEt) as restrictedt.
  pose proof (post_lift_cell_typed Σ Γ v s W U S hu z m q checked Wt Ut St hut zt mt q_type) as old_mt.
  pose proof (post_lift_cell_typed Σ Γ v s W U S hu ha_on_cone old_lift q checked Wt Ut St hut hat liftUt q_type) as old_pt.
  pose proof (post_lift_cell_typed Σ Γ v s W S X (onU hu) (onU z) old_m t checked Wt St Xt huSt zSt old_mt tt)
    as mXt.
  pose proof (post_lift_cell_typed Σ Γ v s W S X (onU hu) (onU ha_on_cone) old_prefix t checked Wt St Xt huSt haSt old_pt tt)
    as pXt.
  pose proof (post_lift_cell_typed Σ Γ v s W S X (onU ha_on_cone) (onU z) k t checked Wt St Xt haSt zSt kt tt)
    as kXt.
  pose proof (post_lift_cell_typed Σ Γ v s W E X huE_on_cone zE_on_cone pullback_chi_projected_cone_arrow p
    checked Wt Et Xt huEt zEt projected_m_type pt) as good_mt.
  pose proof (post_lift_cell_typed Σ Γ v s W E X huE_on_cone haE_on_cone new_prefix p checked Wt Et Xt huEt haEt restrictedt pt)
    as good_pt.
  change (derivable Σ (j_tm Γ r (right_cone_comparison_type v s U S q V u a' ell' W h z m k))) in rt.
  rewrite old_equation_shape in rt.
  pose proof (LaxCommaProjectionTransport.directed_equality_endpoints Σ Γ v s W S (onU hu) (onU z)
    old_m composite_S r checked rt) as [_ comp_St].
  pose proof (post_lift_arrow_equation_typed Σ Γ v s W S X t (onU hu) (onU z) old_m composite_S r
    Wt St Xt tt huSt zSt old_mt comp_St rt) as posted_rt.
  pose proof (postcompose_directed_pair_typed Σ Γ v s W S X t (onU hu) (onU ha_on_cone) (onU z) old_prefix k
    Wt St Xt tt huSt haSt zSt old_pt kt) as pairt.
  pose proof (RestrictedLiftProjection.chain_typed_from_equations v s W Σ Γ X (onS (onU hu)) (onS (onU z))
    mX posted_composite composed_X post_r post_pair checked Wt Xt start_old finish_old posted_rt pairt) as old_eqt.
  destruct (pullback_rebased_arrow_projection_typed v s W E S X p t hu z huE_on_cone zE_on_cone source_change refl_Z m Σ Γ
    checked Wt Et St Xt pt tt hut zt huEt zEt source_change_type refl_Z_type mt) as (startt & finisht & eq_mt).
  destruct (pullback_rebased_arrow_projection_typed v s W E S X p t hu ha_on_cone huE_on_cone haE_on_cone source_change lift_change_on_cone old_lift Σ Γ
    checked Wt Et St Xt pt tt hut hat huEt haEt source_change_type lift_change_type liftUt)
    as (_ & middlet & eq_pt).
  rewrite rebased_m_type_shape in eq_mt.
  rewrite rebased_prefix_type_shape in eq_pt.
  pose proof (family_pullback_directed_lift_comparison_typed v s E S X p t a o ell c Σ Γ
    checked Et St Xt pt tt a_type ot ellt ct) as comparison_type.
  rewrite comma_prefix_comparison_shape in comparison_type.
  pose proof (pullback_chi_prefix_projection_typed v s W V U E h e u a' uE aE source_beta target_beta
    ell' ellE _ Σ Γ checked Wt Vt Ut Et ht et ut a't uEt aEt old_source target_eq ell't liftEt comparison_type) as prefix_eqt.
  rewrite prefix_readback_shape in prefix_eqt.
  pose proof (LaxCommaProjectionTransport.directed_equality_endpoints Σ Γ v s W E huE_on_cone haE_on_cone projected_prefix new_prefix
    prefix_readback checked prefix_eqt) as [projected_prefix_type _].
  pose proof (post_lift_arrow_equation_typed Σ Γ v s W E X p huE_on_cone haE_on_cone projected_prefix new_prefix _ Wt Et Xt pt
    huEt haEt projected_prefix_type restrictedt prefix_eqt) as readback.
  pose proof (LaxCommaProjectionTransport.directed_equality_endpoints Σ Γ v s W X (onE huE_on_cone) (onE haE_on_cone)
    rebased_prefix moved_prefix proj_p checked eq_pt) as [rebased_prefix_type moved_prefix_type].
  pose proof (LaxCommaProjectionTransport.chain_typed Σ Γ v s W X (onE huE_on_cone) (onE haE_on_cone)
    rebased_prefix good_prefix moved_prefix _ _ Wt Xt start_new middle_new rebased_prefix_type good_pt
    moved_prefix_type readback eq_pt) as prefix_eq.
  pose proof (PullbackLiftTotalArrow.move_lift_leg_typed Σ Γ v s W X (onS (onU ha_on_cone)) (onS (onU z))
    (onE haE_on_cone) (onE zE_on_cone) midpoint finish kX Wt Xt middle_old finish_old middle_new finish_new middlet finisht kXt)
    as projected_k_type.
  split; [exact projected_m_type|]. split; [exact projected_k_type|].
  assert (typed_equation : derivable Σ (j_tm Γ pullback_chi_projected_cone_equation
    (right_cone_comparison_type v s E X p V uE aE ellE W h zE_on_cone
      pullback_chi_projected_cone_arrow pullback_chi_projected_cone_base))).
  { rewrite projected_equation_shape.
  pose proof (precompose_directed_transport_typed Σ Γ v s W X (onS (onU hu)) (onS (onU ha_on_cone)) (onS (onU z))
    (onE huE_on_cone) (onE haE_on_cone) (onE zE_on_cone) start midpoint finish mX pX kX good_m good_prefix eq_old eq_m eq_prefix
    Wt Xt start_old middle_old finish_old start_new middle_new finish_new startt middlet finisht
    mXt pXt kXt good_mt good_pt) as typed.
  specialize (typed old_eqt).
  specialize (typed eq_mt).
  specialize (typed prefix_eq).
    exact typed. }
  split; [exact typed_equation|].
  exact (pullback_chi_project_cone_from_coordinates Σ Γ checked Et Xt pt Vt uEt aEt liftEt
    Wt ht zEt projected_m_type projected_k_type typed_equation).
Qed.
End Cone.

Local Definition W := gen H 0.
Local Definition h := gen H 1.
Local Definition z := gen H 2.
Local Definition m := gen H 3.
Local Definition k := gen H 4.
Local Definition r := gen H 5.
Local Definition zE := zE_on_cone W z.
Local Definition ha := ha_on_cone W h.
Local Definition haE := haE_on_cone W h.
Local Definition lift_change := lift_change_on_cone W h.
Local Definition huE := huE_on_cone W h.

Definition pullback_chi_right_projected_arrow :=
  pullback_chi_projected_cone_arrow W h z m.
Definition pullback_chi_right_projected_base :=
  pullback_chi_projected_cone_base W h z k.
Definition pullback_chi_right_projected_equation :=
  pullback_chi_projected_cone_equation W h z m k r.
Definition pullback_chi_right_projection :=
  pullback_chi_project_cone W h z m k r.

Theorem pullback_chi_right_projection_coordinates_typed Σ Γ :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ S star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ t (mapT S X)) ->
  Forall (derivable Σ) (families_ok Γ [Fibration X v s G]) ->
  derivable Σ (j_tm Γ pullback_chi_right_projected_arrow (arrv v s W E huE zE)) /\
  derivable Σ (j_tm Γ pullback_chi_right_projected_base (right_cone_base_type v s E X p V aE W h zE)) /\
  derivable Σ (j_tm Γ pullback_chi_right_projected_equation
    (right_cone_comparison_type v s E X p V uE aE ellE W h zE
      pullback_chi_right_projected_arrow pullback_chi_right_projected_base)) /\
  derivable Σ (j_tm Γ pullback_chi_right_projection (mapT W (gen projected_right_signature 0))).
Proof.
  intros checked St Xt tt family.
  destruct (pullback_chi_right_fields_typed v s S X t G Σ Γ checked St Xt tt family)
    as (Wt & ht & zt & mt & kt & rt).
  exact (pullback_chi_project_cone_coordinates_typed W h z m k r Σ Γ checked St Xt tt family Wt ht zt mt kt rt).
Qed.
End RightProjection.
