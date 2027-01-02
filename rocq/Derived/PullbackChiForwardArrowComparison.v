(* Compare the directed total field of the two forward χ routes. *)
From Stdlib Require Import Lia.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import LiftCarrierFormation TermFormation DirectedArrowEquality DirectedArrowPrecomposition DirectedPostcompositionPair
  FamilyPullbackCommaTyping FamilyPullbackDirectedLift FamilyPullbackLifts FibrationPremiseTyping FibrationUnaryWhiskering
  ProductProjectionTyping Presupposition ResultTypeFormation PullbackChiFrame PullbackChiPrefixProjection PullbackRebasedArrowProjection PullbackFormation PullbackLiftTotalArrow
  SelfPullCellCoherences UnaryMapEquations UnaryArrowTransport.
From CaTTExp.Derived Require Import ChiConeAction ChiForwardNaturality FamilyChiLeftRestriction ChiLeftConeProjection ChiSourceChange FibrationCommaTyping PullbackChiLeftProjection PullbackChiRightProjection.
Import ListNotations.

Local Opaque thenm postc pre glue reverse_map_equality post_lift_cell pre_lift_cell.

Section ForwardField.
Context (v : sign) (s : side) (S X t : tm) (G : list tm).
Local Definition E := part_of G 0.
Local Definition p := part_of G 1.
Local Definition U := PullbackChiFrame.U S X t G.
Local Definition e := gen (pull_sg E S X p t) 1.
Local Definition q := PullbackChiFrame.q S X t G.
Local Definition V := PullbackChiFrame.V v s S X t G.
Local Definition T := PullbackChiRightProjection.T v s X G.
Local Definition u := PullbackChiFrame.u v s S X t G.
Local Definition aU := PullbackChiFrame.target v s S X t G.
Local Definition ellU := PullbackChiFrame.lift v s S X t G.
Local Definition uE := PullbackChiRightProjection.uE v s S X t G.
Local Definition aE := PullbackChiRightProjection.aE v s S X t G.
Local Definition ellE := PullbackChiRightProjection.ellE v s S X t G.
Local Definition comma_change := PullbackChiRightProjection.h0 v s S X t G.
Local Definition L := pulled_chi_left v s S X t G.
Local Definition W := gen L 0.
Local Definition h := gen L 1.
Local Definition z := gen L 2.
Local Definition w := gen L 3.
Local Definition hu := thenm W V U h u.
Local Definition ha := thenm W V U h aU.
Local Definition u_actual := thenm W U E hu e.
Local Definition a_actual := thenm W U E ha e.
Local Definition zE := thenm W U E z e.
Local Definition old_source := thenm W V E h uE.
Local Definition old_middle := thenm W V E h aE.
Local Definition preU := pre_lift_cell v s W V U h u aU ellU.
Local Definition compositeU := DirectedPostcompositionPair.seq_ v s W U hu ha z preU w.
Local Definition post a b m := post_lift_cell v s W U E a b m e.
Local Definition move := PullbackLiftTotalArrow.move_lift_leg v s W E.
Local Definition mU := post hu z compositeU.
Local Definition pU := post hu ha preU.
Local Definition wU := post ha z w.
Local Definition seq := DirectedPostcompositionPair.seq_ v s W E.
Local Definition prefix := pre_lift_cell v s W V E h uE aE ellE.
Local Definition source_beta := PullbackChiRightProjection.source_beta v s S X t G.
Local Definition target_beta := PullbackChiRightProjection.target_beta v s S X t G.
Local Definition l := pullback_chi_source_change W V U E h u uE e source_beta.
Local Definition r := pullback_chi_source_change W V U E h aU aE e target_beta.
Local Definition id := reflT (mapT W E) zE.
Local Definition suffix := PullbackChiLeftProjection.arrow v s S X t G.
Local Definition projected := pullback_chi_projected_cone_arrow v s S X t G W h z compositeU.
Local Definition projected_prefix := move u_actual a_actual old_source old_middle l r pU.
Local Definition comparison :=
  family_pullback_directed_lift_comparison v s E S X p t (part_of G 2) (part_of G 3) (part_of G 4) (part_of G 5).
Local Definition prefix_readback :=
  pullback_chi_prefix_projection v s W V U E h e u aU uE aE source_beta target_beta ellU ellE comparison.
Local Definition prefix_path :=
  directed_arrow_equality_reverse v s W E old_source old_middle projected_prefix prefix prefix_readback.
Local Definition pair :=
  postcompose_directed_pair v s W U E e hu ha z preU w.

Definition pullback_chi_forward_total_arrow_comparison :=
  precompose_directed_transport v s W E u_actual a_actual zE old_source old_middle zE
    l r id mU pU wU projected prefix pair
    (reflT (arrv v s W E old_source zE) projected) prefix_path.

Definition pullback_chi_forward_total_arrow_comparison_type :=
  eqT (arrv v s W E old_source zE) projected (seq old_source old_middle zE prefix suffix).

Local Lemma field_shape :
  precompose_directed_transport_type v s W E u_actual a_actual zE old_source old_middle zE
    l r id mU pU wU projected prefix = pullback_chi_forward_total_arrow_comparison_type.
Proof.
  unfold precompose_directed_transport_type, pullback_chi_forward_total_arrow_comparison_type,
    suffix, PullbackChiLeftProjection.arrow.
  unfold pullback_chi_left_cone_arrow, pullback_chi_left_rebase_arrow.
  unfold pullback_chi_projected_cone_arrow, ChiRightProjectionFrame.pullback_chi_projected_cone_arrow.
  reflexivity.
Qed.

Local Definition kU := post_lift_cell v s W U S ha z w q.
Local Definition kE := pullback_chi_projected_cone_base v s S X t G W h z kU.
Local Definition k_expected := post_lift_cell v s W E X old_middle zE suffix p.
Local Definition k_path :=
  pullback_rebased_arrow_projection v s W E S X p t ha z old_middle zE r id w.
Definition pullback_chi_forward_base_arrow_comparison :=
  directed_arrow_equality_reverse v s W X
    (thenm W E X old_middle p) (thenm W E X zE p) k_expected kE k_path.
Definition pullback_chi_forward_base_arrow_comparison_type :=
  eqT (arrv v s W X (thenm W E X old_middle p) (thenm W E X zE p)) kE k_expected.
Local Lemma base_shape :
  pullback_rebased_arrow_projection_type v s W E S X p t ha z old_middle zE r id w =
  eqT (arrv v s W X (thenm W E X old_middle p) (thenm W E X zE p)) k_expected kE.
Proof.
  unfold pullback_rebased_arrow_projection_type, k_expected, kE, pullback_chi_projected_cone_base.
  unfold suffix, PullbackChiLeftProjection.arrow, kU.
  unfold pullback_chi_left_cone_arrow, pullback_chi_left_rebase_arrow.
  unfold ChiRightProjectionFrame.pullback_chi_projected_cone_base.
  reflexivity.
Qed.

Theorem pullback_chi_forward_total_arrow_comparison_typed Σ Γ :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ S star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ t (mapT S X)) ->
  Forall (derivable Σ) (families_ok Γ [Fibration X v s G]) ->
  derivable Σ (j_tm Γ pullback_chi_forward_total_arrow_comparison pullback_chi_forward_total_arrow_comparison_type) /\
  derivable Σ (j_tm Γ pullback_chi_forward_base_arrow_comparison pullback_chi_forward_base_arrow_comparison_type).
Proof.
  intros registry St Xt tt family.
  pose proof (fun i => fibration_part_typed Σ Γ X v s G i family) as fields.
  pose proof (fields 0 ltac:(cbv; lia)) as Et.
  pose proof (fields 1 ltac:(cbv; lia)) as pt.
  pose proof (fields 2 ltac:(cbv; lia)) as atype.
  pose proof (fields 3 ltac:(cbv; lia)) as ot.
  pose proof (fields 4 ltac:(cbv; lia)) as ellt.
  pose proof (fields 5 ltac:(cbv; lia)) as ct.
  destruct (ordinary_family_pullback_lift_targets_typed Σ Γ v s S X t G registry Xt St tt family)
    as (Ut & qt & aUt & _ & target_t).
  destruct (family_pullback_comma_typed Σ Γ v s E S X p t registry Et St Xt pt tt)
    as (Vt & Tt & _ & _ & change_t & source_t & _).
  destruct (lax_comma_generators_typed Σ Γ v s U S q registry Ut St qt) as (_ & ut & _).
  destruct (lax_comma_generators_typed Σ Γ v s E X p registry Et Xt pt) as (_ & old_ut & _).
  destruct (lax_comma_generators_typed Σ Γ v s V U aU registry Vt Ut aUt) as (Wt & ht & zt & wt).
  pose proof (pull_first_projection_typed Σ Γ E S X p t registry Et St Xt pt tt) as et.
  destruct (family_pullback_lift_and_projection_equation_typed v s E S X p t (part_of G 2) (part_of G 3)
    (part_of G 4) (part_of G 5) Σ Γ registry Et St Xt pt tt atype ot ellt ct) as [ellUt _].
  pose proof (thenm_typed _ _ _ _ _ _ _ Vt Tt Et change_t old_ut) as uEt.
  pose proof (thenm_typed _ _ _ _ _ _ _ Vt Tt Et change_t atype) as aEt.
  pose proof (pre_lift_cell_typed _ _ v s _ _ _ _ _ _ _ registry Vt Tt Et change_t old_ut atype ellt) as ellEt.
  pose proof (thenm_typed _ _ _ _ _ _ _ Vt Ut Et ut et) as posted_ut.
  pose proof (reverse_map_equality_typed _ _ _ _ _ _ _ Vt Et uEt posted_ut source_t) as source_t_rev.
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Vt Ut ht ut) as hut.
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Vt Ut ht aUt) as hat.
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Ut Et hut et) as u_actual_t.
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Ut Et hat et) as a_actual_t.
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Ut Et zt et) as zEt.
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Vt Et ht uEt) as old_source_t.
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Vt Et ht aEt) as old_middle_t.
  pose proof (pre_lift_cell_typed _ _ v s _ _ _ _ _ _ _ registry Wt Vt Ut ht ut aUt ellUt) as preUt.
  pose proof (pre_lift_cell_typed _ _ v s _ _ _ _ _ _ _ registry Wt Vt Et ht uEt aEt ellEt) as pref_t.
  pose proof (pullback_chi_source_change_typed Σ Γ W V U E h u uE e source_beta registry
    Wt Vt Ut Et ht ut uEt et source_t_rev) as lt.
  pose proof (pullback_chi_source_change_typed Σ Γ W V U E h aU aE e target_beta registry
    Wt Vt Ut Et ht aUt aEt et target_t) as rt.
  pose proof (unary_map_refl_typed _ _ _ _ _ Wt Et zEt) as ident.
  pose proof (post_lift_cell_typed _ _ v s _ _ _ _ _ _ _ registry Wt Ut Et hut hat preUt et) as pUt.
  pose proof (post_lift_cell_typed _ _ v s _ _ _ _ _ _ _ registry Wt Ut Et hat zt wt et) as wUt.
  pose proof (postcompose_directed_pair_typed Σ Γ v s W U E e hu ha z preU w
    Wt Ut Et et hut hat zt preUt wt) as pair_t.
  destruct (LaxCommaProjectionTransport.directed_equality_endpoints Σ Γ v s W E u_actual zE mU _ _ registry pair_t)
    as [mUt _].
  pose proof (PullbackLiftTotalArrow.move_lift_leg_typed Σ Γ v s W E u_actual zE old_source zE l id mU
    Wt Et u_actual_t zEt old_source_t zEt lt ident mUt) as projected_t.
  pose proof (family_pullback_directed_lift_comparison_typed v s (PullbackChiRightProjection.E G)
    S X (PullbackChiRightProjection.p G) t (PullbackChiRightProjection.a G)
    (PullbackChiRightProjection.o G) (PullbackChiRightProjection.ell G) (PullbackChiRightProjection.c G)
    Σ Γ registry Et St Xt pt tt atype ot ellt ct) as comparison_t.
  rewrite PullbackChiRightProjection.comma_prefix_comparison_shape in comparison_t.
  pose proof (pullback_chi_prefix_projection_typed v s W V U E h e u aU uE aE source_beta target_beta ellU ellE comparison
    Σ Γ registry Wt Vt Ut Et ht et ut aUt uEt aEt source_t_rev target_t ellUt ellEt comparison_t) as prefix_t.
  change (derivable Σ (j_tm Γ prefix_readback (eqT (arrv v s W E old_source old_middle) projected_prefix prefix))) in prefix_t.
  destruct (LaxCommaProjectionTransport.directed_equality_endpoints Σ Γ v s W E old_source old_middle
    projected_prefix prefix _ registry prefix_t) as [prev_t _].
  pose proof (directed_arrow_refl_typed Σ Γ v s W E old_source old_middle projected_prefix registry prev_t) as prev_id.
  pose proof (LaxCommaProjectionTransport.chain_typed Σ Γ v s W E old_source old_middle projected_prefix prefix projected_prefix
    _ _ Wt Et old_source_t old_middle_t prev_t pref_t prev_t prefix_t prev_id) as pref_path.
  pose proof (directed_arrow_refl_typed Σ Γ v s W E old_source zE projected registry projected_t) as projected_id.
  split.
  - rewrite <- field_shape.
    exact (precompose_directed_transport_typed Σ Γ v s W E u_actual a_actual zE old_source old_middle zE
    l r id mU pU wU projected prefix pair _ prefix_path
    Wt Et u_actual_t a_actual_t zEt old_source_t old_middle_t zEt lt rt ident mUt pUt wUt projected_t pref_t
    pair_t projected_id pref_path).
  - destruct (pullback_rebased_arrow_projection_typed v s W E S X p t ha z old_middle zE r id w Σ Γ
      registry Wt Et St Xt pt tt hat zt old_middle_t zEt rt ident wt) as (_ & _ & projected_base).
    rewrite base_shape in projected_base.
    pose proof (thenm_typed _ _ _ _ _ _ _ Wt Et Xt old_middle_t pt) as src_t.
    pose proof (thenm_typed _ _ _ _ _ _ _ Wt Et Xt zEt pt) as dst_t.
    destruct (LaxCommaProjectionTransport.directed_equality_endpoints Σ Γ v s W X
      (thenm W E X old_middle p) (thenm W E X zE p) k_expected kE k_path registry projected_base) as [old_t new_t].
    pose proof (directed_arrow_refl_typed Σ Γ v s W X (thenm W E X old_middle p) (thenm W E X zE p)
      k_expected registry old_t) as old_id.
    exact (LaxCommaProjectionTransport.chain_typed Σ Γ v s W X (thenm W E X old_middle p)
      (thenm W E X zE p) k_expected kE k_expected k_path _
      Wt Xt src_t dst_t old_t new_t old_t projected_base old_id).
Qed.

Local Definition left_projection := pullback_chi_left_projection v s S X t G.
Local Definition left_signature := pulled_chi_restricted_left v s S X t G.
Local Definition right_signature := pulled_chi_restricted_right v s S X t G.

Definition pullback_chi_forward_left_readback :=
  chi_left_lift_naturality v s E X p V uE aE ellE W h zE suffix.

Theorem pullback_chi_forward_left_readback_typed Σ Γ :
  definitions_ok Σ -> derivable Σ (j_tm Γ S star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ t (mapT S X)) -> Forall (derivable Σ) (families_ok Γ [Fibration X v s G]) ->
  derivable Σ (j_tm Γ pullback_chi_forward_left_readback
    (eqm W (gen right_signature 0)
      (thenm W (gen left_signature 0) (gen right_signature 0) left_projection (family_restricted_chi v s S X t G))
      (chi_cone_lift v s E X p V uE aE ellE W h zE suffix))).
Proof.
  intros registry St Xt tt family.
  destruct (PullbackChiRightProjection.right_projection_frame_typed v s S X t G Σ Γ registry St Xt tt family)
    as (Et & _ & _ & pt & _ & Vt & _ & _ & _ & uEt & aEt & ellEt & _).
  pose proof (pullback_chi_left_projection_typed v s S X t G Σ Γ registry St Xt tt family) as projection.
  change (derivable Σ (j_tm Γ (lft left_signature [suffix;zE;h;W] 0)
    (mapT W (gen left_signature 0)))) in projection.
  apply term_derivation_iff in projection as (ps & row & premises).
  destruct (lift_rule_inputs _ _ _ _ _ _ _ row premises) as (_ & _ & _ & args).
  exact (chi_left_lift_naturality_typed Σ Γ v s E X p V uE aE ellE W h zE suffix
    registry Et Xt pt Vt uEt aEt ellEt args).
Qed.
End ForwardField.
