(* The projected arrow coordinates of the actual right cone. *)
From Stdlib Require Import Lia.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import FamilyPullbackCommaTyping FamilyPullbackDirectedLift FamilyPullbackLifts
  FibrationPremiseTyping FibrationUnaryWhiskering ProductProjectionTyping
  PullbackChiFrame PullbackChiPrefixProjection PullbackFormation PullbackLiftTotalArrow UnaryArrowTransport.
From CaTTExp.Derived Require Import ChiRightProjectionFrame ChiRightProjectionNaturality ChiConeStructures FibrationCommaTyping PullbackChiRightFields.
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

Local Definition source_beta := reverse_map_equality V E uE (thenm V U E u e) beta.
Local Definition target_beta := pullback_lift_target_to_total v s E S X p t a o.
Local Definition comparison := family_pullback_directed_lift_comparison v s E S X p t a o ell c.

Section Cone.
Context (W h z m k r : tm).
Local Definition zE_on_cone := thenm W U E z e.
Local Definition hu := thenm W V U h u.
Local Definition ha_on_cone := thenm W V U h a'.
Local Definition huE_on_cone := thenm W V E h uE.
Local Definition haE_on_cone := thenm W V E h aE.
Local Definition lift_change_on_cone := pullback_chi_source_change W V U E h a' aE e target_beta.
Definition pullback_chi_projected_cone_arrow :=
  ChiRightProjectionFrame.pullback_chi_projected_cone_arrow v s E S X p t V u uE source_beta W h z m.
Definition pullback_chi_projected_cone_base :=
  ChiRightProjectionFrame.pullback_chi_projected_cone_base v s E S X p t V a' aE target_beta W h z k.
Definition pullback_chi_projected_cone_equation :=
  ChiRightProjectionFrame.pullback_chi_projected_cone_equation v s E S X p t V u a' ell' uE aE ellE
    source_beta target_beta comparison W h z m k r.
Definition pullback_chi_project_cone :=
  ChiRightProjectionFrame.pullback_chi_project_cone v s E S X p t V u a' ell' uE aE ellE
    source_beta target_beta comparison W h z m k r.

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

Local Lemma right_projection_frame_typed Σ Γ :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ S star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ t (mapT S X)) ->
  Forall (derivable Σ) (families_ok Γ [Fibration X v s G]) ->
  ChiRightProjectionNaturality.frame_typed v s E S X p t V u a' ell' uE aE ellE source_beta target_beta comparison Σ Γ.
Proof.
  intros checked St Xt tt family.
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
  pose proof (thenm_typed _ _ _ _ _ _ _ Vt Tt Et h0t old_u_type) as uEt.
  pose proof (thenm_typed _ _ _ _ _ _ _ Vt Tt Et h0t a_type) as aEt.
  pose proof (thenm_typed _ _ _ _ _ _ _ Vt Ut Et ut et) as ue_type.
  pose proof (reverse_map_equality_typed Σ Γ V E uE (thenm V U E u e) beta Vt Et uEt ue_type bt) as old_source.
  pose proof (fields 3 ltac:(cbv; lia)) as ot.
  pose proof (fields 4 ltac:(cbv; lia)) as ellt.
  pose proof (fields 5 ltac:(cbv; lia)) as ct.
  destruct (family_pullback_lift_and_projection_equation_typed v s E S X p t a o ell c Σ Γ
    checked Et St Xt pt tt a_type ot ellt ct) as [ell't _].
  pose proof (pre_lift_cell_typed Σ Γ v s V T E h0 (comma v s E X p 1) a ell
    checked Vt Tt Et h0t old_u_type a_type ellt) as liftEt.
  pose proof (family_pullback_directed_lift_comparison_typed v s E S X p t a o ell c Σ Γ
    checked Et St Xt pt tt a_type ot ellt ct) as comparison_type.
  rewrite comma_prefix_comparison_shape in comparison_type.
  repeat split; assumption.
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
  destruct (right_projection_frame_typed Σ Γ checked St Xt tt family)
    as (Et & _ & _ & pt & _ & Vt & ut & a't & ell't & uEt & aEt & liftEt & old_source & target_eq & comparison_type).
  exact (ChiRightProjectionFrame.pullback_chi_project_cone_coordinates_typed v s E S X p t V u a' ell'
    uE aE ellE source_beta target_beta comparison W h z m k r Σ Γ checked Et St Xt pt tt Vt ut a't ell't
    uEt aEt liftEt old_source target_eq comparison_type Wt ht zt mt kt rt).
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

Local Definition forward_args := chi_arguments v s U S q V u a' ell'.
Local Definition left := pulled_chi_left v s S X t G.
Local Definition Wl := gen left 0.
Local Definition hl := gen left 1.
Local Definition zl := gen left 2.
Local Definition ml := nth 2 forward_args (var 0).
Local Definition kl := nth 1 forward_args (var 0).
Local Definition rl := nth 0 forward_args (var 0).

Definition pullback_chi_forward_right_readback :=
  projected_right_cone_naturality v s E S X p t V u a' ell' uE aE ellE source_beta target_beta comparison
    Wl hl zl ml kl rl.

Theorem pullback_chi_forward_right_readback_typed Σ Γ :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ S star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ t (mapT S X)) ->
  Forall (derivable Σ) (families_ok Γ [Fibration X v s G]) ->
  derivable Σ (j_tm Γ pullback_chi_forward_right_readback
    (eqm Wl (gen projected_right_signature 0)
      (thenm Wl W (gen projected_right_signature 0) (pulled_chi_forward v s S X t G) pullback_chi_right_projection)
      (pullback_chi_project_cone Wl hl zl ml kl rl))).
Proof.
  intros registry St Xt tt family.
  pose proof (right_projection_frame_typed Σ Γ registry St Xt tt family) as frame.
  pose proof frame as inputs.
  destruct frame as (Et & _ & _ & pt & _ & Vt & ut & a't & ell't & _).
  pose proof (pull_typed Σ Γ E S X p t registry Et St Xt pt tt) as Ut.
  destruct (pull_second_projection_and_cell_typed Σ Γ E S X p t registry Et St Xt pt tt) as [qt _].
  destruct (chi_right_structure Σ Γ v s U S q V u a' ell' registry Ut St qt Vt ut a't ell't)
    as (_ & args).
  exact (projected_right_cone_naturality_typed v s E S X p t V u a' ell' uE aE ellE source_beta target_beta comparison
    Σ Γ Wl hl zl ml kl rl registry inputs args).
Qed.
End RightProjection.
