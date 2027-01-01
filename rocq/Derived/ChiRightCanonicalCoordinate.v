(* Compare the natural first projection of a right-cone lift with its canonical span. *)
From Stdlib Require Import Lia.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ConePartsSubstitution ContractionReflexivityTyping EqualityTelescopeFormation ConeProjectionFormation LaxCommaTransport CompleteSubstitution ConeSubstitution FibrationSubstitution JudgmentPresentations LiftRenaming MorphismTelescopeFormation OrdinaryMorphismFormation MorphismContractionComputation
  PasteSubstitution PlacesAmbientSyntax ProductProjectionTyping PullbackMorphismFormation Presupposition RenamingSound TypedRenaming PullbackConeComparison PullConeSubstitution RuleWidths RunSound ResultTypeFormation SourceSubstitution
  SubstitutionJudgment TermFormation SelfPullSupportingCoherences UnaryMapEquations.
From CaTTExp.Derived Require Import ChiConeStructures ChiForwardNaturality ChiRightRestrictionPoint ChiRightUnrestriction ChiRestrictionCoordinates ChiRestrictionEquation ChiLeftCoordinateIdentity ChiRightCoordinate
  ChiRightFirstArrowReadout ChiRightUnrestrictionCongruence ChiRightConeTopChange ChiRightRestrictionNaturality ChiSourceChange LastMapNaturality LastMorphismFrameComputation LastRelativeMapNaturality UnaryDirectedTransport.
Import ListNotations.
Local Abbreviation v := var.

Local Definition canonical_identity_point T W t :=
  (ChiLeftCoordinateIdentity.proof (v 1) (v 2) (v 0))[! [t;T;W]].

Section Projection.
Context (variance : sign) (side : side) (E X p T u u' ell W t z m k r : tm).
Local Abbreviation R := (Rsg variance side E X p T u u' ell).
Local Abbreviation args := [r;k;m;z;t;W].
Local Abbreviation j := (lft R args 0).
Local Abbreviation carried := (thenm W (gen R 0) T j (gen R 1)).
Local Abbreviation natural := (right_coordinate_beta variance side E X p T u u' ell W t z m k r).
Local Abbreviation canonical := (right_first_arrow_coordinate_beta variance side E X p T u u' ell W t z m k r).
Local Abbreviation center := (unit_l W T t).
Local Definition canonical_in_frame :=
  let W' := wk 12 W in let T' := wk 12 T in let t' := wk 12 t in
  let part := ChiLeftCoordinateIdentity.part T' W' t' in let inputs := [v 5;v 11] in
  unary_map_span W' T' (carried_ part inputs) (thenm W' (v 11) T' (v 5) (v 10)) t'
    (v 4) (drop_ part inputs).
Local Definition natural_in_frame :=
  morphism_contraction_in_frame R args (LastMapNaturalitySyntax.natural_map_type R args T (v 4)) center.
Local Definition motive :=
  eqq (wk 12 W) (wk 12 T) (thenm (wk 12 W) (v 11) (wk 12 T) (v 5) (v 10))
    (wk 12 t) natural_in_frame canonical_in_frame.
Local Definition point :=
  PullbackConeComparison.square_chain W T (thenm W W T (id_ob W) t) t
    (natural_last_map_identity R args T (v 4)) center (ChiLeftCoordinateIdentity.canonical T W t)
    (natural_last_map_identity_computation R args T (v 4)) (canonical_identity_point T W t).
Local Definition comparison :=
  con (ordinary_motive (eMor R args)) motive point (lifts R args 6 ++ gens R).
Definition right_canonical_coordinate_comparison_type := eqq W T carried t natural canonical.
End Projection.

Section Checked.
Context (variance : sign) (side : side) (E X p T u u' ell W t z m k r : tm).
Local Abbreviation R := (Rsg variance side E X p T u u' ell).
Local Abbreviation args := [r;k;m;z;t;W].
Local Abbreviation frame := (morphism_frame R args).
Local Abbreviation w := (wk 12).
Local Definition first_decl :=
  let part := ChiLeftCoordinateIdentity.part (wk 7 T) (wk 7 W) (wk 7 t) in
  eqm (wk 7 W) (wk 7 T) (carried_ part [v 0;v 6]) (thenm (wk 7 W) (v 6) (wk 7 T) (v 0) (v 5)).
Local Opaque thenm.
Local Lemma first_binding : nth_error frame 4 = Some first_decl.
Proof.
  unfold morphism_frame. cbv zeta.
  destruct (ChiRightRestrictionNaturality.right_cone_widths variance side E X p T u u' ell) as (size & mors).
  rewrite size.
  rewrite nth_error_app1 by (rewrite mor_ctx_length, RuleWidths.wk_signature_mor_length, mors; lia).
  unfold mor_ctx. cbv zeta. rewrite RuleWidths.wk_signature_mor_length, mors.
  change (Some (mor_ty Last (entries (wk_sg 1 (wk_sg 6 R))) 1
    (wks 1 (wks 6 args)) (wks 1 (vs 0 6)) [v 0] (wks 1 (wks 6 (one_mor Last (entries R) args)))) =
    Some first_decl).
  f_equal.
  rewrite MorphismContractionComputation.wk_sg_add, ConeSubstitution.wk_sg_as_sub, rsg_substitution.
  change (1 + 6) with 7. rewrite <- !wk_as_sub.
  rewrite right_cone_shape, ChiSourceChange.left_chi_shape.
  change (comp_at self_pull Last [carrier] (atom_of (mapT (v 0) (wk 1 (wk 7 T))) [Some 1])
    [wk 1 (wk 6 W)] [v 6] [v 0] [id_ob (wk 1 (wk 6 W))] (wk 1 (wk 6 t)) (v 5) = first_decl).
  rewrite (wk_add 1 6 W), (wk_add 1 6 t).
  pose proof (carrier_cone_morphism_comparison ([] : list entry) ([] : list tm) []
    (mapT (v 0) (wk 1 (wk 7 T))) (wk 1 (wk 7 T)) (wk 7 t) [wk 7 W] (v 5) [v 6] [v 0]
    eq_refl carrier_cone_base eq_refl eq_refl eq_refl) as row.
  cbv zeta in row. cbn [app] in row.
  assert (image : (mapT (v 0) (wk 1 (wk 7 T)))[^ [v 6]] = mapT (v 6) (wk 7 T)).
  { change (mapT (v 6) ((wk (length [v 6]) (wk 7 T))[! [v 6]]) = mapT (v 6) (wk 7 T)).
    now rewrite SourceSubstitution.subst_args_cancel_wk. }
  rewrite image in row.
  change (comp_at self_pull Last [carrier] (atom_of (mapT (v 0) (wk 1 (wk 7 T))) [Some 1])
    [wk 7 W] [v 6] [v 0] (one_mor Last [carrier] [wk 7 W]) (wk 7 t) (v 5) = first_decl).
  rewrite row.
  unfold first_decl, ChiLeftCoordinateIdentity.part. Local Transparent thenm. reflexivity.
Qed.

Local Lemma first_part_substitution f T_0 W_0 t_0 :
  cone_part_substituted f (ChiLeftCoordinateIdentity.part T_0 W_0 t_0)
    (ChiLeftCoordinateIdentity.part (sub f T_0) (sub f W_0) (sub f t_0)).
Proof.
  unfold ChiLeftCoordinateIdentity.part.
  pose proof (PullConeSubstitution.part_at_carrier_cone_substitution f
    (Sg Last [field (mapT (v 0) (wk 1 T_0)) [Some 1];carrier]) [t_0;W_0] 1
    (carrier_cone_field [] (mapT (v 0) (wk 1 T_0)) (wk 1 T_0) carrier_cone_base eq_refl (Nat.le_0_l _) (Nat.le_0_l _))
    eq_refl ltac:(cbn; lia)) as change.
  change (cone_part_substituted f (part_at (Sg Last [field (mapT (v 0) (wk 1 T_0)) [Some 1];carrier]) [t_0;W_0] 1)
    (part_at (Sg Last [field (mapT (v 0) (sub (up_sub 1 f) (wk 1 T_0))) [Some 1];carrier]) [sub f t_0;sub f W_0] 1))
    in change.
  now rewrite sub_wk_ambient in change.
Qed.

Local Lemma first_frame_path_typed Sigma Gamma :
  derivable Sigma (j_ctx (frame ++ Gamma)) ->
  derivable Sigma (j_tm (frame ++ Gamma) (v 4)
    (eqm (w W) (w T) (carried_ (ChiLeftCoordinateIdentity.part (w T) (w W) (w t)) [v 5;v 11])
      (thenm (w W) (v 11) (w T) (v 5) (v 10)))).
Proof.
  intro frame_type.
  pose proof (variable_derivable Sigma (frame ++ Gamma) 4 first_decl frame_type
    ltac:(rewrite nth_error_app1; [apply first_binding|rewrite morphism_frame_width;
      destruct (ChiRightRestrictionNaturality.right_cone_widths variance side E X p T u u' ell) as (size & mors);
      rewrite size, mors; lia])) as typed.
  unfold first_decl in typed.
  rewrite ChiRightUnrestrictionCongruence.wk_ty_as_sub, subst_eqm, subst_thenm in typed.
  rewrite (carried_substitution _ _ _ (first_part_substitution _ _ _ _)) in typed.
  cbn [sub_args map] in typed.
  unfold shift_variables in typed.
  rewrite <- !wk_as_sub, !wk_add in typed.
  exact typed.
Qed.

Local Lemma canonical_frame_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_ctx (frame ++ Gamma)) ->
  derivable Sigma (j_tm (frame ++ Gamma) (w W) star) ->
  derivable Sigma (j_tm (frame ++ Gamma) (w T) star) ->
  derivable Sigma (j_tm (frame ++ Gamma) (w t) (mapT (w W) (w T))) ->
  derivable Sigma (j_tm (frame ++ Gamma) (v 11) star) ->
  derivable Sigma (j_tm (frame ++ Gamma) (v 5) (mapT (w W) (v 11))) ->
  derivable Sigma (j_tm (frame ++ Gamma) (v 10) (mapT (v 11) (w T))) ->
  derivable Sigma (j_tm (frame ++ Gamma) (canonical_in_frame T W t)
    (eqm (w W) (w T) (thenm (w W) (v 11) (w T) (v 5) (v 10)) (w t))).
Proof.
  intros registry frame_type W_type T_type t_type carrier_type k_type q_type.
  pose proof (first_frame_path_typed Sigma Gamma frame_type) as first.
  destruct (pull_first_part_drop_typed Sigma (frame ++ Gamma) (w T) (var 0) (var 0)
    (w W) (w t) (var 0) (var 0) (v 11) (v 5) registry T_type W_type t_type carrier_type k_type)
    as (carried_type & drop_type).
  pose proof (thenm_typed Sigma (frame ++ Gamma) (w W) (v 11) (w T) (v 5) (v 10)
    W_type carrier_type T_type k_type q_type) as q_image.
  exact (unary_map_span_typed Sigma (frame ++ Gamma) (w W) (w T) _ _ (w t) _ _
    registry W_type T_type carried_type q_image t_type first drop_type).
Qed.

Local Abbreviation expected := (right_canonical_coordinate_comparison_type variance side E X p T u u' ell W t z m k r).
Local Abbreviation M := (motive variance side E X p T u u' ell W t z m k r).
Local Abbreviation P0 := (point variance side E X p T u u' ell W t z m k r).
Local Abbreviation lift_args := (lifts R args 6 ++ gens R).
Local Abbreviation map_motive := (LastMapNaturalitySyntax.natural_map_type R args T (v 4)).
Local Abbreviation center := (unit_l W T t).
Local Abbreviation Part := (ChiLeftCoordinateIdentity.part T W t).

Local Lemma motive_instance h5 h4 h3 h2 h1 h0 s5 s4 s3 s2 s1 s0 :
  let inputs := [h5;h4;h3;h2;h1;h0;s5;s4;s3;s2;s1;s0] in
  M[^ inputs] = eqq W T (thenm W s0 T h0 s1) t
    (con (ordinary_motive (eMor R args)) map_motive center inputs)
    (unary_map_span W T (carried_ Part [h0;s0]) (thenm W s0 T h0 s1) t h1 (drop_ Part [h0;s0])).
Proof.
  cbv zeta.
  unfold motive, canonical_in_frame, natural_in_frame.
  rewrite subst_eqq, !subst_thenm.
  rewrite instantiate_morphism_contraction_in_frame.
  2: { destruct (ChiRightRestrictionNaturality.right_cone_widths variance side E X p T u u' ell) as (size & mors).
       now rewrite size, mors. }
  change (unary_map_span _ _ _ _ _ _ _) with
    (map_span (w W) (w T) (carried_ (ChiLeftCoordinateIdentity.part (w T) (w W) (w t)) [v 5;v 11])
      (thenm (w W) (v 11) (w T) (v 5) (v 10)) (w t) (v 4)
      (drop_ (ChiLeftCoordinateIdentity.part (w T) (w W) (w t)) [v 5;v 11])) at 1.
  rewrite map_span_substitution, subst_thenm.
  rewrite (carried_substitution _ _ _ (first_part_substitution _ _ _ _)).
  rewrite (drop_substitution _ _ _ (first_part_substitution _ _ _ _)).
  cbn [sub_args map]. now rewrite !SourceSubstitution.subst_args_cancel_wk.
Qed.

Local Lemma lift_instance : M[^ lift_args] = expected.
Proof.
  destruct (ChiRightRestrictionNaturality.right_cone_widths variance side E X p T u u' ell) as (size & _).
  assert (generated : gens R = [gen R 5;gen R 4;gen R 3;gen R 2;gen R 1;gen R 0]).
  { unfold gens. now rewrite size. }
  unfold lifts. cbn [seq rev map app]. rewrite generated.
  rewrite motive_instance. unfold right_canonical_coordinate_comparison_type, right_coordinate_beta, natural_last_map.
  cbv zeta. rewrite generated.
  unfold right_first_arrow_coordinate_beta.
  assert (part_shape : LaxCommaTransport.part variance side T E u W t z m 1 = Part).
  { unfold LaxCommaTransport.part.
    change (part_at (Lsg variance side T E u) [m;z;t;W] 1 = Part).
    now rewrite ChiSourceChange.left_chi_shape. }
  now rewrite part_shape.
Qed.

Local Lemma point_instance :
  M[^ morphism_point R args] = eqq W T (thenm W W T (id_ob W) t) t
    (natural_last_map_identity R args T (v 4)) (ChiLeftCoordinateIdentity.canonical T W t).
Proof.
  unfold morphism_point.
  change (dir_of R) with Last.
  assert (ones : exists b5 b4 b3 b2,
    one_mor Last (entries R) args = [b5;b4;b3;b2;carried_one Part;id_ob W]).
  {
    rewrite right_cone_shape, ChiSourceChange.left_chi_shape.
    do 4 eexists.
    reflexivity.
  }
  destruct ones as (b5 & b4 & b3 & b2 & ones).
  rewrite ones. cbn [app].
  rewrite motive_instance. unfold natural_last_map_identity, natural_last_map.
  cbv zeta. change (dir_of R) with Last. now rewrite ones.
Qed.

Local Lemma canonical_point_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma T star) ->
  derivable Sigma (j_tm Gamma t (mapT W T)) ->
  derivable Sigma (j_tm Gamma (canonical_identity_point T W t)
    (eqq W T (thenm W W T (id_ob W) t) t center (ChiLeftCoordinateIdentity.canonical T W t))).
Proof.
  intros registry W_type T_type t_type.
  set (C := tel_ctx [star;star;mapT (v 0) (v 1)]).
  set (B := eqq (v 2) (v 1) (thenm (v 2) (v 2) (v 1) (id_ob (v 2)) (v 0)) (v 0)
    (unit_l (v 2) (v 1) (v 0)) (ChiLeftCoordinateIdentity.canonical (v 1) (v 2) (v 0))).
  assert (context : derivable [] (j_ctx C)).
  { apply (run_sound [] 30 []); [eapply derive; [apply r_empty|constructor]|vm_compute; reflexivity]. }
  assert (template : derivable [] (j_tm C (ChiLeftCoordinateIdentity.proof (v 1) (v 2) (v 0)) B)).
  { apply (run_at_sound [] 60 75 _ _ context). vm_compute. reflexivity. }
  set (xs := [t;T;W]).
  assert (input : derivable Sigma (j_sub Gamma xs C)).
  {
    apply substitution_iff. split; [exact (derivable_registry_extension [] Sigma _ context)|].
    unfold C, xs. cbn [tel_ctx].
    repeat (apply arguments_ext_iff; split; [|assumption]).
    apply arguments_empty_iff. exact (term_context _ _ _ _ W_type).
  }
  pose proof (substitute_complete_term Sigma registry _ _ _ _ _ input
    (derivable_registry_extension [] Sigma _ template)) as instance.
  unfold B in instance. rewrite subst_eqq, subst_thenm, subst_identity, subst_unit_l in instance.
  unfold ChiLeftCoordinateIdentity.canonical, ChiLeftCoordinateIdentity.carried, ChiLeftCoordinateIdentity.comparison,
    ChiLeftCoordinateIdentity.appearing, ChiLeftCoordinateIdentity.center, xs in instance.
  change (unary_map_span (v 2) (v 1)
    (carried_ (ChiLeftCoordinateIdentity.part (v 1) (v 2) (v 0)) [id_ob (v 2);v 2])
    (thenm (v 2) (v 2) (v 1) (id_ob (v 2)) (v 0)) (v 0)
    (carried_one (ChiLeftCoordinateIdentity.part (v 1) (v 2) (v 0)))
    (drop_ (ChiLeftCoordinateIdentity.part (v 1) (v 2) (v 0)) [id_ob (v 2);v 2]))
    with (map_span (v 2) (v 1)
      (carried_ (ChiLeftCoordinateIdentity.part (v 1) (v 2) (v 0)) [id_ob (v 2);v 2])
      (thenm (v 2) (v 2) (v 1) (id_ob (v 2)) (v 0)) (v 0)
      (carried_one (ChiLeftCoordinateIdentity.part (v 1) (v 2) (v 0)))
      (drop_ (ChiLeftCoordinateIdentity.part (v 1) (v 2) (v 0)) [id_ob (v 2);v 2])) in instance.
  rewrite map_span_substitution, subst_thenm, subst_identity in instance.
  rewrite (carried_substitution _ _ _ (first_part_substitution _ _ _ _)),
    (drop_substitution _ _ _ (first_part_substitution _ _ _ _)),
    (carried_one_substitution _ _ _ (first_part_substitution _ _ _ _)) in instance.
  cbn [sub_args map] in instance. rewrite !subst_identity in instance.
  exact instance.
Qed.

Definition right_canonical_coordinate_comparison := comparison variance side E X p T u u' ell W t z m k r.

Local Lemma first_identity :
  LastMapNaturalitySyntax.first_morphism R (one_mor (dir_of R) (entries R) args) =
    id_ob (LastMapNaturalitySyntax.first_structure R args).
Proof.
  destruct (right_cone_carrier_shape variance side E X p T u u' ell) as (shape & count).
  rewrite <- shape. unfold LastMapNaturalitySyntax.first_morphism, LastMapNaturalitySyntax.first_structure.
  rewrite LastCarrierUnits.carrier_size, LastCarrierUnits.carrier_mor_size, count.
  exact (LastCarrierUnits.last_first_carrier_identity (firstn 5 (entries R)) args).
Qed.

Local Lemma computation_from_beta Sigma Gamma :
  derivable Sigma (j_tm Gamma (conb (ordinary_motive (eMor R args)) map_motive center)
    (eqT (map_motive[^morphism_point R args])
      (con (ordinary_motive (eMor R args)) map_motive center (morphism_point R args)) center)) ->
  derivable Sigma (j_tm Gamma (natural_last_map_identity_computation R args T (v 4))
    (eqq W T (thenm W W T (id_ob W) t) t (natural_last_map_identity R args T (v 4)) center)).
Proof.
  intro beta.
  destruct (ChiRightRestrictionNaturality.right_cone_widths variance side E X p T u u' ell) as (size & mors).
  unfold morphism_point in beta.
  rewrite LastMapNaturality.natural_map_instance, first_identity in beta by
    (try (rewrite size; cbn; lia); try (rewrite mors; cbn; lia); apply one_mor_length).
  unfold LastMapNaturalitySyntax.first_structure in beta. rewrite size in beta.
  unfold natural_last_map_identity, natural_last_map_identity_computation, natural_last_map.
  cbv zeta. unfold LastMapNaturalitySyntax.first_structure. rewrite size.
  exact beta.
Qed.

(* Keep shared signature and frame operations intact when unfolding the local coordinate types. *)
Local Strategy 1000 [thenm sg_ctx entries morphism_frame].
Local Lemma coordinate_action_data Sigma Gamma :
  definitions_ok Sigma -> derivable Sigma (j_tm Gamma T star) ->
  signature_over Sigma Gamma Last (entries R) ->
  derivable Sigma (j_args Gamma args (sg_ctx (entries R))) ->
  telescope_contracts Sigma Gamma (eMor R args) frame (morphism_point R args) /\
  derivable Sigma (j_args Gamma lift_args frame) /\
  derivable Sigma (j_tm (frame ++ Gamma)
    (natural_in_frame variance side E X p T u u' ell W t z m k r) map_motive) /\
  derivable Sigma (j_tm (frame ++ Gamma) (canonical_in_frame T W t)
    (eqm (w W) (w T) (thenm (w W) (v 11) (w T) (v 5) (v 10)) (w t))) /\
  derivable Sigma (j_tm Gamma (natural_last_map_identity_computation R args T (v 4))
    (eqq W T (thenm W W T (id_ob W) t) t (natural_last_map_identity R args T (v 4)) center)).
Proof.
  intros registry T_type signed fields.
  destruct (read_right_cone Sigma Gamma variance side E X p T u u' ell W t z m k r fields) as (left & _).
  destruct (read_left_cone Sigma Gamma variance side E T u W t z m left) as (W_type & t_type & _).
  pose proof (Forall_inv (Forall_inv_tail (Logic.proj1 (signature_over_iff Sigma Gamma Last (entries R)) signed)))
    as relative_ctx.
  pose proof (ChiRightCoordinate.coordinate_frame_typed variance side E X p T u u' ell Sigma Gamma relative_ctx)
    as relative_coordinate.
  destruct (right_cone_carrier_shape variance side E X p T u u' ell) as (shape & count).
  destruct (ChiRightRestrictionNaturality.right_cone_widths variance side E X p T u u' ell) as (size & mors).
  pose proof (LastRelativeMapNaturality.last_relative_map_frame_typed (firstn 5 (entries R)) Sigma Gamma args registry)
    as data.
  cbv zeta in data. rewrite shape, size, mors in data.
  destruct (data (right_cone_operations variance side E X p T u u' ell) signed fields)
    as (contract & actual & _ & carrier_type & j_type & relative).
  pose proof (relative T (v 4) relative_coordinate) as q_type.
  pose proof (term_context _ _ _ _ carrier_type) as frame_type.
  assert (width : length frame = 12) by (rewrite morphism_frame_width, size, mors; reflexivity).
  pose proof (fun value A typed => weaken_typed_term_aligned Sigma Gamma frame value A registry frame_type typed) as weaken.
  rewrite width in weaken.
  pose proof (canonical_frame_typed Sigma Gamma registry frame_type
    (weaken _ _ W_type) (weaken _ _ T_type) (weaken _ _ t_type) carrier_type j_type q_type) as canonical_type.
  pose proof first_identity as first.
  assert (F_type : derivable Sigma (j_tm Gamma ((v 4)[!args]) (mapT (LastMapNaturalitySyntax.first_structure R args) T))).
  { unfold LastMapNaturalitySyntax.first_structure. rewrite size. exact t_type. }
  assert (W0_type : derivable Sigma (j_tm Gamma (LastMapNaturalitySyntax.first_structure R args) star)).
  { unfold LastMapNaturalitySyntax.first_structure. rewrite size. exact W_type. }
  pose proof (LastMapNaturality.natural_last_map_rules_typed Sigma Gamma R args T (v 4) registry
    ltac:(rewrite size; lia) ltac:(rewrite mors; lia) contract ltac:(now rewrite size) first W0_type T_type F_type)
    as natural_rules.
  cbv zeta in natural_rules. unfold LastMapNaturalitySyntax.natural_width, LastMapNaturalitySyntax.first_structure in natural_rules.
  rewrite size, mors in natural_rules.
  destruct (natural_rules carrier_type j_type q_type) as (beta & _).
  pose proof (morphism_contraction_in_frame_typed Sigma Gamma R args map_motive center
    registry contract frame_type) as frame_action.
  assert (beta_type := beta).
  unfold LastMapNaturalitySyntax.first_structure in beta_type.
  pose proof (frame_action beta_type) as natural_type.
  split; [exact contract|]. split; [exact actual|]. split; [exact natural_type|]. split; [exact canonical_type|].
  now apply computation_from_beta.
Qed.

Theorem right_canonical_coordinate_comparison_typed Sigma Gamma :
  definitions_ok Sigma -> derivable Sigma (j_tm Gamma T star) ->
  signature_over Sigma Gamma Last (entries R) ->
  derivable Sigma (j_args Gamma args (sg_ctx (entries R))) ->
  derivable Sigma (j_tm Gamma right_canonical_coordinate_comparison expected).
Proof.
  intros registry T_type signed fields.
  destruct (read_right_cone Sigma Gamma variance side E X p T u u' ell W t z m k r fields) as (left & _).
  destruct (read_left_cone Sigma Gamma variance side E T u W t z m left) as (W_type & t_type & _).
  destruct (ChiRightRestrictionNaturality.right_cone_widths variance side E X p T u u' ell) as (size & mors).
  destruct (coordinate_action_data Sigma Gamma registry T_type signed fields)
    as (contract & actual & natural_type & canonical_type & computed).
  assert (formed : derivable Sigma (j_ty (frame ++ Gamma) M)).
  {
    unfold motive.
    apply equality_type_formation_at_last_gap; [|exact natural_type|exact canonical_type].
    pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry canonical_type)) as formed.
    exact formed.
  }
  assert (guard : displayed_natural R M no_families).
  {
    apply displayed_maps; [exact I| |].
    - change (Forall (over_ctx (total entry_size (dummies (sg_mor R) ++ entries R))) [w W]).
      rewrite total_entry_size_app, morphism_dummies_width, mors. change (total entry_size (entries R)) with (sg_size R). rewrite size.
      constructor; [now exists W|constructor].
    - apply cov_fixed, fixed_over. rewrite app_nil_r, total_entry_size_app, morphism_dummies_width, mors. change (total entry_size (entries R)) with (sg_size R). rewrite size.
      now exists T.
  }
  pose proof (canonical_point_typed Sigma Gamma registry W_type T_type t_type) as normal.
  pose proof (thenm_typed Sigma Gamma W W T (id_ob W) t W_type W_type T_type
    (object_identity_typed Sigma Gamma W W_type) t_type) as id_post.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry computed)) as computed_formed.
  destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ computed_formed) as (_ & id_action_type & unit_type & _).
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry normal)) as normal_formed.
  destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ normal_formed) as (_ & _ & canon_type & _).
  assert (at_point : derivable Sigma (j_tm Gamma P0 (M[^morphism_point R args]))).
  {
    rewrite point_instance.
    exact (PullbackConeComparison.square_chain_typed Sigma Gamma W T (thenm W W T (id_ob W) t) t
      _ _ _ _ _ W_type T_type id_post t_type id_action_type unit_type canon_type computed normal).
  }
  destruct (ordinary_morphism_contraction_rules Sigma Gamma R args M P0 contract formed guard at_point)
    as (_ & action).
  unfold right_canonical_coordinate_comparison, comparison.
  rewrite <- lift_instance. exact (action lift_args actual).
Qed.
End Checked.

Section Restriction.
Context (variance : sign) (side : side) (E X p T u u' ell V h : tm).
Local Abbreviation R := (Rsg variance side E X p T u u' ell).
Local Abbreviation H := (restricted_chi_right variance side E X p T u u' ell V h).
Local Abbreviation W := (gen H 0).
Local Abbreviation t := (gen H 1).
Local Abbreviation z := (gen H 2).
Local Abbreviation m := (gen H 3).
Local Abbreviation k := (gen H 4).
Local Abbreviation r := (gen H 5).
Local Abbreviation s := (thenm W V T t h).
Local Abbreviation rm := (restrict_m variance side E T u V h W t z m).
Local Abbreviation rk := (restrict_k variance side E X p T u' V h W t z k).
Local Abbreviation rr := (cone_comparison variance side E X p T u u' ell V h W t z m k r).
Local Abbreviation rho := (ChiRightRestriction.chi_right_restriction variance side E X p T u u' ell V h).

Definition right_restriction_canonical_coordinate :=
  right_canonical_coordinate_comparison variance side E X p T u u' ell W s z rm rk rr.

Definition right_restriction_canonical_coordinate_type :=
  eqq W T (thenm W (gen R 0) T rho (gen R 1)) s
    (chi_restriction_first_coordinate variance side E X p T u u' ell V h)
    (right_first_arrow_coordinate_beta variance side E X p T u u' ell W s z rm rk rr).

Theorem right_restriction_canonical_coordinate_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma E star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma p (mapT E X)) -> derivable Sigma (j_tm Gamma T star) ->
  derivable Sigma (j_tm Gamma u (mapT T E)) -> derivable Sigma (j_tm Gamma u' (mapT T E)) ->
  derivable Sigma (j_tm Gamma ell (arrv variance side T E u u')) ->
  derivable Sigma (j_tm Gamma V star) -> derivable Sigma (j_tm Gamma h (mapT V T)) ->
  derivable Sigma (j_tm Gamma right_restriction_canonical_coordinate right_restriction_canonical_coordinate_type).
Proof.
  intros registry E_type X_type p_type T_type u_type u'_type ell_type V_type h_type.
  destruct (chi_right_structure Sigma Gamma variance side E X p T u u' ell
    registry E_type X_type p_type T_type u_type u'_type ell_type) as (signed & _).
  pose proof (ChiRightUnrestriction.right_restriction_generators_typed variance side E X p T u u' ell V h
    Sigma Gamma registry E_type X_type p_type T_type u_type u'_type ell_type V_type h_type) as fields.
  pose proof (chi_right_restriction_point_typed Sigma Gamma variance side E X p T u u' ell V h W t z m k r
    registry E_type X_type p_type T_type u_type u'_type ell_type V_type h_type fields) as restricted.
  unfold right_restriction_canonical_coordinate_type.
  rewrite ChiRightRestrictionPoint.right_restriction_at_generators.
  exact (right_canonical_coordinate_comparison_typed variance side E X p T u u' ell W s z rm rk rr
    Sigma Gamma registry T_type signed restricted).
Qed.
End Restriction.
