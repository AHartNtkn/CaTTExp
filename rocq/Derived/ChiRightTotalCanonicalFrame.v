(* The total-coordinate span in the ordinary right-cone morphism frame. *)
From Stdlib Require Import Lia List.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ConePartsSubstitution ConeProjectionFormation ConeSubstitution FullStarCommaCoordinateUnit FullStarCommaMorphismShape PullConeSubstitution
  CylinderEvaluationPostcomposition JudgmentPresentations MorphismContractionComputation MorphismTelescopeFormation OrdinaryMorphismFormation FibrationSubstitution PlacesAmbientSyntax PasteSubstitution ProductProjectionTyping SelfPullDataSubstitution RuleWidths
  SourceSubstitution TypedRenaming UnaryMapEquations.
From CaTTExp.Derived Require Import ChiConeStructures ChiLeftCoordinateIdentity ChiRightCanonicalCoordinate ChiRightRestrictionNaturality
  ChiRightUnrestrictionCongruence FullStarCommaCoordinateFrame ChiSourceChange.
Import ListNotations.
Local Abbreviation v := var.

Section Frame.
Context (variance : sign) (side : side) (E X p T u a ell W t z m k r : tm).
Local Abbreviation R := (Rsg variance side E X p T u a ell).
Local Abbreviation args := [r;k;m;z;t;W].
Local Abbreviation frame := (morphism_frame R args).
Local Abbreviation w := (wk 12).
Local Abbreviation part_of_map A B C a0 b0 := (FullStarCommaCoordinateUnit.map_part A B C a0 b0 2).
Local Abbreviation part := (part_of_map T E W t z).
Local Abbreviation frame_part := (part_of_map (w T) (w E) (w W) (w t) (w z)).
Definition total_canonical_in_frame :=
  let inputs := [v 4;v 5;v 10;v 11] in
  span (mH (w W) (w E)) (carried_ frame_part inputs) (thenm (w W) (v 11) (w E) (v 5) (v 9))
    (w z) (v 3) (drop_ frame_part inputs).
Local Definition second_decl :=
  let part := part_of_map (wk 8 T) (wk 8 E) (wk 8 W) (wk 8 t) (wk 8 z) in
  eqm (wk 8 W) (wk 8 E) (carried_ part [v 0;v 1;v 6;v 7]) (thenm (wk 8 W) (v 7) (wk 8 E) (v 1) (v 5)).

Local Opaque thenm.
Local Lemma second_binding : nth_error frame 3 = Some second_decl.
Proof.
  unfold morphism_frame. cbv zeta.
  destruct (ChiRightRestrictionNaturality.right_cone_widths variance side E X p T u a ell) as (size & mors).
  rewrite size.
  rewrite nth_error_app1 by (rewrite mor_ctx_length, RuleWidths.wk_signature_mor_length, mors; lia).
  unfold mor_ctx. cbv zeta. rewrite RuleWidths.wk_signature_mor_length, mors.
  change (Some (mor_ty Last (entries (wk_sg 2 (wk_sg 6 R))) 2
    (wks 2 (wks 6 args)) (wks 2 (vs 0 6)) [v 0;v 1] (wks 2 (wks 6 (one_mor Last (entries R) args)))) =
    Some second_decl).
  f_equal.
  rewrite MorphismContractionComputation.wk_sg_add, ConeSubstitution.wk_sg_as_sub, rsg_substitution.
  change (2 + 6) with 8. rewrite <- !wk_as_sub.
  rewrite right_cone_shape, ChiSourceChange.left_chi_shape.
  set (first := field (mapT (v 0) (wk 1 (wk 8 T))) [Some 1]).
  set (A := mapT (v 1) (wk 2 (wk 8 E))).
  set (P1 := ChiLeftCoordinateIdentity.part T W t).
  assert (ones : skipn 4 (one_mor Last (entries R) args) = [carried_one P1;id_ob W]).
  { unfold P1. rewrite right_cone_shape, ChiSourceChange.left_chi_shape. reflexivity. }
  assert (shifted : skipn 4 (wks 2 (wks 6 (one_mor Last (entries R) args))) =
    one_mor Last [first;carrier] [wk 8 t;wk 8 W]).
  { rewrite !MorphismContractionComputation.wks_add.
    unfold wks. rewrite skipn_map, ones. cbn [map].
    rewrite !wk_as_sub, subst_identity.
    unfold P1. rewrite (carried_one_substitution _ _ _ (ChiRightCanonicalCoordinate.first_part_substitution _ _ _ _)).
    rewrite <- !wk_as_sub. reflexivity. }
  unfold first.
  cbn [mor_ty ChiConeStructures.extend_right_cone entries total mor_size entry_size Nat.leb Nat.sub Nat.add comp_ty part_sources part_ty cut skipn wks vs map seq nth wk tr_tm].
  change (2 + 6) with 8.
  lazymatch goal with |- comp_at _ _ _ _ _ _ _ ?used _ _ = _ =>
    replace used with (one_mor Last [first;carrier] [wk 8 t;wk 8 W]) by (symmetry; exact shifted)
  end.
  rewrite (wk_add 2 6 t), (wk_add 2 6 W), (wk_add 2 6 z).
  pose proof (full_star_comma_target_morphism_shape variance side (wk 8 T) (wk 8 E) (wk 8 u)
    (wk 8 W) (wk 8 t) (wk 8 z) (wk 8 m) (v 7) (v 6) (v 5) (v 4) (v 1) (v 0)) as shape.
  destruct variance, side; exact shape.
Qed.
Local Lemma second_frame_path_typed Σ Γ :
  derivable Σ (j_ctx (frame ++ Γ)) ->
  derivable Σ (j_tm (frame ++ Γ) (v 3)
    (eqm (w W) (w E) (carried_ frame_part [v 4;v 5;v 10;v 11])
      (thenm (w W) (v 11) (w E) (v 5) (v 9)))).
Proof.
  intro typed.
  pose proof (variable_derivable Σ (frame ++ Γ) 3 second_decl typed
    ltac:(rewrite nth_error_app1; [apply second_binding|rewrite morphism_frame_width;
      destruct (ChiRightRestrictionNaturality.right_cone_widths variance side E X p T u a ell) as (size & mors);
      rewrite size, mors; lia])) as second.
  unfold second_decl in second. cbv zeta in second.
  rewrite ChiRightUnrestrictionCongruence.wk_ty_as_sub, subst_eqm, subst_thenm in second.
  rewrite (carried_substitution _ _ _ (FullStarCommaCoordinateUnit.coordinate_part_substitution _ _ _ _ _ _ 2 ltac:(lia))) in second.
  cbn [sub_args map] in second.
  unfold shift_variables in second.
  rewrite <- !wk_as_sub, !wk_add in second.
  exact second.
Qed.

Theorem total_canonical_in_frame_typed Σ Γ :
  definitions_ok Σ -> derivable Σ (j_ctx (frame ++ Γ)) ->
  derivable Σ (j_tm (frame ++ Γ) (w W) star) ->
  derivable Σ (j_tm (frame ++ Γ) (w T) star) ->
  derivable Σ (j_tm (frame ++ Γ) (w E) star) ->
  derivable Σ (j_tm (frame ++ Γ) (w t) (mapT (w W) (w T))) ->
  derivable Σ (j_tm (frame ++ Γ) (w z) (mapT (w W) (w E))) ->
  derivable Σ (j_tm (frame ++ Γ) (v 11) star) ->
  derivable Σ (j_tm (frame ++ Γ) (v 5) (mapT (w W) (v 11))) ->
  derivable Σ (j_tm (frame ++ Γ) (v 10) (mapT (v 11) (w T))) ->
  derivable Σ (j_tm (frame ++ Γ) (v 9) (mapT (v 11) (w E))) ->
  derivable Σ (j_tm (frame ++ Γ) total_canonical_in_frame
    (eqm (w W) (w E) (thenm (w W) (v 11) (w E) (v 5) (v 9)) (w z))).
Proof.
  intros registry typed Wt Tt Et tt zt carrier_t kt ft yt.
  pose proof (ChiRightCanonicalCoordinate.first_frame_path_typed variance side E X p T u a ell W t z m k r
    Σ Γ typed) as first.
  pose proof (second_frame_path_typed Σ Γ typed) as second.
  destruct (pull_second_part_drop_typed Σ (frame ++ Γ) (w T) (w E) (v 0)
    (w W) (w t) (w z) (v 0) (v 11) (v 10) (v 5) (v 4)
    registry Tt Et Wt tt zt carrier_t ft kt first) as [carry_t drop_t].
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt carrier_t Et kt yt) as appeared_t.
  exact (unary_map_span_typed Σ (frame ++ Γ) (w W) (w E) _ _ (w z) _ _
    registry Wt Et carry_t appeared_t zt second drop_t).
Qed.
End Frame.
