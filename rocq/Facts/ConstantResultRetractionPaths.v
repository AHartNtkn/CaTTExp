(* Lifting a comparison through a typed retraction. The lift has the
   same action under the retraction as the supplied comparison. *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ConeSubstitution ContractionReflexivityTyping RenamingInduction ConstantResultComposition ConstantResultCongruenceComposition
  EqualityCongruenceTyping EqualityDifferenceReadback EqualityNormalizationNaturality EqualityPathTransport
  EqualityPointElimination EqualityTargetTransportLaws EqualityTransportPrefixCancellation
  Presupposition ResultTypeFormation SquareResultCongruence SubstitutionJudgment TermFormation.
Import ListNotations.

Section Lift.
Context (g : nat) (A0 B0 : ty) (a a' b b' F G eta x y q : tm).
Local Definition A := cell Eq g A0 a a'.
Local Definition B := cell Eq g B0 b b'.
Local Definition composite := compose_open_terms G F.
Local Definition source_image t := F[! [t]].
Local Definition returned t := G[! [source_image t]].
Local Definition unit t := eta[! [t]].
Local Definition observed := square_result_congruence g B A G (source_image x) (source_image y) q.
Local Definition attached := target_transport g A (returned x) (returned y) y observed (unit y).
Definition retract_comparison_lift :=
  fixed_endpoint_transport false true g A (returned x) x y (unit x) attached.
Local Definition lifted_image := square_result_congruence g A B F x y retract_comparison_lift.
Local Definition lifted_observation := square_result_congruence g B A G (source_image x) (source_image y) lifted_image.
Local Definition composite_action := square_result_congruence g A A composite x y retract_comparison_lift.
Local Definition final_span := cell Eq g A (returned x) y.
Local Definition before_cancel := target_transport g A (returned x) (returned y) y composite_action (unit y).
Local Definition after_cancel := target_transport g A (returned x) (returned y) y lifted_observation (unit y).
Local Definition roundtrip := fixed_endpoint_transport_roundtrip false true g A (returned x) y attached x (unit x).
Local Definition natural := equality_normalization_naturality g A0 a a' composite eta x y retract_comparison_lift.
Local Definition compose_beta := constant_result_congruence_composition g A0 B0 A0 a a' b b' a a' G F x y retract_comparison_lift.
Local Definition base_change := target_transport_path_change g A (returned x) (returned y) y
  (unit y) composite_action lifted_observation compose_beta.
Local Definition compare := equality_path_rebase true g final_span after_cancel before_cancel attached
  (equality_path_rebase false g final_span after_cancel after_cancel before_cancel (reflT final_span after_cancel) base_change)
  (equality_path_rebase true g final_span before_cancel
    (target_transport g A (returned x) x y (unit x) retract_comparison_lift) attached natural roundtrip).
Definition retract_comparison_lift_action :=
  target_transport_cancel_prefix g A (returned x) (returned y) y (unit y) lifted_observation observed compare.

Theorem retract_comparison_lift_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_ty Gamma A) ->
  derivable Sigma (j_ty Gamma B) ->
  derivable Sigma (j_tm (A :: Gamma) F (wk_ty 1 B)) ->
  derivable Sigma (j_tm (B :: Gamma) G (wk_ty 1 A)) ->
  derivable Sigma (j_tm (A :: Gamma) eta (eqT (wk_ty 1 A) composite (var 0))) ->
  derivable Sigma (j_tm Gamma x A) ->
  derivable Sigma (j_tm Gamma y A) ->
  derivable Sigma (j_tm Gamma q (cell Eq g B (source_image x) (source_image y))) ->
  derivable Sigma (j_tm Gamma retract_comparison_lift (cell Eq g A x y)) /\
  derivable Sigma (j_tm Gamma retract_comparison_lift_action
    (eqT (cell Eq g A (returned x) (returned y)) lifted_observation observed)).
Proof.
  intros checked At Bt Ft Gt eta_t xt yt qt.
  assert (A_gap : derivable Sigma (j_side (s_gap Eq g A)))
    by (eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]).
  assert (B_gap : derivable Sigma (j_side (s_gap Eq g B)))
    by (eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]).
  assert (A_shape : forall t u, eqT A t u = cell Eq g A t u).
  { intros t u. exact (formed_higher_equality_type _ _ _ _ _ _ _ _ At). }
  assert (B_shape : forall t u, eqT B t u = cell Eq g B t u).
  { intros t u. exact (formed_higher_equality_type _ _ _ _ _ _ _ _ Bt). }
  assert (F_app : forall t, derivable Sigma (j_tm Gamma t A) ->
    derivable Sigma (j_tm Gamma (source_image t) B)).
  { intros t tt. exact (constant_body_instance Sigma Gamma A B F t checked Ft tt). }
  assert (G_app : forall t, derivable Sigma (j_tm Gamma t A) ->
    derivable Sigma (j_tm Gamma (returned t) A)).
  { intros t tt. exact (constant_body_instance Sigma Gamma B A G (source_image t) checked Gt (F_app t tt)). }
  assert (unit_t : forall t, derivable Sigma (j_tm Gamma t A) ->
    derivable Sigma (j_tm Gamma (unit t) (cell Eq g A (returned t) t))).
  { intros t tt.
    assert (args : derivable Sigma (j_args Gamma [t] [A])).
    { apply arguments_ext_iff. split.
      - apply arguments_empty_iff. exact (term_context _ _ _ _ tt).
      - now rewrite EqualityCongruenceTyping.substitute_empty_type. }
    pose proof (EqualityCongruenceTyping.relative_term_substitution Sigma Gamma [A] [t] eta _
      checked args eta_t) as applied.
    unfold composite in applied.
    rewrite subst_eqT, EqualityPointElimination.substitute_at_one_weakening, compose_open_terms_instance, A_shape in applied.
    exact applied. }
  pose proof (constant_result_congruence_typed Sigma Gamma g B A G (source_image x) (source_image y) q
    checked Bt At B_gap (fun t => formed_higher_reflexivity_typed _ _ _ _ _ _ t At)
    Gt (F_app x xt) (F_app y yt) qt) as obs_t.
  fold observed returned in obs_t. rewrite A_shape in obs_t.
  pose proof (target_transport_typed Sigma Gamma g A (returned x) (returned y) y observed (unit y)
    checked At A_gap (G_app x xt) (G_app y yt) yt obs_t (unit_t y yt)) as attached_t.
  pose proof (fixed_endpoint_transport_typed Sigma Gamma false true g A (returned x) x y (unit x) attached
    checked At A_gap (G_app x xt) xt yt (unit_t x xt) attached_t) as lift_t.
  split; [exact lift_t|].
  pose proof (fixed_endpoint_transport_roundtrip_typed false true g A (returned x) y attached Sigma Gamma x (unit x)
    checked At A_gap (G_app x xt) xt yt (unit_t x xt) attached_t) as roundtrip_t.
  pose proof (compose_open_terms_typed Sigma Gamma A B A G F checked Gt Ft) as composite_t.
  pose proof (equality_normalization_naturality_typed g A0 a a' composite eta x Sigma Gamma y
    retract_comparison_lift checked At xt yt lift_t composite_t eta_t) as natural_t.
  rewrite normalization_naturality_type_expansion in natural_t.
  unfold composite in natural_t. rewrite !compose_open_terms_instance in natural_t.
  fold returned unit composite_action in natural_t.
  pose proof (constant_result_congruence_composition_typed g A0 B0 A0 a a' b b' a a' G F x
    Sigma Gamma y retract_comparison_lift checked At Bt At xt yt lift_t Ft Gt) as compose_t.
  change (derivable Sigma (j_tm Gamma compose_beta
    (eqT (eqT A (returned x) (returned y)) composite_action lifted_observation))) in compose_t.
  rewrite A_shape in compose_t.
  assert (returned_span : derivable Sigma (j_ty Gamma (cell Eq g A (returned x) (returned y)))).
  { apply ContractionReflexivityTyping.reflexivity_cell_formation;
      [exact At|exact (G_app x xt)|exact (G_app y yt)|].
    exact (RenamingInduction.derivable_side_holds _ _ A_gap). }
  pose proof compose_t as explicit_t.
  rewrite (formed_higher_equality_type _ _ _ _ _ _ _ _ returned_span) in explicit_t.
  destruct (typed_cell_endpoints _ _ _ _ _ _ _
    (Logic.proj2 (term_presupposition _ _ _ _ checked explicit_t))) as [comp_t iter_t].
  pose proof (target_transport_path_change_typed g A (returned x) (returned y) y
    (unit y) Sigma Gamma composite_action lifted_observation compose_beta
    checked At A_gap (G_app x xt) (G_app y yt) yt (unit_t y yt) comp_t iter_t compose_t) as change_t.
  fold final_span before_cancel after_cancel in change_t, natural_t, roundtrip_t.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked attached_t)) as final_type.
  assert (final_gap : derivable Sigma (j_side (s_gap Eq g final_span)))
    by (eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]).
  assert (final_shape : forall t u, eqT final_span t u = cell Eq g final_span t u).
  { intros. exact (formed_higher_equality_type _ _ _ _ _ _ _ _ final_type). }
  change (derivable Sigma (j_tm Gamma base_change (eqT final_span before_cancel after_cancel))) in change_t.
  change (derivable Sigma (j_tm Gamma natural (eqT final_span before_cancel
    (target_transport g A (returned x) x y (unit x) retract_comparison_lift)))) in natural_t.
  change (derivable Sigma (j_tm Gamma roundtrip (eqT final_span
    (target_transport g A (returned x) x y (unit x) retract_comparison_lift) attached))) in roundtrip_t.
  rewrite final_shape in change_t, natural_t, roundtrip_t.
  destruct (typed_cell_endpoints _ _ _ _ _ _ _
    (Logic.proj2 (term_presupposition _ _ _ _ checked change_t))) as [before_t after_t].
  destruct (typed_cell_endpoints _ _ _ _ _ _ _
    (Logic.proj2 (term_presupposition _ _ _ _ checked roundtrip_t))) as [right_t _].
  pose proof (formed_higher_reflexivity_typed _ _ _ _ _ _ _ final_type after_t) as id_t.
  rewrite final_shape in id_t.
  pose proof (equality_path_rebase_typed Sigma Gamma false g final_span after_cancel after_cancel before_cancel
    (reflT final_span after_cancel) base_change checked final_type final_gap after_t after_t before_t id_t change_t)
    as backward_t.
  pose proof (equality_path_rebase_typed Sigma Gamma true g final_span before_cancel
    (target_transport g A (returned x) x y (unit x) retract_comparison_lift) attached natural roundtrip
    checked final_type final_gap before_t right_t attached_t natural_t roundtrip_t) as forward_t.
  pose proof (equality_path_rebase_typed Sigma Gamma true g final_span after_cancel before_cancel attached
    _ _ checked final_type final_gap after_t before_t attached_t backward_t forward_t) as compare_t.
  rewrite <- final_shape in compare_t.
  exact (target_transport_cancel_prefix_typed g A (returned x) (returned y) y (unit y)
    lifted_observation observed compare Sigma Gamma checked At A_gap (G_app x xt)
    (G_app y yt) yt (unit_t y yt) iter_t obs_t compare_t).
Qed.
End Lift.
