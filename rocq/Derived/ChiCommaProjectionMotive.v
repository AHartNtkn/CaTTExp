(* Substitution and contraction for the coordinate compatibility motive. *)
From CaTTExp.Kernel Require Import Judgments.
From Stdlib Require Import Lia.
From CaTTExp.Facts Require Import JudgmentPresentations SubstitutionJudgment TermFormation ConeSubstitution ConePartsSubstitution CylinderEvaluationPostcomposition FibrationSubstitution MorphismTelescopeFormation
  PasteSubstitution RuleWidths PullConeSubstitution PullbackConeBaseNaturality PullbackEndpointProjectionPasting
  SignatureOverCellPartsSubstitution SelfPullDataSubstitution.
From CaTTExp.Derived Require Import ChiCommaEndomorphism.
From CaTTExp.Derived Require Import ChiCommaProjectionTerm.
Import ChiCommaProjectionPoint.
Import ListNotations.
Module Point := ChiCommaProjectionPoint.
Local Abbreviation v := var.
Definition comma_projection_motive (first : bool) variance side V E a W u y g :=
  let J := comma_sg variance side V E a in
  let U := gen J 0 in let p := gen J 1 in
  let args := [g;y;u;W] in let center := lft J args 0 in
  let w := wk 4 in let P := comma_sg variance side (w V) (w E) (w a) in
  let index := if first then 1 else 2 in
  let Y := if first then V else E in
  let x := if first then u else y in
  let t := gen J index in
  let appeared := thenm (w W) (w U) (w Y) (v 3) (w t) in
  let source := w (thenm W U Y center t) in
  let part := part_at P (map w args) index in
  let inputs := if first then [v 3;w U] else [v 2;v 3;w p;w U] in
  let carried := carried_ part inputs in let drop := drop_ part inputs in
  let computed := span (mH (w W) (w Y)) carried appeared (w x) (v (if first then 2 else 1)) drop in
  let compare := Point.comma_comparison_in_frame variance side V E a W u y g in
  let projection := PullbackEndpointProjectionPasting.post_path (w W) (w U) (w Y) (w t) (w center) (v 3) compare in
  eqq (w W) (w Y) source (w x)
    (cylinder_endpoint_chain (w W) (w Y) source appeared (w x) projection computed) (w (cone_beta J args index)).
Lemma comma_projection_motive_instance first variance side V E a W u y g h0 h1 h2 h3 :
  (comma_projection_motive first variance side V E a W u y g)[^ [h0;h1;h2;h3]] =
  Point.comma_raw_projection_type variance side V E a W u y g first [h0;h1;h2;h3].
Proof.
  set (h := [h0;h1;h2;h3]).
  set (f := at_ h).
  assert (width : length h = 4) by reflexivity.
  assert (J_eq : sub_sg f (comma_sg variance side (wk 4 V) (wk 4 E) (wk 4 a)) = comma_sg variance side V E a).
  { rewrite comma_sig_substitution. unfold f. now rewrite !instantiate_weakened_telescope_term by exact width. }
  assert (args_eq : sub_args f (map (wk 4) [g;y;u;W]) = [g;y;u;W]).
  { unfold f. cbn [map sub_args]. now rewrite !instantiate_weakened_telescope_term by exact width. }
  pose proof (PullConeSubstitution.part_at_carrier_cone_substitution f
    (comma_sg variance side (wk 4 V) (wk 4 E) (wk 4 a)) (map (wk 4) [g;y;u;W]) (if first then 1 else 2)
    (SignatureOverCellPartsSubstitution.comma_signature_carrier_cone variance side (wk 4 V) (wk 4 E) (wk 4 a)))
    as part.
  assert (part_eq : cone_part_substituted f
    (part_at (comma_sg variance side (wk 4 V) (wk 4 E) (wk 4 a)) (map (wk 4) [g; y; u; W]) (if first then 1 else 2))
    (part_at (comma_sg variance side V E a) [g;y;u;W] (if first then 1 else 2))).
  { rewrite J_eq, args_eq in part. apply part; destruct first, variance, side; cbn; lia. }
  unfold comma_projection_motive, Point.comma_raw_projection_type, ChiCommaProjectionReadout.change_type. cbv zeta.
  unfold Point.index, Point.Y, Point.t, Point.coordinate, Point.coordinate_inputs, Point.point_beta.
  destruct first; cbv iota; fold h f;
  rewrite subst_eqq;
  unfold cylinder_endpoint_chain, span;
  rewrite !subst_glue, !subst_mH;
  cbn [sub_args map];
  rewrite !subst_glue, !subst_mH;
  cbn [sub_args map];
  rewrite (carried_substitution _ _ _ part_eq), (drop_substitution _ _ _ part_eq);
  cbn [sub_args map];
  unfold PullbackEndpointProjectionPasting.post_path;
  rewrite !PullbackConeBaseNaturality.unary_post_path_substitution, !subst_thenm;
  change (sub f (Point.comma_comparison_in_frame variance side V E a W u y g))
    with ((Point.comma_comparison_in_frame variance side V E a W u y g)[! h]);
  rewrite Point.comma_comparison_in_frame_instance by exact width;
  unfold f; rewrite !instantiate_weakened_telescope_term by exact width;
  unfold h; reflexivity.
Qed.

Local Lemma comma_morphism_width variance side V E a :
  sg_mor (comma_sg variance side V E a) = 4.
Proof. now destruct variance, side. Qed.

Section Apply.
Context (first : bool) (variance : sign) (side : side) (V E a W u y g : tm).
Local Abbreviation J := (comma_sg variance side V E a).
Local Abbreviation args := [g;y;u;W].
Local Abbreviation M := (ordinary_motive (eLift J args)).
Local Abbreviation C := (comma_projection_motive first variance side V E a W u y g).
Local Abbreviation F := (comma_morphism_context variance side V E a W u y g).
Local Abbreviation U := (gen J 0).
Local Abbreviation center := (lft J args 0).
Local Definition point := Point.comma_projection_point variance side V E a W u y g first.

Definition comma_projection_contraction h := con M C point h.

Theorem comma_projection_contraction_typed Sigma Gamma h :
  derivable Sigma (j_tm Gamma (chi_comma_cone_comparison variance side V E a W u y g h)
    (eqm W U center (nth 3 h (v 0)))) ->
  derivable Sigma (j_ty (F ++ Gamma) C) ->
  derivable Sigma (j_tm Gamma point
    (Point.comma_raw_projection_type variance side V E a W u y g first (lifts J args 4))) ->
  derivable Sigma (j_tm Gamma (comma_projection_contraction h)
    (Point.comma_raw_projection_type variance side V E a W u y g first h)).
Proof.
  intros comparison formed typed_point.
  change (derivable Sigma (j_tm Gamma
    (con M (ChiCommaEndomorphism.motive variance side V E a W u y g) (reflT (mapT W U) center) h)
    (eqm W U center (nth 3 h (v 0))))) in comparison.
  apply term_derivation_iff in comparison as (ps & row & premises).
  destruct (con_uses_telescope_contraction _ _ _ _ _ _ _ _ row) as (K & computed & inputs).
  destruct (Logic.proj1 inputs premises) as (contract & ordinary).
  pose proof (Forall_inv (Forall_inv_tail (Forall_inv_tail (Forall_inv_tail ordinary)))) as typed_args.
  assert (direction : dir_of J = Last) by (destruct variance, side; reflexivity).
  assert (computed_shape :
    telescope K = F /\ point_ K = lifts J args 4 /\ condition K C = j_side (s_maps C)).
  { cbn [motive_tel contracts_to] in computed.
    rewrite direction in computed.
    destruct (subst_ok Gamma args (sg_ctx (entries J))); [|discriminate].
    injection computed as <-.
    split; [unfold comma_morphism_context; reflexivity|].
    split; [|reflexivity].
    change (lifts J args (sg_mor J) = lifts J args 4).
    now rewrite comma_morphism_width. }
  destruct computed_shape as (context & lifted & maps).
  assert (instance : forall hs, length hs = 4 ->
    C[^ hs] = Point.comma_raw_projection_type variance side V E a W u y g first hs).
  { intros [|h0 [|h1 [|h2 [|h3 [|extra tail]]]]] width; try discriminate.
    apply comma_projection_motive_instance. }
  assert (actual_width : length h = 4).
  { rewrite (arguments_length _ _ _ _ typed_args), context.
    unfold F, comma_morphism_context.
    now rewrite mor_ctx_length, comma_morphism_width. }
  assert (point_width : length (point_ K) = 4).
  { rewrite lifted. unfold lifts. now rewrite length_map, length_rev, length_seq. }
  rewrite <- instance by exact actual_width.
  apply term_derivation_iff.
  eexists. split.
  - unfold comma_projection_contraction. cbn [rule_tm]. rewrite computed. reflexivity.
  - apply (Logic.proj2 (contraction_premises_iff _ _ _ _ _ computed)).
    split; [exact contract|].
    constructor; [now rewrite context|].
    constructor.
    + cbn [motive_condition]. rewrite maps.
      eapply derive; [apply r_side; exact I|constructor].
    + constructor; [rewrite instance by exact point_width; now rewrite lifted|].
      constructor; [exact typed_args|constructor].
Qed.
End Apply.
