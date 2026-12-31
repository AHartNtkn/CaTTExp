(* The base projection motive for equality contraction of ordinary pullback cones. *)
From Stdlib Require Import Lia.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import AmbientLiftFormation CompleteSubstitution ConePartsSubstitution ConeSubstitution ContractionReflexivity
  JudgmentPresentations PasteSubstitution PostcompositionSubstitution Presupposition PullbackConeCenterComputation
  PullbackConeUniqueness PullConeSubstitution RecordedSourceActions RunSound SourceSubstitution SubstitutionContractions
  SubstitutionInduction SubstitutionJudgment TermFormation UnaryMapEquations.
Import ListNotations.
Local Abbreviation v := var.
Local Definition parameters :=
  [star; star; star; mapT (v 0) (v 2); mapT (v 1) (v 2); star;
   mapT (v 5) (v 0); mapT (v 5) (v 1);
   eqm (v 5) (v 2) (thenm (v 5) (v 0) (v 2) (v 6) (v 3)) (thenm (v 5) (v 1) (v 2) (v 7) (v 4))].
Local Definition e := v 2.
Local Definition x := v 1.
Local Definition W := v 3.
Local Definition S0 := v 7.
Local Definition E := v 8.
Local Definition X := v 6.
Local Definition p := v 5.
Local Definition t := v 4.
Local Definition z := v 0.
Local Definition P := pull_sg E S0 X p t.
Local Definition args := [z; x; e; W].
Local Definition T := mor_ctx P args (gens P) (one_mor Last (entries P) args).
Local Definition frame := T ++ tel_ctx parameters.

Local Definition projected_beta E S X p t W e x square k h1 h2 :=
  let P := pull_sg E S X p t in let args := [square; x; e; W] in
  let range := [h1; k; gen P 1; gen P 0] in
  let D := part_at P args 2 in
  span (type_ D) (carried_ D range) (thenm W (gen P 0) S k (gen P 2)) x h2 (drop_ D range).

Definition pullback_cone_base_projection_naturality_type E S X p t W e x square k h1 h2 h3 :=
  let P := pull_sg E S X p t in let args := [square; x; e; W] in
  let U := gen P 0 in let q := gen P 2 in
  let center := into_pull E S X p t W e x square in
  let from := thenm W U S center q in let to_ := thenm W U S k q in
  let alpha := pullback_cone_to_center E S X p t W e x square [h3; h2; h1; k] in
  let beta := projected_beta E S X p t W e x square k h1 h2 in
  let center_beta := cone_beta P args 2 in
  let base_path := term (postc (Cel (Hm W U center k) alpha) S q) in
  eqq W S from x (glue (mH W S) [from; to_; x] [(0, 1, base_path); (1, 2, beta)] 0 2) center_beta.

Local Definition motive :=
  let w := wk 4 in
  pullback_cone_base_projection_naturality_type (w E) (w S0) (w X) (w p) (w t) (w W)
    (w e) (w x) (w z) (v 3) (v 2) (v 1) (v 0).

Local Lemma empty_context : derivable [] (j_ctx []).
Proof. eapply derive; [apply r_empty|constructor]. Qed.

Local Lemma frame_typed : derivable [] (j_ctx frame).
Proof. apply (run_sound [] 85 [] _ empty_context). vm_compute. reflexivity. Qed.

Local Lemma motive_typed : derivable [] (j_ty frame motive).
Proof. apply (run_sound [] 92 _ _ frame_typed). vm_compute. reflexivity. Qed.

Local Definition center := into_pull E S0 X p t W e x z.
Local Definition U := gen P 0.
Local Definition q := gen P 2.
Local Definition center_base := thenm W U S0 center q.
Local Definition data_point := lifts P args 4.
Local Definition point_path :=
  term (postc (Cel (Hm W U center center) (pullback_cone_to_center E S0 X p t W e x z data_point)) S0 q).
Local Definition beta := cone_beta P args 2.
Local Definition chain_unit_parameters :=
  [star; star; mapT (v 0) (v 1); mapT (v 0) (v 1); eqm (v 0) (v 1) (v 2) (v 2);
   eqm (v 0) (v 1) (v 2) (v 3);
   eqq (v 0) (v 1) (v 2) (v 2) (v 4) (reflT (mapT (v 0) (v 1)) (v 2))].
Local Definition chain_unit_type W S a b h k :=
  eqq W S a b (glue (mH W S) [a; a; b] [(0, 1, h); (1, 2, k)] 0 2) k.
Local Definition chain_unit W S a b h k l :=
  gencoh chain_unit_parameters (chain_unit_type (v 0) (v 1) (v 2) (v 3) (v 4) (v 5)) [W; S; a; b; h; k; l].
Local Definition point :=
  chain_unit W S0 center_base x point_path beta (pullback_cone_center_projection_computation E S0 X p t W e x z).

Local Lemma point_motive_shape :
  motive[^ data_point] = chain_unit_type W S0 center_base x point_path beta.
Proof. vm_compute. reflexivity. Qed.

Local Lemma point_typed : derivable [] (j_tm (tel_ctx parameters) point (motive[^ data_point])).
Proof.
  pose proof (run_sound [] 75 [] (j_ctx (tel_ctx parameters)) empty_context ltac:(vm_compute; reflexivity))
    as base_context.
  apply (run_sound [] 120 _ _ base_context). vm_compute. reflexivity.
Qed.

Local Definition actual_args := [v 0; v 1; v 2; v 3].
Local Definition actual_motive :=
  let w := wk 4 in
  pullback_cone_base_projection_naturality_type (w (wk 4 E)) (w (wk 4 S0)) (w (wk 4 X))
    (w (wk 4 p)) (w (wk 4 t)) (w (wk 4 W)) (w (wk 4 e)) (w (wk 4 x)) (w (wk 4 z))
    (v 3) (v 2) (v 1) (v 0).
Local Definition generic_comparison :=
  con (ordinary_motive (eLift (wk_sg 4 P) (map (wk 4) args))) actual_motive (wk 4 point) actual_args.

Local Lemma generic_comparison_typed : derivable [] (j_tm frame generic_comparison (actual_motive[^ actual_args])).
Proof. apply (run_sound [] 135 _ _ frame_typed). vm_compute. reflexivity. Qed.

Local Lemma generic_type_shape :
  actual_motive[^ actual_args] =
  pullback_cone_base_projection_naturality_type
    (wk 4 E) (wk 4 S0) (wk 4 X) (wk 4 p) (wk 4 t) (wk 4 W) (wk 4 e) (wk 4 x) (wk 4 z)
    (v 3) (v 2) (v 1) (v 0).
Proof. vm_compute. reflexivity. Qed.

Local Lemma generic_contraction :
  telescope_contracts [] (tel_ctx parameters) (eLift P args) T data_point.
Proof.
  assert (formed : derivable [] (j_ctx (tel_ctx parameters))).
  { apply (run_sound [] 76 [] _ empty_context). vm_compute. reflexivity. }
  assert (center_typed : derivable [] (j_tm (tel_ctx parameters) center (mapT W U))).
  { apply (run_sound [] 80 _ _ formed). vm_compute. reflexivity. }
  destruct (pullback_cone_lift_inputs_typed E S0 X p t W e x z [] (tel_ctx parameters) center_typed)
    as [signature actual].
  pose proof (Logic.proj1 (signature_over_iff [] (tel_ctx parameters) Last (entries P)) signature)
    as signature_premises.
  apply arguments_premises_iff in actual as (ps & args_computed & args_checked).
  set (K := Contraction ((j_side (s_signature P) :: sg_ok (tel_ctx parameters) P) ++ ps)
    T data_point (fun C => j_side (s_maps C))).
  apply (telescope_contraction [] (tel_ctx parameters) (eLift P args) K).
  - change (subst_ok (tel_ctx parameters) args (sg_ctx (entries P)) = Some ps) in args_computed.
    change (option_map (fun ps' => Contraction ((j_side (s_signature P) :: sg_ok (tel_ctx parameters) P) ++ ps')
      T data_point (fun C => j_side (s_maps C))) (subst_ok (tel_ctx parameters) args (sg_ctx (entries P))) = Some K).
    now rewrite args_computed.
  - change (Forall (derivable []) ((j_side (s_signature P) :: sg_ok (tel_ctx parameters) P) ++ ps)).
    apply Forall_app. split; assumption.
Qed.

Local Lemma pullback_carrier_map_substitution f E0 S X0 p0 t0 W0 :
  sub_ty f (mapT W0 (gen (pull_sg E0 S X0 p0 t0) 0)) =
  mapT (sub f W0) (gen (pull_sg (sub f E0) (sub f S) (sub f X0) (sub f p0) (sub f t0)) 0).
Proof.
  change (mapT (sub f W0) (sub f (gen (pull_sg E0 S X0 p0 t0) 0)) =
    mapT (sub f W0) (gen (pull_sg (sub f E0) (sub f S) (sub f X0) (sub f p0) (sub f t0)) 0)).
  now rewrite subst_pull_part.
Qed.

Local Lemma cone_to_center_substitution f E0 S X0 p0 t0 W0 e0 x0 z0 h :
  sub f (pullback_cone_to_center E0 S X0 p0 t0 W0 e0 x0 z0 h) =
  pullback_cone_to_center (sub f E0) (sub f S) (sub f X0) (sub f p0) (sub f t0) (sub f W0)
    (sub f e0) (sub f x0) (sub f z0) (sub_args f h).
Proof.
  unfold pullback_cone_to_center, PullbackConeUniqueness.motive.
  rewrite SubstitutionContractions.substitute_con_syntax.
  unfold PullbackConeUniqueness.U, PullbackConeUniqueness.center, PullbackConeUniqueness.P, PullbackConeUniqueness.args.
  replace (sub_motive f (ordinary_motive (eLift (pull_sg E0 S X0 p0 t0) [z0; x0; e0; W0])))
    with (ordinary_motive (eLift (sub_sg f (pull_sg E0 S X0 p0 t0)) (sub_args f [z0; x0; e0; W0]))) by reflexivity.
  change (up_sub (tel_size (motive_tel (ordinary_motive (eLift (pull_sg E0 S X0 p0 t0) [z0; x0; e0; W0])))) f)
    with (up_sub 4 f).
  rewrite subst_pull_sg, subst_eqT, subst_wk_ty, SourceSubstitution.sub_wk_ambient, subst_reflT.
  rewrite !subst_into_pull, !pullback_carrier_map_substitution.
  reflexivity.
Qed.

Local Lemma projected_beta_substitution f E0 S X0 p0 t0 W0 e0 x0 z0 k h1 h2 :
  sub f (projected_beta E0 S X0 p0 t0 W0 e0 x0 z0 k h1 h2) =
  projected_beta (sub f E0) (sub f S) (sub f X0) (sub f p0) (sub f t0) (sub f W0)
    (sub f e0) (sub f x0) (sub f z0) (sub f k) (sub f h1) (sub f h2).
Proof.
  unfold projected_beta, span. cbv zeta.
  rewrite subst_glue. cbn [sub_args map fst snd].
  rewrite subst_thenm, !subst_pull_part.
  pose proof (pull_part_at_substitution f E0 S X0 p0 t0 [z0; x0; e0; W0] 2
    eq_refl ltac:(cbn; lia)) as image.
  rewrite (carried_substitution _ _ _ image), (drop_substitution _ _ _ image), (cone_part_type_substitution _ _ _ image).
  cbn [sub_args map]. now rewrite !subst_pull_part.
Qed.

Local Lemma unary_post_path_substitution f W0 U0 S q0 a b h :
  sub f (term (postc (Cel (Hm W0 U0 a b) h) S q0)) =
  term (postc (Cel (Hm (sub f W0) (sub f U0) (sub f a) (sub f b)) (sub f h)) (sub f S) (sub f q0)).
Proof.
  pose proof (f_equal term (postc_substitution f (Hm W0 U0 a b) h S q0 ltac:(discriminate))) as image.
  change (sub f (term (postc (Cel (Hm W0 U0 a b) h) S q0)) =
    term (postc (Cel (sub_hom f (Hm W0 U0 a b)) (sub f h)) (sub f S) (sub f q0))) in image.
  now rewrite subst_hm in image.
Qed.

Local Lemma comparison_type_substitution f E0 S X0 p0 t0 W0 e0 x0 z0 k h1 h2 h3 :
  sub_ty f (pullback_cone_base_projection_naturality_type E0 S X0 p0 t0 W0 e0 x0 z0 k h1 h2 h3) =
  pullback_cone_base_projection_naturality_type (sub f E0) (sub f S) (sub f X0) (sub f p0) (sub f t0)
    (sub f W0) (sub f e0) (sub f x0) (sub f z0) (sub f k) (sub f h1) (sub f h2) (sub f h3).
Proof.
  unfold pullback_cone_base_projection_naturality_type. cbv zeta.
  rewrite subst_eqq, subst_glue, subst_mH, !subst_thenm, !subst_into_pull, !subst_pull_part.
  rewrite pull_cone_beta_substitution by (try reflexivity; lia).
  cbn [sub_args map fst snd].
  rewrite unary_post_path_substitution, subst_into_pull, !subst_pull_part, cone_to_center_substitution.
  rewrite projected_beta_substitution.
  rewrite !subst_thenm, !subst_into_pull, !subst_pull_part.
  reflexivity.
Qed.

Section Instantiation.
Context (E0 S1 X0 p0 t0 W0 e0 x0 z0 k h1 h2 h3 : tm).
Local Definition P0 := pull_sg E0 S1 X0 p0 t0.
Local Definition args0 := [z0; x0; e0; W0].
Local Definition T0 := mor_ctx P0 args0 (gens P0) (one_mor Last (entries P0) args0).
Local Definition values := [z0; x0; e0; W0; t0; p0; X0; S1; E0].
Local Definition h := [h3; h2; h1; k].

Definition pullback_cone_base_projection_naturality :=
  (sub (up_sub 4 (at_ values)) generic_comparison)[! h].

Local Lemma actual_type_shape :
  (sub_ty (up_sub 4 (at_ values)) (actual_motive[^ actual_args]))[^ h] =
  pullback_cone_base_projection_naturality_type E0 S1 X0 p0 t0 W0 e0 x0 z0 k h1 h2 h3.
Proof.
  rewrite generic_type_shape, comparison_type_substitution.
  rewrite !SourceSubstitution.sub_wk_ambient.
  rewrite comparison_type_substitution.
  change values with [z0; x0; e0; W0; t0; p0; X0; S1; E0].
  change h with [h3; h2; h1; k].
  repeat rewrite SourceSubstitution.subst_args_cancel_wk.
  reflexivity.
Qed.

Theorem pullback_cone_base_projection_naturality_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma E0 star) -> derivable Sigma (j_tm Gamma S1 star) -> derivable Sigma (j_tm Gamma X0 star) ->
  derivable Sigma (j_tm Gamma p0 (mapT E0 X0)) -> derivable Sigma (j_tm Gamma t0 (mapT S1 X0)) ->
  derivable Sigma (j_tm Gamma W0 star) -> derivable Sigma (j_tm Gamma e0 (mapT W0 E0)) -> derivable Sigma (j_tm Gamma x0 (mapT W0 S1)) ->
  derivable Sigma (j_tm Gamma z0 (eqm W0 X0 (thenm W0 E0 X0 e0 p0) (thenm W0 S1 X0 x0 t0))) ->
  derivable Sigma (j_args Gamma h T0) ->
  derivable Sigma (j_tm Gamma pullback_cone_base_projection_naturality
    (pullback_cone_base_projection_naturality_type E0 S1 X0 p0 t0 W0 e0 x0 z0 k h1 h2 h3)).
Proof.
  intros registry E_type S_type X_type p_type t_type W_type e_type x_type z_type h_type.
  assert (template : derivable Sigma (j_tm frame generic_comparison (actual_motive[^ actual_args]))).
  { change Sigma with ([] ++ Sigma). apply derivable_registry_extension. exact generic_comparison_typed. }
  assert (substitution : derivable Sigma (j_sub Gamma values (tel_ctx parameters))).
  { apply substitution_iff. split.
    - change Sigma with ([] ++ Sigma). apply derivable_registry_extension.
      apply (run_sound [] 76 [] _ empty_context). vm_compute. reflexivity.
    - repeat (apply arguments_ext_iff; split; [|assumption]).
      apply arguments_empty_iff. exact (term_context _ _ _ _ E_type). }
  assert (contraction : telescope_contracts Sigma (tel_ctx parameters) (eLift P args) T data_point).
  { destruct generic_contraction as [K row premises].
    apply (telescope_contraction Sigma (tel_ctx parameters) (eLift P args) K); [exact row|].
    eapply Forall_impl; [|exact premises]. intros J derives.
    change Sigma with ([] ++ Sigma). now apply derivable_registry_extension. }
  pose proof (substitute_complete_telescope Sigma registry _ _ _ _ _ _ substitution contraction) as instance.
  change (sub_tel (at_ values) (eLift P args)) with (eLift (sub_sg (at_ values) P) (sub_args (at_ values) args)) in instance.
  unfold P in instance. rewrite subst_pull_sg in instance.
  change (eLift (pull_sg E0 S1 X0 p0 t0) args0) with (eLift P0 args0) in instance.
  pose proof (AmbientLiftFormation.lift_contraction_inputs Sigma Gamma Last (entries P0) args0 _ _ instance)
    as (_ & _ & telescope_shape & _).
  change (sub_ctx (at_ values) T = T0) in telescope_shape.
  pose proof (derivable_substitution_aligned Sigma registry _ template (tel_ctx parameters) Gamma T (at_ values)
    eq_refl (complete_substitution_action Sigma _ _ _ substitution)) as comparison.
  change (derivable Sigma (j_tm (sub_ctx (at_ values) T ++ Gamma)
    (sub (up_sub 4 (at_ values)) generic_comparison) (sub_ty (up_sub 4 (at_ values)) (actual_motive[^ actual_args])))) in comparison.
  rewrite telescope_shape in comparison.
  pose proof (substitute_relative_term Sigma Gamma T0 h _ _ registry h_type comparison) as result.
  rewrite actual_type_shape in result. exact result.
Qed.
End Instantiation.
