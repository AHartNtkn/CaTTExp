(* Contract a lax-comma morphism along its supplied cone. *)
From Stdlib Require Import Lia.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ContractionReflexivity ContractionReflexivityTyping EqualityTelescopeFormation JudgmentPresentations LaxCommaCellComponent LiftCarrierFormation
  MorphismPrefixFormation MorphismTelescopeFormation ProductProjectionTyping Presupposition RecordedSignatureFormation RecordedSignatureSyntax
  RenamingSound ResidualFormation SourceSubstitution SubstitutionJudgment TermFormation TypedRenaming UnaryArrowTransport
  UnaryMapEquations FibrationCommaFormation.
From CaTTExp.Derived Require Import ChiConeStructures FibrationCommaTyping.
Import ListNotations.

Local Lemma comma_operations variance side E X p :
  operation_entries (entries (comma_sg variance side E X p)).
Proof. exact (identity_chi_left_operations variance side X E p). Qed.

Section ConeComparison.
Context (variance : sign) (side : side) (E X p Y e0 x0 w0 : tm).
Local Definition J := comma_sg variance side E X p.
Local Definition U := gen J 0.
Local Definition args := [w0; x0; e0; Y].
Local Definition universal := gens J.
Local Definition ones := one_mor Last (entries J) args.
Local Definition center := lft J args 0.
Definition comma_morphism_context := mor_ctx J args universal ones.
Local Definition motive := eqT (wk_ty 4 (mapT Y U)) (wk 4 center) (var 3).
Definition chi_comma_cone_comparison h :=
  con (ordinary_motive (eLift J args)) motive (reflT (mapT Y U) center) h.

Local Lemma motive_instance h : length h = 4 -> motive[^ h] = eqm Y U center (nth 3 h (var 0)).
Proof.
  destruct h as [|h3 [|h2 [|h1 [|h0 [|extra tail]]]]]; intro width; try discriminate.
  unfold motive. rewrite ConeSubstitution.subst_eqT.
  change (eqm ((wk (length [h3; h2; h1; h0]) Y)[! [h3; h2; h1; h0]])
    ((wk (length [h3; h2; h1; h0]) U)[! [h3; h2; h1; h0]])
    ((wk (length [h3; h2; h1; h0]) center)[! [h3; h2; h1; h0]]) h0 = eqm Y U center h0).
  now rewrite !SourceSubstitution.subst_args_cancel_wk.
Qed.

Local Lemma chi_comma_cone_comparison_typed0 Sigma Gamma h :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma Y star) ->
  derivable Sigma (j_tm Gamma U star) ->
  derivable Sigma (j_tm Gamma center (mapT Y U)) ->
  last_signature_over Sigma Gamma (entries J) ->
  derivable Sigma (j_args Gamma args (sg_ctx (entries J))) ->
  derivable Sigma (j_ctx (comma_morphism_context ++ Gamma)) ->
  derivable Sigma (j_args Gamma h comma_morphism_context) ->
  derivable Sigma (j_tm Gamma (chi_comma_cone_comparison h) (eqm Y U center (nth 3 h (var 0)))).
Proof.
  intros registry W_type U_type center_type signature actual frame h_type.
  assert (width : length comma_morphism_context = 4) by (destruct variance, side; reflexivity).
  assert (map_type : derivable Sigma (j_ty Gamma (mapT Y U))).
  { apply maps_formation_iff. repeat split; try assumption.
    - exact (term_context _ _ _ _ W_type).
    - now constructor. }
  pose proof (weaken_typed_term_aligned _ _ _ _ _ registry frame W_type) as shifted_W.
  pose proof (weaken_typed_term_aligned _ _ _ _ _ registry frame U_type) as shifted_U.
  pose proof (weaken_typed_term_aligned _ _ _ _ _ registry frame center_type) as shifted_center.
  rewrite width in shifted_W, shifted_U, shifted_center.
  assert (motive_type : derivable Sigma (j_ty (comma_morphism_context ++ Gamma) motive)).
  { unfold motive. apply equality_type_formation_at_last_gap; [|exact shifted_center|].
    - apply maps_formation_iff. repeat split; try assumption. now constructor.
    - apply variable_derivable; [exact frame|].
      replace (mapT Y U) with (mapT (wk 0 Y) (wk 0 U)) by now rewrite !wk_zero.
      destruct variance, side; reflexivity. }
  assert (point_type : derivable Sigma (j_tm Gamma (reflT (mapT Y U) center) (motive[^ lifts J args 4]))).
  { rewrite motive_instance by reflexivity.
    change (derivable Sigma (j_tm Gamma (refl_at 1 (mapT Y U) center) (eqm Y U center center))).
    apply (refl_at_typed Sigma Gamma 1 (mapT Y U) center center).
    exact (equality_type_formation_at_last_gap Sigma Gamma (mapT Y U) center center map_type center_type center_type). }
  pose proof (arguments_length _ _ _ _ h_type) as h_width. rewrite width in h_width.
  rewrite <- (motive_instance h h_width).
  unfold chi_comma_cone_comparison.
  apply arguments_premises_iff in actual as (ps & computed & checked).
  assert (row : rule_tm Sigma Gamma
      (con (ordinary_motive (eLift J args)) motive (reflT (mapT Y U) center) h) =
    Some ((j_side (s_signature J) :: sg_ok Gamma J) ++ ps ++
      [j_ty (comma_morphism_context ++ Gamma) motive; j_side (s_maps motive);
       j_tm Gamma (reflT (mapT Y U) center) (motive[^ lifts J args 4]);
       j_args Gamma h comma_morphism_context], motive[^ h])).
  { cbn [rule_tm motive_tel contracts_to].
    change (subst_ok Gamma args (sg_ctx (entries J)) = Some ps) in computed.
    rewrite computed, app_assoc.
    unfold comma_morphism_context, universal, ones.
    assert (morphism_width : sg_mor J = 4) by (destruct variance, side; reflexivity).
    rewrite morphism_width. reflexivity. }
  eapply derive; [exact (r_tm _ _ _ _ _ row)|].
  apply Forall_app. split; [destruct variance, side; now apply signature_over_iff|].
  apply Forall_app. split; [exact checked|].
  constructor; [exact motive_type|].
  constructor; [eapply derive; [apply r_side; exact I|constructor]|now repeat constructor].
Qed.

Theorem chi_comma_cone_comparison_typed Sigma Gamma h :
  definitions_ok Sigma -> derivable Sigma (j_tm Gamma E star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma p (mapT E X)) -> derivable Sigma (j_tm Gamma Y star) ->
  derivable Sigma (j_tm Gamma e0 (mapT Y E)) -> derivable Sigma (j_tm Gamma x0 (mapT Y X)) ->
  derivable Sigma (j_tm Gamma w0 (arrv variance side Y X (thenm Y E X e0 p) x0)) ->
  derivable Sigma (j_args Gamma h comma_morphism_context) ->
  derivable Sigma (j_tm Gamma (chi_comma_cone_comparison h) (eqm Y U center (nth 3 h (var 0)))).
Proof.
  intros registry E_type X_type p_type Y_type e_type x_type w_type composed.
  pose proof (lax_comma_signature_formed Sigma Gamma variance side E X p registry E_type X_type p_type) as signature.
  pose proof (generated_structure_typed Sigma Gamma Last _ signature) as universal_typed.
  pose proof signature as signed.
  apply signature_over_iff in signed.
  pose proof (Forall_inv (Forall_inv_tail signed)) as formed.
  destruct (lax_comma_generators_typed Sigma Gamma variance side E X p registry E_type X_type p_type) as (U_type & _).
  destruct (fibration_comma_lift_typed Sigma Gamma variance side E X p Y e0 x0 w0
    registry E_type X_type p_type Y_type e_type x_type w_type) as (center_type & _).
  apply term_derivation_iff in center_type as (ps & row & premises).
  change (rule_tm Sigma Gamma (lft J args 0) = Some (ps, mapT Y U)) in row.
  destruct (lift_rule_inputs Sigma Gamma J args 0 _ ps row premises) as (_ & _ & _ & actual).
  assert (center_typed : derivable Sigma (j_tm Gamma center (mapT Y U))).
  { apply term_derivation_iff. exists ps. exact (conj row premises). }
  destruct (operation_morphism_context_and_identity Sigma registry _ (comma_operations variance side E X p)) as [context _].
  change (derivable Sigma (j_args Gamma universal (sg_ctx (entries J)))) in universal_typed.
  pose proof (context Gamma Last args universal formed actual universal_typed) as frame.
  exact (chi_comma_cone_comparison_typed0 Sigma Gamma h registry Y_type U_type center_typed signature actual frame composed).
Qed.

Theorem chi_comma_morphism_arguments_typed Sigma Gamma k h j m :
  definitions_ok Sigma -> derivable Sigma (j_tm Gamma E star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma p (mapT E X)) -> derivable Sigma (j_tm Gamma k (mapT Y U)) ->
  derivable Sigma (j_tm Gamma h (lax_comma_first_morphism_type variance side E X p Y e0 x0 w0 k)) ->
  derivable Sigma (j_tm Gamma j (lax_comma_second_morphism_type variance side E X p Y e0 x0 w0 k h)) ->
  derivable Sigma (j_tm Gamma m (lax_comma_directed_morphism_type variance side E X p Y e0 x0 w0 k h j)) ->
  derivable Sigma (j_args Gamma [m; j; h; k] comma_morphism_context).
Proof.
  intros registry E_type X_type p_type k_type h_type j_type m_type.
  pose proof (lax_comma_signature_formed Sigma Gamma variance side E X p registry E_type X_type p_type) as signature.
  apply signature_over_iff in signature.
  pose proof (Forall_inv (Forall_inv_tail signature)) as formed.
  destruct (operation_signature_scopes Sigma Gamma Last _ registry (comma_operations variance side E X p) formed) as (placed & scope & display).
  assert (instantiate : forall i ps, i < 4 -> length ps = i ->
    (numbered_morphism_type J args universal ones i)[^ ps] = mor_ty Last (entries J) i args universal ps ones).
  { intros i ps bound size. unfold numbered_morphism_type.
    change (dir_of J) with Last. change J with (Sg Last (entries J)) at 1.
    apply (instantiate_indexed_morphism_type (length Gamma)); try assumption;
      try (change (i < 4); exact bound); try reflexivity. }
  assert (fields : derivable Sigma (j_args Gamma [m; j; h; k] comma_morphism_context)).
  { change (derivable Sigma (j_args Gamma [m; j; h; k] (morphism_prefix J args universal ones 4))).
    repeat rewrite morphism_prefix_extend.
    change (morphism_prefix J args universal ones 0) with ([] : list ty).
    apply arguments_ext_iff. split.
    2: { rewrite instantiate by (cbn [length]; lia).
         exact (eq_rect _ (fun A => derivable Sigma (j_tm Gamma m A)) m_type _
           (eq_sym (lax_comma_directed_morphism_shape variance side E X p Y e0 x0 w0 k h j))). }
    apply arguments_ext_iff. split.
    2: { rewrite instantiate by (cbn [length]; lia).
         exact (eq_rect _ (fun A => derivable Sigma (j_tm Gamma j A)) j_type _
           (eq_sym (lax_comma_second_morphism_shape variance side E X p Y e0 x0 w0 k h))). }
    apply arguments_ext_iff. split.
    2: { rewrite instantiate by (cbn [length]; lia).
         exact (eq_rect _ (fun A => derivable Sigma (j_tm Gamma h A)) h_type _
           (eq_sym (lax_comma_first_morphism_shape variance side E X p Y e0 x0 w0 k))). }
    apply arguments_ext_iff. split; [|rewrite instantiate by (cbn [length]; lia); exact k_type].
    apply arguments_empty_iff. exact (term_context _ _ _ _ k_type). }
  exact fields.
Qed.
End ConeComparison.

Section Endomorphism.
Context (variance : sign) (side : side) (E X p : tm).
Local Definition J_endo := comma_sg variance side E X p.
Local Definition W := gen J_endo 0.
Local Abbreviation e := (gen J_endo 1).
Local Abbreviation x := (gen J_endo 2).
Local Abbreviation w := (gen J_endo 3).
Local Definition universal_endo := gens J_endo.
Local Definition ones_endo := one_mor Last (entries J_endo) universal_endo.
Local Definition center_endo := lft J_endo universal_endo 0.
Definition comma_endomorphism_context := comma_morphism_context variance side E X p W e x w.
Definition chi_comma_endomorphism_return h :=
  let center_path := chi_comma_cone_comparison variance side E X p W e x w in
  unary_map_span W W center_endo (nth 3 h (var 0)) (id_ob W) (center_path h) (center_path ones_endo).

Theorem chi_comma_endomorphism_return_typed Sigma Gamma h :
  definitions_ok Sigma -> derivable Sigma (j_tm Gamma E star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma p (mapT E X)) ->
  derivable Sigma (j_tm Gamma (nth 3 h (var 0)) (mapT W W)) ->
  derivable Sigma (j_args Gamma h comma_endomorphism_context) ->
  derivable Sigma (j_tm Gamma (chi_comma_endomorphism_return h) (eqm W W (nth 3 h (var 0)) (id_ob W))).
Proof.
  intros registry E_type X_type p_type carrier_type arguments.
  pose proof (lax_comma_signature_formed Sigma Gamma variance side E X p registry E_type X_type p_type) as signature.
  pose proof (generated_structure_typed Sigma Gamma Last _ signature) as actual.
  pose proof signature as signed.
  apply signature_over_iff in signed.
  pose proof (Forall_inv (Forall_inv_tail signed)) as formed.
  destruct (operation_morphism_context_and_identity Sigma registry _ (comma_operations variance side E X p)) as [context identity].
  change (derivable Sigma (j_args Gamma universal_endo (sg_ctx (entries J_endo)))) in actual.
  pose proof (context Gamma Last universal_endo universal_endo formed actual actual) as frame.
  pose proof (identity Gamma Last universal_endo formed actual) as identity_args.
  destruct (lax_comma_generators_typed Sigma Gamma variance side E X p registry E_type X_type p_type)
    as (W_type & first_type & second_type & arrow_type).
  destruct (fibration_comma_lift_typed Sigma Gamma variance side E X p W (gen J_endo 1) (gen J_endo 2) (gen J_endo 3)
    registry E_type X_type p_type W_type first_type second_type arrow_type) as (center_type & _).
  pose proof (chi_comma_cone_comparison_typed0 variance side E X p W e x w Sigma Gamma h registry W_type W_type center_type signature actual frame arguments) as from_center.
  pose proof (chi_comma_cone_comparison_typed0 variance side E X p W e x w Sigma Gamma ones_endo registry W_type W_type center_type signature actual frame identity_args) as center_identity.
  pose proof (object_identity_typed Sigma Gamma W W_type) as identity_type.
  unfold chi_comma_endomorphism_return.
  exact (unary_map_span_typed Sigma Gamma W W center_endo (nth 3 h (var 0)) (id_ob W) _ _
    registry W_type W_type center_type carrier_type identity_type from_center center_identity).
Qed.

Theorem chi_comma_endomorphism_from_components_typed Sigma Gamma k h j m :
  definitions_ok Sigma -> derivable Sigma (j_tm Gamma E star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma p (mapT E X)) -> derivable Sigma (j_tm Gamma k (mapT W W)) ->
  derivable Sigma (j_tm Gamma h (lax_comma_first_morphism_type variance side E X p W e x w k)) ->
  derivable Sigma (j_tm Gamma j (lax_comma_second_morphism_type variance side E X p W e x w k h)) ->
  derivable Sigma (j_tm Gamma m (lax_comma_directed_morphism_type variance side E X p W e x w k h j)) ->
  derivable Sigma (j_tm Gamma (chi_comma_endomorphism_return [m; j; h; k]) (eqm W W k (id_ob W))).
Proof.
  intros registry E_type X_type p_type k_type h_type j_type m_type.
  apply chi_comma_endomorphism_return_typed; try assumption.
  now apply chi_comma_morphism_arguments_typed.
Qed.
End Endomorphism.
