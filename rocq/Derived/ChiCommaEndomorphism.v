(* Contract an endomorphism of the universal lax comma along its cone. *)
From Stdlib Require Import Lia.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ContractionReflexivity ContractionReflexivityTyping EqualityTelescopeFormation JudgmentPresentations LaxCommaCellComponent
  MorphismPrefixFormation MorphismTelescopeFormation ProductProjectionTyping Presupposition RecordedSignatureFormation RecordedSignatureSyntax
  RenamingSound ResidualFormation ResultTypeFormation SourceSubstitution SubstitutionJudgment TermFormation TypedRenaming UnaryArrowTransport
  UnaryMapEquations FibrationCommaFormation.
From CaTTExp.Derived Require Import ChiConeStructures FibrationCommaTyping.
Import ListNotations.

Section Endomorphism.
Context (variance : sign) (side : side) (E X p : tm).
Local Definition J := comma_sg variance side E X p.
Local Definition W := gen J 0.
Local Definition universal := gens J.
Local Definition ones := one_mor Last (entries J) universal.
Local Definition center := lft J universal 0.
Definition comma_endomorphism_context := mor_ctx J universal universal ones.
Local Definition motive := eqT (wk_ty 4 (mapT W W)) (wk 4 center) (var 3).
Local Definition centered h :=
  con (ordinary_motive (eLift J universal)) motive (reflT (mapT W W) center) h.
Definition chi_comma_endomorphism_return h :=
  unary_map_span W W center (nth 3 h (var 0)) (id_ob W) (centered h) (centered ones).

Local Lemma comma_operations : operation_entries (entries J).
Proof. exact (identity_chi_left_operations variance side X E p). Qed.

Local Lemma motive_instance h : length h = 4 -> motive[^ h] = eqm W W center (nth 3 h (var 0)).
Proof.
  destruct h as [|h3 [|h2 [|h1 [|h0 [|extra tail]]]]]; intro width; try discriminate.
  unfold motive. rewrite ConeSubstitution.subst_eqT.
  change (eqm ((wk (length [h3; h2; h1; h0]) W)[! [h3; h2; h1; h0]])
    ((wk (length [h3; h2; h1; h0]) W)[! [h3; h2; h1; h0]])
    ((wk (length [h3; h2; h1; h0]) center)[! [h3; h2; h1; h0]]) h0 = eqm W W center h0).
  now rewrite !SourceSubstitution.subst_args_cancel_wk.
Qed.

Local Lemma centered_typed Sigma Gamma h :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) ->
  derivable Sigma (j_tm Gamma center (mapT W W)) ->
  last_signature_over Sigma Gamma (entries J) ->
  derivable Sigma (j_args Gamma universal (sg_ctx (entries J))) ->
  derivable Sigma (j_ctx (comma_endomorphism_context ++ Gamma)) ->
  derivable Sigma (j_args Gamma h comma_endomorphism_context) ->
  derivable Sigma (j_tm Gamma (centered h) (eqm W W center (nth 3 h (var 0)))).
Proof.
  intros registry W_type center_type signature actual frame h_type.
  assert (width : length comma_endomorphism_context = 4) by (destruct variance, side; reflexivity).
  assert (map_type : derivable Sigma (j_ty Gamma (mapT W W))).
  { apply maps_formation_iff. repeat split; try assumption.
    - exact (term_context _ _ _ _ W_type).
    - now constructor. }
  pose proof (weaken_typed_term_aligned _ _ _ _ _ registry frame W_type) as shifted_W.
  pose proof (weaken_typed_term_aligned _ _ _ _ _ registry frame center_type) as shifted_center.
  rewrite width in shifted_W, shifted_center.
  assert (motive_type : derivable Sigma (j_ty (comma_endomorphism_context ++ Gamma) motive)).
  { unfold motive. apply equality_type_formation_at_last_gap; [|exact shifted_center|].
    - apply maps_formation_iff. repeat split; try assumption. now constructor.
    - apply variable_derivable; [exact frame|].
      replace (mapT W W) with (mapT (wk 0 W) (wk 0 W)) by now rewrite !wk_zero.
      destruct variance, side; reflexivity. }
  assert (point_type : derivable Sigma (j_tm Gamma (reflT (mapT W W) center) (motive[^ lifts J universal 4]))).
  { rewrite motive_instance by reflexivity.
    change (derivable Sigma (j_tm Gamma (refl_at 1 (mapT W W) center) (eqm W W center center))).
    apply (refl_at_typed Sigma Gamma 1 (mapT W W) center center).
    exact (equality_type_formation_at_last_gap Sigma Gamma (mapT W W) center center map_type center_type center_type). }
  pose proof (arguments_length _ _ _ _ h_type) as h_width. rewrite width in h_width.
  rewrite <- (motive_instance h h_width).
  unfold centered.
  apply arguments_premises_iff in actual as (ps & computed & checked).
  eapply derive.
  - apply r_tm. cbn [rule_tm motive_tel contracts_to].
    change (subst_ok Gamma universal (sg_ctx (entries J)) = Some ps) in computed.
    rewrite computed. reflexivity.
  - apply Forall_app. split.
    + change (Forall (derivable Sigma) ((j_side (s_signature J) :: sg_ok Gamma J) ++ ps)).
      apply Forall_app. split; [destruct variance, side; now apply signature_over_iff|exact checked].
    + change (Forall (derivable Sigma) [j_ty (comma_endomorphism_context ++ Gamma) motive; j_side (s_maps motive);
        j_tm Gamma (reflT (mapT W W) center) (motive[^ lifts J universal 4]); j_args Gamma h comma_endomorphism_context]).
      constructor; [exact motive_type|].
      constructor; [eapply derive; [apply r_side; exact I|constructor]|now repeat constructor].
Qed.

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
  destruct (operation_morphism_context_and_identity Sigma registry _ comma_operations) as [context identity].
  change (derivable Sigma (j_args Gamma universal (sg_ctx (entries J)))) in actual.
  pose proof (context Gamma Last universal universal formed actual actual) as frame.
  pose proof (identity Gamma Last universal formed actual) as identity_args.
  destruct (lax_comma_generators_typed Sigma Gamma variance side E X p registry E_type X_type p_type)
    as (W_type & first_type & second_type & arrow_type).
  destruct (fibration_comma_lift_typed Sigma Gamma variance side E X p W (gen J 1) (gen J 2) (gen J 3)
    registry E_type X_type p_type W_type first_type second_type arrow_type) as (center_type & _).
  pose proof (centered_typed Sigma Gamma h registry W_type center_type signature actual frame arguments) as from_center.
  pose proof (centered_typed Sigma Gamma ones registry W_type center_type signature actual frame identity_args) as center_identity.
  pose proof (object_identity_typed Sigma Gamma W W_type) as identity_type.
  unfold chi_comma_endomorphism_return.
  exact (unary_map_span_typed Sigma Gamma W W center (nth 3 h (var 0)) (id_ob W) _ _
    registry W_type W_type center_type carrier_type identity_type from_center center_identity).
Qed.
Local Abbreviation e := (gen J 1).
Local Abbreviation x := (gen J 2).
Local Abbreviation w := (gen J 3).

Theorem chi_comma_endomorphism_from_components_typed Sigma Gamma k h j m :
  definitions_ok Sigma -> derivable Sigma (j_tm Gamma E star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma p (mapT E X)) -> derivable Sigma (j_tm Gamma k (mapT W W)) ->
  derivable Sigma (j_tm Gamma h (lax_comma_first_morphism_type variance side E X p W e x w k)) ->
  derivable Sigma (j_tm Gamma j (lax_comma_second_morphism_type variance side E X p W e x w k h)) ->
  derivable Sigma (j_tm Gamma m (lax_comma_directed_morphism_type variance side E X p W e x w k h j)) ->
  derivable Sigma (j_tm Gamma (chi_comma_endomorphism_return [m; j; h; k]) (eqm W W k (id_ob W))).
Proof.
  intros registry E_type X_type p_type k_type h_type j_type m_type.
  pose proof (lax_comma_signature_formed Sigma Gamma variance side E X p registry E_type X_type p_type) as signature.
  apply signature_over_iff in signature.
  pose proof (Forall_inv (Forall_inv_tail signature)) as formed.
  destruct (operation_signature_scopes Sigma Gamma Last _ registry comma_operations formed) as (placed & scope & display).
  assert (instantiate : forall i ps, i < 4 -> length ps = i ->
    (numbered_morphism_type J universal universal ones i)[^ ps] = mor_ty Last (entries J) i universal universal ps ones).
  { intros i ps bound size. unfold numbered_morphism_type.
    change (dir_of J) with Last. change J with (Sg Last (entries J)) at 1.
    apply (instantiate_indexed_morphism_type (length Gamma)); try assumption;
      try (change (i < 4); exact bound); try reflexivity. }
  assert (fields : derivable Sigma (j_args Gamma [m; j; h; k] comma_endomorphism_context)).
  { change (derivable Sigma (j_args Gamma [m; j; h; k] (morphism_prefix J universal universal ones 4))).
    repeat rewrite morphism_prefix_extend.
    change (morphism_prefix J universal universal ones 0) with ([] : list ty).
    apply arguments_ext_iff. split.
    2: { rewrite instantiate by (cbn [length]; lia).
         exact (eq_rect _ (fun A => derivable Sigma (j_tm Gamma m A)) m_type _
           (eq_sym (lax_comma_directed_morphism_shape variance side E X p W e x w k h j))). }
    apply arguments_ext_iff. split.
    2: { rewrite instantiate by (cbn [length]; lia).
         exact (eq_rect _ (fun A => derivable Sigma (j_tm Gamma j A)) j_type _
           (eq_sym (lax_comma_second_morphism_shape variance side E X p W e x w k h))). }
    apply arguments_ext_iff. split.
    2: { rewrite instantiate by (cbn [length]; lia).
         exact (eq_rect _ (fun A => derivable Sigma (j_tm Gamma h A)) h_type _
           (eq_sym (lax_comma_first_morphism_shape variance side E X p W e x w k))). }
    apply arguments_ext_iff. split; [|rewrite instantiate by (cbn [length]; lia); exact k_type].
    apply arguments_empty_iff. exact (term_context _ _ _ _ k_type). }
  exact (chi_comma_endomorphism_return_typed Sigma Gamma [m; j; h; k] registry E_type X_type p_type k_type fields).
Qed.
End Endomorphism.
