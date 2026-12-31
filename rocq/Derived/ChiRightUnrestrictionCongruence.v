(* Congruence of the reconstructed right carrier in its prefix comparison. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CoherenceSound ConeSubstitution ContractionReflexivityTyping FibrationSubstitution
  FibrationUnaryWhiskering MorphismTelescopeFormation NamedTermSubstitution PasteSubstitution PullbackConeBaseNaturality PullbackEndpointProjectionPasting Presupposition ProductProjectionTyping
  RecordedSignatureSyntax RenamingSound ResidualFormation ResultTypeFormation SelfPullDataSubstitution SignaturePlacedContextSubstitution
  SourceSubstitution Substitution SubstitutionJudgment TermFormation TypedRenaming UnaryArrowTransport UnaryMapEquations UnaryWhiskeringEquations.
From CaTTExp.Derived Require Import ChiConeStructures ChiForwardNaturality ChiRestrictionEquation ChiRestrictionTermSubstitution
  ChiRightConeTopChange ChiRightPrefixReturn ChiRightRestrictionPoint ChiRightReturnFields ChiRightUnrestriction EqualityMapCongruence.
Import ListNotations.

Local Lemma wk_ty_as_sub n A : wk_ty n A = sub_ty (shift_variables n) A.
Proof. apply ren_ty_as_sub. Qed.

Section Prefix.
Context (variance : sign) (side : side) (W E X p T u u' ell V h t s coordinate z m k r : tm).
Local Abbreviation H := (restricted_chi_right variance side E X p T u u' ell V h).
Local Abbreviation R := (Rsg variance side E X p T u u' ell).
Local Abbreviation A := (ChiRightUnrestriction.prefix_type variance side W V T E t h u u' ell s coordinate).
Local Abbreviation body_at := (right_unrestriction_at_prefix variance side W E X p T u u' ell V h t s coordinate z m k r).
Local Abbreviation w := (wk 1).
Local Definition body :=
  right_unrestriction_at_prefix variance side (w W) (w E) (w X) (w p) (w T) (w u) (w u') (w ell)
    (w V) (w h) (w t) (w s) (w coordinate) (w z) (w m) (w k) (w r) (var 0).

Definition right_unrestriction_prefix_comparison x y path :=
  map_path_congruence true (gap_at side) W (gen H 0) A body x y path.

Local Lemma body_instance x : body[! [x]] = body_at x.
Proof.
  unfold body. rewrite unrestriction_at_prefix_substitution.
  change 1 with (length [x]) at 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15 16 17.
  now rewrite !SourceSubstitution.subst_args_cancel_wk.
Qed.

Local Lemma weakened_right_context :
  sub_ctx (shift_variables 1) (sg_ctx (entries R)) =
  sg_ctx (entries (Rsg variance side (w E) (w X) (w p) (w T) (w u) (w u') (w ell))).
Proof.
  destruct (RecordedSignatureSyntax.operation_entry_properties [] (entries R)
    (right_cone_operations variance side E X p T u u' ell)) as (_ & _ & _ & placed).
  pose proof (placed_signature_context_action (shift_variables 1) Last AnySignature [] [] None
    (entries R) placed [] (entries R) eq_refl) as context_eq.
  assert (eta : Sg Last (entries R) = R) by (rewrite right_cone_shape; reflexivity).
  rewrite eta, rsg_substitution in context_eq.
  unfold shift_variables in context_eq. rewrite <- !wk_as_sub in context_eq.
  symmetry. exact context_eq.
Qed.

Local Lemma prefix_cell x y : eqT A x y = cell Eq (gap_at side) A x y.
Proof. destruct variance, side; reflexivity. Qed.

Theorem right_unrestriction_prefix_comparison_typed Sigma Gamma x y path :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma E star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma p (mapT E X)) -> derivable Sigma (j_tm Gamma T star) ->
  derivable Sigma (j_tm Gamma u (mapT T E)) -> derivable Sigma (j_tm Gamma u' (mapT T E)) ->
  derivable Sigma (j_tm Gamma ell (arrv variance side T E u u')) ->
  derivable Sigma (j_tm Gamma V star) -> derivable Sigma (j_tm Gamma h (mapT V T)) ->
  derivable Sigma (j_tm Gamma t (mapT W V)) ->
  derivable Sigma (j_tm Gamma coordinate (eqm W T (thenm W V T t h) s)) ->
  derivable Sigma (j_args Gamma [r; k; m; z; s; W] (sg_ctx (entries R))) ->
  derivable Sigma (j_tm Gamma path (eqT A x y)) ->
  derivable Sigma (j_tm Gamma (right_unrestriction_prefix_comparison x y path)
    (eqm W (gen H 0) (body_at x) (body_at y))).
Proof.
  intros registry E_type X_type p_type T_type u_type u'_type ell_type V_type h_type t_type coordinate_type fields compared.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry compared)) as formed.
  rewrite prefix_cell in formed.
  destruct (reflexivity_cell_premises _ _ Eq _ _ _ _ formed) as (A_type & x_type & y_type & gap).
  pose proof (right_unrestriction_at_prefix_typed variance side W E X p T u u' ell V h t s coordinate z m k r
    Sigma Gamma x registry E_type X_type p_type T_type u_type u'_type ell_type V_type h_type t_type coordinate_type
    fields x_type) as carrier.
  destruct (Logic.proj1 (maps_formation_iff Sigma Gamma [W] (gen H 0))
    (Logic.proj2 (term_presupposition _ _ _ _ registry carrier))) as (_ & H_type & W_sources).
  pose proof (Forall_inv W_sources) as W_type.
  pose proof (reflexivity_context_extend Sigma Gamma A A_type) as frame.
  pose proof (fun value A typed => weaken_typed_term_aligned Sigma Gamma [ChiRightUnrestriction.prefix_type
    variance side W V T E t h u u' ell s coordinate] value A registry frame typed) as weaken.
  cbn [length] in weaken.
  pose proof (weaken_relative_arguments Sigma Gamma [A] _ _ registry frame fields) as body_fields.
  cbn [app map length] in body_fields. rewrite weakened_right_context in body_fields.
  assert (prefix_variable : derivable Sigma (j_tm (A :: Gamma) (var 0) (wk_ty 1 A))).
  { apply variable_derivable; [exact frame|reflexivity]. }
  rewrite wk_ty_as_sub, ChiRightUnrestriction.prefix_type_substitution in prefix_variable.
  unfold shift_variables in prefix_variable. rewrite <- !wk_as_sub in prefix_variable.
  pose proof (weaken coordinate _ coordinate_type) as coord_w.
  pose proof (weaken ell _ ell_type) as ell_w.
  rewrite wk_ty_as_sub, subst_eqm, subst_thenm in coord_w.
  rewrite wk_ty_as_sub, FibrationUnaryWhiskering.whisker_type_substitution in ell_w.
  unfold shift_variables in coord_w, ell_w. rewrite <- !wk_as_sub in coord_w, ell_w.
  rewrite <- (wk_as_sub 1 h), <- (wk_as_sub 1 s) in coord_w.
  pose proof (right_unrestriction_at_prefix_typed variance side (w W) (w E) (w X) (w p) (w T) (w u) (w u')
    (w ell) (w V) (w h) (w t) (w s) (w coordinate) (w z) (w m) (w k) (w r) Sigma (A :: Gamma) (var 0)
    registry (weaken _ _ E_type) (weaken _ _ X_type) (weaken _ _ p_type) (weaken _ _ T_type)
    (weaken _ _ u_type) (weaken _ _ u'_type) ell_w (weaken _ _ V_type) (weaken _ _ h_type) (weaken _ _ t_type)
    coord_w body_fields prefix_variable) as carrier_body.
  assert (weakened_carrier : w (gen H 0) =
    gen (restricted_chi_right variance side (w E) (w X) (w p) (w T) (w u) (w u') (w ell) (w V) (w h)) 0).
  { rewrite (wk_as_sub 1 (gen H 0)).
    change (gen (sub_sg (shift_variables 1) H) 0 =
      gen (restricted_chi_right variance side (w E) (w X) (w p) (w T) (w u) (w u') (w ell) (w V) (w h)) 0).
    unfold restricted_chi_right, ChiRestrictionEquation.restrict, ChiRestrictionEquation.arrow.
    rewrite rsg_substitution, !subst_thenm, UnaryWhiskeringEquations.pre_lift_cell_substitution.
    unfold shift_variables. now rewrite <- !wk_as_sub. }
  assert (body_type : derivable Sigma (j_tm (A :: Gamma) body (wk_ty 1 (mapT W (gen H 0))))).
  { rewrite wk_ty_as_sub, SelfPullSubstitution.subst_mapT.
    unfold shift_variables. rewrite <- (wk_as_sub 1 W), <- (wk_as_sub 1 (gen H 0)), weakened_carrier.
    exact carrier_body. }
  rewrite prefix_cell in compared.
  pose proof (map_path_congruence_typed Sigma Gamma true (gap_at side) W (gen H 0) A body x y path
    registry W_type H_type A_type gap body_type x_type y_type compared) as result.
  now rewrite !body_instance in result.
Qed.
End Prefix.

Local Lemma prefix_readout_substitution f variance side W V T E t h u u' ell s c :
  sub f (ChiRightUnrestriction.prefix_readout variance side W V T E t h u u' ell s c) =
  ChiRightUnrestriction.prefix_readout variance side (sub f W) (sub f V) (sub f T) (sub f E)
    (sub f t) (sub f h) (sub f u) (sub f u') (sub f ell) (sub f s) (sub f c).
Proof. reflexivity. Qed.

Local Lemma right_prefix_return_substitution f variance side W V T E t h u u' ell :
  sub_ty f (right_prefix_return_type variance side W V T E t h u u' ell) =
  right_prefix_return_type variance side (sub f W) (sub f V) (sub f T) (sub f E)
    (sub f t) (sub f h) (sub f u) (sub f u') (sub f ell).
Proof.
  unfold right_prefix_return_type, moved_prefix_equality, inverse_right_prefix.
  rewrite !subst_eqT, FibrationUnaryWhiskering.whisker_type_substitution, move_arrow_substitution,
    prefix_readout_substitution, ChiRightReturnFields.inverse_readout_substitution.
  unfold ChiRightUnrestriction.original_prefix, ChiRightUnrestriction.restricted_prefix,
    ChiRightUnrestriction.restricted_arrow, ChiRightUnrestriction.restricted,
    ChiRestrictionEquation.chi_precompose_comparison, ChiRightReturnFields.source_loop.
  rewrite !UnaryWhiskeringEquations.pre_lift_cell_substitution, !subst_gencoh. cbn [sub_args map].
  unfold ChiRightPrefixReturn.source, ChiRightPrefixReturn.target, ChiRightPrefixReturn.assoc, ChiRightPrefixReturn.back,
    ChiRightReturnFields.back, ChiRightReturnFields.flat, ChiRightPrefixReturn.s.
  unfold CylinderEvaluationPostcomposition.cylinder_endpoint_chain, PullbackEndpointProjectionPasting.post_path.
  rewrite !subst_glue, !subst_mH. cbn [sub_args map].
  rewrite !UnaryArrowTransport.reverse_map_equality_substitution, !PullbackConeBaseNaturality.unary_post_path_substitution,
    !subst_assoc3, !subst_reflT, !SelfPullSubstitution.subst_mapT, !subst_thenm.
  reflexivity.
Qed.

Theorem right_prefix_return_typed Sigma Gamma variance side W V T E t h u u' ell :
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma V star) ->
  derivable Sigma (j_tm Gamma T star) -> derivable Sigma (j_tm Gamma E star) ->
  derivable Sigma (j_tm Gamma t (mapT W V)) -> derivable Sigma (j_tm Gamma h (mapT V T)) ->
  derivable Sigma (j_tm Gamma u (mapT T E)) -> derivable Sigma (j_tm Gamma u' (mapT T E)) ->
  derivable Sigma (j_tm Gamma ell (arrv variance side T E u u')) ->
  derivable Sigma (j_tm Gamma (right_prefix_return variance side W V T E t h u u' ell)
    (right_prefix_return_type variance side W V T E t h u u' ell)).
Proof.
  intros W_type V_type T_type E_type t_type h_type u_type u'_type ell_type.
  set (D := tel_ctx (ChiRightPrefixReturn.parameters variance side)).
  set (C := right_prefix_return_type variance side (var 8) (var 7) (var 6) (var 5) (var 4) (var 3) (var 2) (var 1) (var 0)).
  set (args := [ell; u'; u; h; t; E; T; V; W]).
  assert (instance : C[^ args] = right_prefix_return_type variance side W V T E t h u u' ell).
  { unfold C. rewrite right_prefix_return_substitution. reflexivity. }
  rewrite <- instance.
  change (derivable Sigma (j_tm Gamma (coh D C args) (C[^ args]))).
  pose proof (derivable_registry_extension [] Sigma _ (ChiRightPrefixReturn.prefix_result_formed variance side)) as formed.
  apply reflexivity_apply_coherence; [exact formed| |].
  - apply (coherent_b_sound 100). destruct variance, side; vm_compute; reflexivity.
  - apply substitution_iff. split; [exact (type_context _ _ _ formed)|].
    destruct variance, side; repeat (apply arguments_ext_iff; split; [|assumption]);
      apply arguments_empty_iff; exact (term_context _ _ _ _ W_type).
Qed.

Section RestrictedGenerators.
Context (variance : sign) (side : side) (E X p T u u' ell V h : tm).
Local Abbreviation H := (restricted_chi_right variance side E X p T u u' ell V h).
Local Abbreviation W := (gen H 0).
Local Abbreviation t := (gen H 1).
Local Abbreviation z := (gen H 2).
Local Definition s := thenm W V T t h.
Local Definition coordinate := reflT (mapT W T) s.
Local Abbreviation m := (ChiRightUnrestriction.original_m variance side E X p T u u' ell V h).
Local Abbreviation k := (ChiRightUnrestriction.original_k variance side E X p T u u' ell V h).
Local Abbreviation r := (ChiRightUnrestriction.original_r variance side E X p T u u' ell V h).
Local Definition canonical := ChiRightUnrestriction.prefix_readout variance side W V T E t h u u' ell s coordinate.
Local Definition inverse := inverse_right_prefix variance side W V T E t h u u' ell.
Definition right_restriction_return_with_inverse_prefix :=
  right_unrestriction_at_prefix variance side W E X p T u u' ell V h t s coordinate z m k r inverse.
Definition right_restriction_prefix_comparison :=
  right_unrestriction_prefix_comparison variance side W E X p T u u' ell V h t s coordinate z m k r canonical inverse
    (right_prefix_return variance side W V T E t h u u' ell).

Theorem right_restriction_prefix_comparison_typed Sigma Gamma :
  definitions_ok Sigma -> derivable Sigma (j_tm Gamma E star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma p (mapT E X)) -> derivable Sigma (j_tm Gamma T star) ->
  derivable Sigma (j_tm Gamma u (mapT T E)) -> derivable Sigma (j_tm Gamma u' (mapT T E)) ->
  derivable Sigma (j_tm Gamma ell (arrv variance side T E u u')) ->
  derivable Sigma (j_tm Gamma V star) -> derivable Sigma (j_tm Gamma h (mapT V T)) ->
  derivable Sigma (j_tm Gamma right_restriction_prefix_comparison
    (eqm W W (right_restriction_return variance side E X p T u u' ell V h) right_restriction_return_with_inverse_prefix)).
Proof.
  intros registry E_type X_type p_type T_type u_type u'_type ell_type V_type h_type.
  pose proof (ChiRightUnrestriction.right_restriction_generators_typed variance side E X p T u u' ell V h
    Sigma Gamma registry E_type X_type p_type T_type u_type u'_type ell_type V_type h_type) as fields.
  destruct (read_right_cone Sigma Gamma variance side E X p V (thenm V T E h u) (thenm V T E h u') _
    W t z (gen H 3) (gen H 4) (gen H 5) fields) as (left & _).
  destruct (read_left_cone Sigma Gamma variance side E V (thenm V T E h u) W t z (gen H 3) left)
    as (W_type & t_type & _).
  pose proof (thenm_typed Sigma Gamma W V T t h W_type V_type T_type t_type h_type) as s_type.
  pose proof (UnaryMapEquations.unary_map_refl_typed Sigma Gamma W T s W_type T_type s_type) as coordinate_type.
  pose proof (chi_right_restriction_point_typed Sigma Gamma variance side E X p T u u' ell V h W t z
    (gen H 3) (gen H 4) (gen H 5) registry E_type X_type p_type T_type u_type u'_type ell_type V_type h_type fields) as original.
  change (derivable Sigma (j_args Gamma [r; k; m; z; s; W] (sg_ctx (entries (Rsg variance side E X p T u u' ell)))))
    in original.
  pose proof (right_prefix_return_typed Sigma Gamma variance side W V T E t h u u' ell
    W_type V_type T_type E_type t_type h_type u_type u'_type ell_type) as compared.
  unfold right_restriction_prefix_comparison, right_restriction_return_with_inverse_prefix,
    right_restriction_return, right_unrestriction_at_cone, ChiRightUnrestriction.canonical_prefix.
  exact (right_unrestriction_prefix_comparison_typed variance side W E X p T u u' ell V h t s coordinate z m k r
    Sigma Gamma canonical inverse _ registry E_type X_type p_type T_type u_type u'_type ell_type V_type h_type
    t_type coordinate_type original compared).
Qed.
End RestrictedGenerators.
