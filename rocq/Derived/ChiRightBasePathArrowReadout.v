(* Identify the directed-base carrier path with the arrow-only cone change. *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import DirectedArrowEquality CompleteSubstitution ConeSubstitution FibrationSubstitution PasteSubstitution RenamingSubstitution
  Presupposition ProductProjectionTyping RenamingSound RenamingSyntax ResidualFormation ResultTypeFormation
  SignatureProjectionTyping SourceSubstitution SubstitutionJudgment TermFormation TypedRenaming UnaryMapEquations.
From CaTTExp.Derived Require Import ChiConeStructures ChiLeftChangeComputation ChiRightBaseArrowChangeProjection
  ChiRightBaseArrowPath ChiRightBaseCoordinate ChiRightBasePathCoordinates ChiRightBaseProjectionSubstitution
  ChiRightConeLiftEquality ChiRightFrameSupport ChiSourceChange EqualityMapCongruence FibrationCommaTyping
  MapPathFrameComparison RelativeMapVaryingProjection.
Import ListNotations.
Local Abbreviation v := var.
Module Path := ChiRightBaseArrowChangeProjection.
Module Context := ChiRightConeLiftEquality.
Section Template.
Context (variance : sign) (side : side).
Local Abbreviation Γ := (Context.change_context variance side).
Local Abbreviation E := (v 16).
Local Abbreviation X := (v 15).
Local Abbreviation p := (v 14).
Local Abbreviation T := (v 13).
Local Abbreviation u := (v 12).
Local Abbreviation a := (v 11).
Local Abbreviation ell := (v 10).
Local Abbreviation W := (v 9).
Local Abbreviation h := (v 8).
Local Abbreviation z := (v 7).
Local Abbreviation m := (v 6).
Local Abbreviation k := (v 5).
Local Abbreviation r := (v 4).
Local Abbreviation k' := (v 1).
Local Abbreviation kp := (v 0).
Local Abbreviation K := (right_cone_base_type variance side E X p T a W h z).

Local Definition endpoint := thenm T E X a p.
Local Definition end0 := thenm W E X z p.
Local Definition L := Lsg variance side T X endpoint.
Local Definition B := gen L 0.
Local Definition source := Path.source_base variance side.
Local Definition target := Path.base_frame variance side.
Local Definition old_arrow := right_base_arrow variance side E X p T a W h z k.
Local Definition arrow_identity := right_base_arrow_path variance side W E X T p a h z k k (reflT K k).
Local Definition centre_compare :=
  chi_left_change_identity_compare variance side X T endpoint W h end0 old_arrow arrow_identity
    (right_base_arrow_path_identity variance side W E X T p a h z k).
Local Definition given :=
  let w := wk 2 in
  chi_left_change variance side (w X) (w T) (thenm (w T) (w E) (w X) (w a) (w p)) (w W) (w h)
    (thenm (w W) (w E) (w X) (w z) (w p))
    (right_base_arrow variance side (w E) (w X) (w p) (w T) (w a) (w W) (w h) (w z) (w k))
    (right_base_arrow variance side (w E) (w X) (w p) (w T) (w a) (w W) (w h) (w z) (v 1))
    (right_base_arrow_path variance side (w W) (w E) (w X) (w T) (w p) (w a) (w h) (w z) (w k) (v 1) (v 0)).
Local Definition direct y q :=
  chi_left_change variance side X T endpoint W h end0 old_arrow
    (right_base_arrow variance side E X p T a W h z y)
    (right_base_arrow_path variance side W E X T p a h z k y q).
Local Definition comparison_template :=
  map_path_frame_comparison (gap_at side) W B source K k target (Path.base_center variance side) given centre_compare k' kp.
Local Lemma given_at q y : given[! [q;y]] = direct y q.
Proof.
  unfold given, direct, endpoint, end0, old_arrow. cbv zeta.
  rewrite chi_left_change_substitution, !PasteSubstitution.subst_thenm, !ChiRightBasePathCoordinates.base_arrow_substitution,
    right_base_arrow_path_substitution.
  now rewrite !(SourceSubstitution.subst_args_cancel_wk [q;y]).
Qed.
Local Lemma comparison_template_typed :
  derivable [] (j_tm Γ comparison_template (eqq W B source (right_base_cone variance side E X p T a W h z k')
    (Path.new_base_path variance side) (direct k' kp))).
Proof.
  assert (registry : definitions_ok []) by constructor.
  pose proof (Context.change_context_typed variance side) as ctx.
  assert (E_type : derivable [] (j_tm Γ E star)) by exact (variable_derivable [] Γ 16 star ctx eq_refl).
  assert (X_type : derivable [] (j_tm Γ X star)) by exact (variable_derivable [] Γ 15 star ctx eq_refl).
  assert (T_type : derivable [] (j_tm Γ T star)) by exact (variable_derivable [] Γ 13 star ctx eq_refl).
  assert (p_type : derivable [] (j_tm Γ p (mapT E X)))
    by exact (variable_derivable [] Γ 14 (mapT (v 1) (v 0)) ctx eq_refl).
  assert (a_type : derivable [] (j_tm Γ a (mapT T E)))
    by exact (variable_derivable [] Γ 11 (mapT (v 1) (v 4)) ctx eq_refl).
  pose proof (thenm_typed _ _ _ _ _ _ _ T_type E_type X_type a_type p_type) as chosen.
  pose proof (lax_comma_generators_typed [] Γ variance side T X endpoint registry T_type X_type chosen) as [B_type _].
  pose proof (Path.k_projection_typed variance side) as path.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry path)) as path_formed.
  apply typed_cell_endpoints in path_formed as [_ rhs].
  unfold CylinderEvaluationPostcomposition.cylinder_endpoint_chain, glue in rhs.
  apply SignatureProjectionTyping.typed_coherence_arguments in rhs.
  cbn [rev app map] in rhs.
  apply arguments_ext_iff in rhs as [_ base_action_t].
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry base_action_t)) as base_action_type.
  apply typed_cell_endpoints in base_action_type as [source_type _].
  destruct (Logic.proj1 (maps_formation_iff [] Γ [W] B)
    (Logic.proj2 (term_presupposition _ _ _ _ registry source_type))) as (_ & _ & Ws).
  pose proof (Forall_inv Ws) as W_type.
  assert (h_type : derivable [] (j_tm Γ h (mapT W T)))
    by exact (variable_derivable [] Γ 8 (mapT (v 0) (v 4)) ctx eq_refl).
  assert (z_type : derivable [] (j_tm Γ z (mapT W E)))
    by exact (variable_derivable [] Γ 7 (mapT (v 1) (v 8)) ctx eq_refl).
  destruct (Context.path_inputs variance side) as (_ & _ & K_type & k_type & _ & k'_type & _ & kp_type).
  assert (gap : side_holds (s_gap Eq (gap_at side) K)) by apply ChiRightFrameSupport.right_arrow_eq_gap.
  assert (kp_path : derivable [] (j_tm Γ kp (equality_path_type true (gap_at side) K k k')))
    by (unfold right_cone_base_type; now rewrite right_arrow_eq_path).
  assert (k_point : equality_path_point (gap_at side) K k = [reflT K k;k])
    by apply ChiRightFrameSupport.right_arrow_point.
  set (D := equality_path_frame true (gap_at side) K k).
  assert (size : length D = 2) by (destruct variance, side; reflexivity).
  pose proof (Context.k_frame_typed variance side) as formed.
  pose proof (type_context _ _ _ formed) as frame.
  change (derivable [] (j_ctx (D ++ Γ))) in frame.
  pose proof (fun a U typed => weaken_typed_term_aligned [] Γ D a U registry frame typed) as weak.
  rewrite size in weak.
  pose proof (variable_derivable [] (D ++ Γ) 1 K frame eq_refl) as var1_t.
  pose proof (variable_derivable [] (D ++ Γ) 0 (equality_path_type true (gap_at side) (wk_ty 1 K) (wk 1 k) (v 0))
    frame eq_refl) as var0_t.
  change (derivable [] (j_tm (D ++ Γ) (v 1) (wk_ty 2 K))) in var1_t.
  change (derivable [] (j_tm (D ++ Γ) (v 0)
    (cell Eq (gap_at side) (wk_ty 1 (wk_ty 1 K)) (wk 1 (wk 1 k)) (v 1)))) in var0_t.
  rewrite wk_ty_plus, wk_add in var0_t.
  change (derivable [] (j_tm (D ++ Γ) (v 0) (cell Eq (gap_at side) (wk_ty 2 K) (wk 2 k) (v 1)))) in var0_t.
  assert (K_shape : wk_ty 2 K = right_cone_base_type variance side (wk 2 E) (wk 2 X) (wk 2 p) (wk 2 T) (wk 2 a)
    (wk 2 W) (wk 2 h) (wk 2 z)).
  { unfold right_cone_base_type, wk_ty. rewrite ren_ty_as_sub, !SourceSubstitution.wk_as_sub.
    destruct variance; reflexivity. }
  pose proof (right_arrow_eq_path variance side (wk 2 W) (wk 2 X)
    (thenm (wk 2 W) (wk 2 E) (wk 2 X) (thenm (wk 2 W) (wk 2 T) (wk 2 E) (wk 2 h) (wk 2 a)) (wk 2 p))
    (thenm (wk 2 W) (wk 2 E) (wk 2 X) (wk 2 z) (wk 2 p)) true (wk 2 k) (v 1)) as gap_rewrite.
  change (cell Eq (gap_at side) (right_cone_base_type variance side (wk 2 E) (wk 2 X) (wk 2 p) (wk 2 T) (wk 2 a)
    (wk 2 W) (wk 2 h) (wk 2 z)) (wk 2 k) (v 1) =
    eqT (right_cone_base_type variance side (wk 2 E) (wk 2 X) (wk 2 p) (wk 2 T) (wk 2 a)
      (wk 2 W) (wk 2 h) (wk 2 z)) (wk 2 k) (v 1)) in gap_rewrite.
  pose proof (weak _ _ k_type) as weakened_k.
  rewrite K_shape in var1_t,var0_t,weakened_k. rewrite gap_rewrite in var0_t.
  pose proof (right_base_arrow_path_typed variance side (wk 2 W) (wk 2 E) (wk 2 X) (wk 2 T)
    (wk 2 p) (wk 2 a) (wk 2 h) (wk 2 z) [] (D ++ Γ) (wk 2 k) (v 1) (v 0) registry
    (weak _ _ W_type) (weak _ _ E_type) (weak _ _ X_type) (weak _ _ T_type) (weak _ _ p_type) (weak _ _ a_type)
    (weak _ _ h_type) (weak _ _ z_type) weakened_k var1_t var0_t) as arrow_cmp.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry arrow_cmp)) as arrow_cmp_type.
  apply typed_cell_endpoints in arrow_cmp_type as [arrow0t arrow1t].
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry arrow0t)) as arrow_type.
  assert (arrow_formed : derivable [] (j_ty (D ++ Γ) (arrv variance side (wk 2 W) (wk 2 X) (thenm (wk 2 W) (wk 2 T) (wk 2 X) (wk 2 h) (thenm (wk 2 T) (wk 2 E) (wk 2 X) (wk 2 a) (wk 2 p))) (thenm (wk 2 W) (wk 2 E) (wk 2 X) (wk 2 z) (wk 2 p))))).
  { destruct variance, side; exact arrow_type. }
  assert (viewed : forall A B m n, ty_of (last_gap (view (arrv variance side A B m n))) = arrv variance side A B m n).
  { destruct variance, side; reflexivity. }
  rewrite viewed in arrow0t, arrow1t.
  pose proof (thenm_typed _ _ _ _ _ _ _ (weak _ _ T_type) (weak _ _ E_type) (weak _ _ X_type)
    (weak _ _ a_type) (weak _ _ p_type)) as frame_endpoint.
  pose proof (thenm_typed _ _ _ _ _ _ _ (weak _ _ W_type) (weak _ _ E_type) (weak _ _ X_type)
    (weak _ _ z_type) (weak _ _ p_type)) as frame_end0.
  pose proof (chi_left_change_typed [] (D ++ Γ) variance side (wk 2 X) (wk 2 T) _ (wk 2 W) (wk 2 h) _ _ _ _
    registry (weak _ _ X_type) (weak _ _ T_type) frame_endpoint (weak _ _ W_type) (weak _ _ h_type)
    frame_end0 arrow_formed arrow0t arrow1t arrow_cmp) as given_t.
  assert (Lw : wk_sg 2 L = Lsg variance side (wk 2 T) (wk 2 X)
    (thenm (wk 2 T) (wk 2 E) (wk 2 X) (wk 2 a) (wk 2 p))).
  { unfold L,endpoint. rewrite ConeSubstitution.wk_sg_as_sub, lsg_substitution, subst_thenm.
    now rewrite <- !SourceSubstitution.wk_as_sub. }
  assert (source_wk : wk 2 source = right_base_cone variance side (wk 2 E) (wk 2 X) (wk 2 p)
    (wk 2 T) (wk 2 a) (wk 2 W) (wk 2 h) (wk 2 z) (wk 2 k)).
  { unfold source,Path.source_base. rewrite SourceSubstitution.wk_as_sub, right_base_cone_substitution.
    now rewrite <- !SourceSubstitution.wk_as_sub. }
  assert (given_formed : derivable [] (j_tm (D ++ Γ) given (eqm (wk 2 W) (wk 2 B) (wk 2 source) target))).
  { unfold B. change (wk 2 (gen L 0)) with (gen (wk_sg 2 L) 0).
    rewrite Lw, source_wk. exact given_t. }
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry given_formed)) as given_type.
  apply typed_cell_endpoints in given_type as [_ Z_type].
  pose proof (directed_arrow_refl_typed [] Γ variance side W X
    (thenm W E X (thenm W T E h a) p) end0 k registry k_type) as k_refl.
  pose proof (right_base_arrow_path_typed variance side W E X T p a h z [] Γ k k (reflT K k)
    registry W_type E_type X_type T_type p_type a_type h_type z_type k_type k_type k_refl) as identity_arrow_t.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry identity_arrow_t)) as identity_arrow_type.
  apply typed_cell_endpoints in identity_arrow_type as [old_arrow_t _].
  rewrite viewed in old_arrow_t.
  pose proof (thenm_typed _ _ _ _ _ _ _ W_type E_type X_type z_type p_type) as end0_t.
  pose proof (right_base_arrow_path_identity_typed variance side W E X T p a h z [] Γ k
    registry W_type E_type X_type T_type p_type a_type h_type z_type k_type) as identity_compare.
  pose proof (chi_left_change_identity_compare_typed variance side X T endpoint W h end0 old_arrow arrow_identity [] Γ _
    registry X_type T_type chosen W_type h_type end0_t old_arrow_t identity_arrow_t identity_compare) as centre_compare_t.
  pose proof (unary_map_refl_typed [] Γ W B source W_type B_type source_type) as centre_t.
  pose proof (map_path_frame_comparison_typed (gap_at side) W B source K k target (Path.base_center variance side)
    given [] Γ centre_compare k' kp registry K_type k_type k'_type gap kp_path W_type B_type source_type Z_type given_formed)
    as correctness.
  unfold MapPathFrameComparison.Z_point, MapPathFrameComparison.point_given, MapPathFrameComparison.pt, target in correctness.
  rewrite k_point, Path.base_frame_instance, given_at in correctness.
  specialize (correctness centre_t centre_compare_t).
  rewrite Path.base_frame_instance, given_at in correctness. exact correctness.
Qed.
End Template.

Definition right_cone_base_path_arrow_readout variance side E X p T u a ell W h z m k r m' k' mp kp :=
  (comparison_template variance side)[! [kp;k';mp;m';r;k;m;z;h;W;ell;a;u;T;p;X;E]].

Theorem right_cone_base_path_arrow_readout_typed Σ Γ variance side E X p T u a ell W h z m k r m' k' mp kp :
  let args := [kp;k';mp;m';r;k;m;z;h;W;ell;a;u;T;p;X;E] in
  let L := Lsg variance side T X (thenm T E X a p) in
  definitions_ok Σ -> derivable Σ (j_sub Γ args (Context.change_context variance side)) ->
  derivable Σ (j_tm Γ (right_cone_base_path_arrow_readout variance side E X p T u a ell W h z m k r m' k' mp kp)
    (eqq W (gen L 0) (right_base_cone variance side E X p T a W h z k)
      (right_base_cone variance side E X p T a W h z k')
      (right_cone_rebase_base_path variance side E X p T u a ell W h z m k r m' k' mp kp)
      (chi_left_change variance side X T (thenm T E X a p) W h (thenm W E X z p)
        (right_base_arrow variance side E X p T a W h z k)
        (right_base_arrow variance side E X p T a W h z k')
        (right_base_arrow_path variance side W E X T p a h z k k' kp)))).
Proof.
  intros args L0 registry input.
  pose proof (derivable_registry_extension [] Σ _ (comparison_template_typed variance side)) as template.
  pose proof (substitute_complete_term Σ registry _ _ _ _ _ input template) as specialized.
  rewrite subst_eqq in specialized.
  unfold B, source, Path.source_base, direct, endpoint, end0, old_arrow in specialized.
  change ((gen (L variance side) 0)[! args]) with (gen (sub_sg (at_ args) (L variance side)) 0) in specialized.
  unfold L in specialized.
  rewrite lsg_substitution, !right_base_cone_substitution, chi_left_change_substitution,
    !ChiRightBasePathCoordinates.base_arrow_substitution, right_base_arrow_path_substitution, !PasteSubstitution.subst_thenm in specialized.
  exact specialized.
Qed.
