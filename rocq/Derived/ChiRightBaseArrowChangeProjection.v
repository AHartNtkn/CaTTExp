(* Changing the right base arrow acts on the projected left cone. *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CanonicalCylinderPostcomposition CompleteSubstitution ConeSubstitution ContractionReflexivityTyping CylinderEvaluationPostcomposition
  FibrationSubstitution JudgmentPresentations MorphismTelescopeFormation PasteSubstitution Presupposition ProductProjectionTyping RenamingSound
  ResidualFormation ResultTypeFormation SourceSubstitution SubstitutionJudgment TermFormation TypedRenaming UnaryMapEquations UnaryPathAlgebra UnaryPathUnit SignatureProjectionTyping PullbackConeComparison PullbackEndpointProjectionPasting.
From CaTTExp.Derived Require Import ConstantMapPathContraction ChiConeStructures ChiRightBaseCoordinate ChiRightBaseProjectionSubstitution
  ChiRightConeLiftEquality ChiRightFrameSupport ChiRightTopBaseProjection EqualityMapCongruence
  RelativeMapPathEquations RelativeMapVaryingProjection.
Import ListNotations.
Local Abbreviation v := var.

Section FrameCoordinates.
Context (variance : sign) (side : side) (E X p T u u' a W t z : tm).
Local Abbreviation R := (Rsg variance side E X p T u u' a).
Local Definition FrameB := gen (Lsg variance side T X (thenm T E X u' p)) 0.
Local Definition frame_forget := right_base_projection variance side E X p T u u' a.
Local Definition target k := right_base_cone variance side E X p T u' W t z k.
Local Definition R_frame :=
  let w := wk 2 in Rsg variance side (w E) (w X) (w p) (w T) (w u) (w u') (w a).
Local Definition frame_lift r k m :=
  let w := wk 2 in lft R_frame [r; k; m; w z; w t; w W] 0.
Local Definition frame_beta r k m :=
  let w := wk 2 in right_base_cone_naturality variance side (w E) (w X) (w p) (w T) (w u) (w u') (w a)
    (w W) (w t) (w z) m k r.

Local Lemma signature_at_coordinate_frame : wk_sg 2 R = R_frame.
Proof.
  unfold R_frame. rewrite ConeSubstitution.wk_sg_as_sub, rsg_substitution.
  now rewrite <- !SourceSubstitution.wk_as_sub.
Qed.

Local Lemma rebase_motive_base_typed Sigma Gamma D s r k m :
  definitions_ok Sigma -> length D = 2 ->
  derivable Sigma (j_tm Gamma E star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma T star) -> derivable Sigma (j_tm Gamma p (mapT E X)) ->
  derivable Sigma (j_tm Gamma u' (mapT T E)) ->
  derivable Sigma (j_ty (D ++ Gamma) (eqm (wk 2 W) (gen R_frame 0) s (frame_lift r k m))) ->
  derivable Sigma (j_tm (D ++ Gamma) (frame_lift r k m) (mapT (wk 2 W) (wk 2 (gen R 0)))) /\
  derivable Sigma (j_tm (D ++ Gamma) (frame_beta r k m)
    (eqm (wk 2 W) (wk 2 FrameB) (thenm (wk 2 W) (wk 2 (gen R 0)) (wk 2 FrameB) (frame_lift r k m) (wk 2 frame_forget))
      (right_base_cone variance side (wk 2 E) (wk 2 X) (wk 2 p) (wk 2 T) (wk 2 u') (wk 2 W) (wk 2 t) (wk 2 z) k))).
Proof.
  intros registry size Et Xt Tt pt u't formed.
  destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ formed) as (_ & _ & target_t & _).
  pose proof (fun a C typed => weaken_typed_term_aligned Sigma Gamma D a C registry (type_context _ _ _ formed) typed) as weaken.
  rewrite size in weaken.
  pose proof (ChiRightTopBaseProjection.base_beta_from_lift_typed Sigma (D ++ Gamma) variance side
    (wk 2 E) (wk 2 X) (wk 2 p) (wk 2 T) (wk 2 u) (wk 2 u') (wk 2 a) (wk 2 W) (wk 2 t) (wk 2 z) m k r
    registry (weaken _ _ Et) (weaken _ _ Xt) (weaken _ _ Tt) (weaken _ _ pt) (weaken _ _ u't) target_t) as equation.
  change (wk 2 (gen R 0)) with (gen (wk_sg 2 R) 0).
  rewrite signature_at_coordinate_frame.
  assert (B_action : wk 2 FrameB = gen (Lsg variance side (wk 2 T) (wk 2 X)
    (thenm (wk 2 T) (wk 2 E) (wk 2 X) (wk 2 u') (wk 2 p))) 0).
  { unfold FrameB. change (wk 2 (gen ?L 0)) with (gen (wk_sg 2 L) 0).
    rewrite ConeSubstitution.wk_sg_as_sub, lsg_substitution, subst_thenm.
    now rewrite <- !SourceSubstitution.wk_as_sub. }
  assert (forget_action : wk 2 frame_forget = right_base_projection variance side (wk 2 E) (wk 2 X) (wk 2 p)
    (wk 2 T) (wk 2 u) (wk 2 u') (wk 2 a)).
  { unfold frame_forget. rewrite SourceSubstitution.wk_as_sub, right_base_projection_substitution.
    now rewrite <- !SourceSubstitution.wk_as_sub. }
  rewrite B_action, forget_action.
  exact (conj target_t equation).
Qed.

Local Lemma frame_lift_instance r k m q y :
  (frame_lift r k m)[! [q; y]] =
  lft R [r[! [q; y]]; k[! [q; y]]; m[! [q; y]]; z; t; W] 0.
Proof.
  unfold frame_lift, R_frame. cbv zeta.
  cbn [sub tr_tm]. fold sub sub_sg. rewrite rsg_substitution. cbn [sub_args map].
  now rewrite !(SourceSubstitution.subst_args_cancel_wk [q; y]).
Qed.

Local Lemma frame_beta_instance r k m q y :
  (frame_beta r k m)[! [q; y]] =
  right_base_cone_naturality variance side E X p T u u' a W t z (m[! [q; y]]) (k[! [q; y]]) (r[! [q; y]]).
Proof.
  unfold frame_beta. rewrite right_base_cone_naturality_substitution.
  now rewrite !(SourceSubstitution.subst_args_cancel_wk [q; y]).
Qed.
End FrameCoordinates.

Section Templates.
Context (variance : sign) (side : side).
Local Abbreviation Γ := (ChiRightConeLiftEquality.change_context variance side).
Local Abbreviation E := (v 16).
Local Abbreviation X := (v 15).
Local Abbreviation p := (v 14).
Local Abbreviation T := (v 13).
Local Abbreviation u := (v 12).
Local Abbreviation u' := (v 11).
Local Abbreviation a := (v 10).
Local Abbreviation W := (v 9).
Local Abbreviation t := (v 8).
Local Abbreviation z := (v 7).
Local Abbreviation m := (v 6).
Local Abbreviation k := (v 5).
Local Abbreviation r := (v 4).
Local Abbreviation m' := (v 3).
Local Abbreviation mp := (v 2).
Local Abbreviation k' := (v 1).
Local Abbreviation kp := (v 0).
Local Abbreviation M := (arrv variance side W E (thenm W T E t u) z).
Local Abbreviation K := (right_cone_base_type variance side E X p T u' W t z).
Local Abbreviation R := (Rsg variance side E X p T u u' a).
Local Definition source_coordinate :=
  right_base_cone_naturality variance side E X p T u u' a W t z m k r.
Local Definition source_lift := lft R [r; k; m; z; t; W] 0.
Local Abbreviation weakened_source := (frame_lift variance side E X p T u u' a W t z
  (wk 2 r) (wk 2 k) (wk 2 m)).
Local Lemma frame_carrier : wk 2 (gen R 0) = gen (R_frame variance side E X p T u u' a) 0.
Proof.
  change (gen (wk_sg 2 R) 0 = gen (R_frame variance side E X p T u u' a) 0).
  now rewrite signature_at_coordinate_frame.
Qed.
Local Lemma frame_source : wk 2 source_lift = weakened_source.
Proof.
  change (lft (wk_sg 2 R) [wk 2 r; wk 2 k; wk 2 m; wk 2 z; wk 2 t; wk 2 W] 0 = weakened_source).
  now rewrite signature_at_coordinate_frame.
Qed.
Local Definition k_rebased :=
  let w := wk 2 in right_cone_rebase variance side (w E) (w X) (w p) (w T) (w u) (w u') (w a)
    (w W) (w t) (w z) (w m) (w m) (w k) (v 1) (w r) (w (reflT M m)) (v 0).
Local Abbreviation k_target := (frame_lift variance side E X p T u u' a W t z k_rebased (v 1) (wk 2 m)).
Local Abbreviation k_beta := (frame_beta variance side E X p T u u' a W t z k_rebased (v 1) (wk 2 m)).
Local Definition reflexive_rebase := ChiRightConeLiftEquality.rebase_at_refl variance side E X p T u u' a W t z m k r.
Local Definition B := gen (Lsg variance side T X (thenm T E X u' p)) 0.
Local Definition forget := right_base_projection variance side E X p T u u' a.
Local Definition source_base := right_base_cone variance side E X p T u' W t z k.
Local Definition base_frame :=
  let w := wk 2 in right_base_cone variance side (w E) (w X) (w p) (w T) (w u') (w W) (w t) (w z) (v 1).
Local Definition base_center := reflT (mapT W B) source_base.
Local Definition reflexive_projection :=
  chi_right_top_base_projection variance side E X p T u u' a W t z m k r reflexive_rebase
    (ChiRightConeLiftEquality.rebase_unit variance side E X p T u u' a W t z m k r).
Local Definition at_source := thenm W (gen R 0) B source_lift forget.
Local Definition center_cmp :=
  PullbackConeComparison.square_chain W B at_source source_base
    (cylinder_endpoint_chain W B at_source
      (thenm W (gen R 0) B (lft R [reflexive_rebase;k;m;z;t;W] 0) forget) source_base
      (PullbackEndpointProjectionPasting.post_path W (gen R 0) B forget source_lift (lft R [reflexive_rebase;k;m;z;t;W] 0)
        (ChiRightConeLiftEquality.reflexive_lift variance side E X p T u u' a W t z m k r))
      (right_base_cone_naturality variance side E X p T u u' a W t z m k reflexive_rebase))
    source_coordinate (cylinder_endpoint_chain W B at_source source_base source_base source_coordinate base_center)
    reflexive_projection (unary_path_append_identity W B at_source source_base source_coordinate).
Local Definition k_projection :=
  equality_contraction_varying_projection (gap_at side) W (gen R 0) B K forget source_lift source_base source_coordinate
    k k_target base_frame k_beta (ChiRightConeLiftEquality.reflexive_lift variance side E X p T u u' a W t z m k r)
    base_center center_cmp k' kp.

Local Lemma k_target_instance q y :
  k_target[! [q; y]] = lft R [right_cone_rebase variance side E X p T u u' a W t z m m k y r (reflT M m) q; y; m; z; t; W] 0.
Proof.
  rewrite frame_lift_instance. unfold k_rebased. rewrite ChiRightConeLiftEquality.right_cone_rebase_substitution.
  now rewrite !(SourceSubstitution.subst_args_cancel_wk [q; y]).
Qed.

Local Lemma k_beta_instance q y :
  k_beta[! [q; y]] = right_base_cone_naturality variance side E X p T u u' a W t z m y
    (right_cone_rebase variance side E X p T u u' a W t z m m k y r (reflT M m) q).
Proof.
  rewrite frame_beta_instance. unfold k_rebased. rewrite ChiRightConeLiftEquality.right_cone_rebase_substitution.
  now rewrite !(SourceSubstitution.subst_args_cancel_wk [q; y]).
Qed.
Local Lemma base_frame_instance q y :
  base_frame[! [q;y]] = right_base_cone variance side E X p T u' W t z y.
Proof.
  unfold base_frame. rewrite right_base_cone_substitution.
  now rewrite !(SourceSubstitution.subst_args_cancel_wk [q;y]).
Qed.
Local Definition k_action y q :=
  RelativeMapVaryingProjection.target_action (gap_at side) W B K source_base k base_frame base_center y q.

Local Lemma k_projection_typed :
  let r_k := right_cone_rebase variance side E X p T u u' a W t z m m k k' r (reflT M m) kp in
  derivable [] (j_tm Γ k_projection (map_varying_projection_type W (gen R 0) B forget source_lift
    (lft R [r_k;k';m;z;t;W] 0) source_base (right_base_cone variance side E X p T u' W t z k') source_coordinate
    (right_base_cone_naturality variance side E X p T u u' a W t z m k' r_k)
    (ChiRightConeLiftEquality.k_change variance side E X p T u u' a W t z m k r k' kp) (k_action k' kp))).
Proof.
  cbv zeta.
  assert (registry : definitions_ok []) by constructor.
  pose proof (ChiRightConeLiftEquality.change_context_typed variance side) as ctx.
  assert (E_type : derivable [] (j_tm Γ E star)) by exact (variable_derivable [] Γ 16 star ctx eq_refl).
  assert (X_type : derivable [] (j_tm Γ X star)) by exact (variable_derivable [] Γ 15 star ctx eq_refl).
  assert (T_type : derivable [] (j_tm Γ T star)) by exact (variable_derivable [] Γ 13 star ctx eq_refl).
  assert (p_type : derivable [] (j_tm Γ p (mapT E X)))
    by exact (variable_derivable [] Γ 14 (mapT (v 1) (v 0)) ctx eq_refl).
  assert (u'_type : derivable [] (j_tm Γ u' (mapT T E)))
    by exact (variable_derivable [] Γ 11 (mapT (v 1) (v 4)) ctx eq_refl).
  pose proof (ChiRightConeLiftEquality.signature_typed variance side) as signed.
  pose proof (right_base_projection_typed variance side E X p T u u' a [] Γ registry E_type X_type T_type
    p_type u'_type signed) as forget_type.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry forget_type)) as forget_formed.
  destruct (Logic.proj1 (maps_formation_iff [] Γ [gen R 0] B) forget_formed) as (_ & B_type & _).
  pose proof (ChiRightConeLiftEquality.refl_lift_checked variance side) as center_type.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry center_type)) as center_formed.
  destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ center_formed) as (map_formed & lift_type & _ & _).
  destruct (Logic.proj1 (maps_formation_iff [] Γ [W] (gen R 0)) map_formed) as (_ & R_type & W_types).
  pose proof (Forall_inv W_types) as W_type.
  pose proof (ChiRightTopBaseProjection.base_beta_from_lift_typed [] Γ variance side E X p T u u' a W t z m k r
    registry E_type X_type T_type p_type u'_type lift_type) as eta_type.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry eta_type)) as eta_formed.
  apply typed_cell_endpoints in eta_formed as [source_post_type source_base_type].
  destruct (ChiRightConeLiftEquality.path_inputs variance side) as (_ & _ & K_type & k_type & _ & k'_type & _ & kp_type).
  assert (gap : side_holds (s_gap Eq (gap_at side) K)) by apply ChiRightFrameSupport.right_arrow_eq_gap.
  assert (k_point : equality_path_point (gap_at side) K k = [reflT K k;k])
    by apply ChiRightFrameSupport.right_arrow_point.
  set (D := equality_path_frame true (gap_at side) K k).
  assert (size : length D = 2) by (destruct variance, side; reflexivity).
  pose proof (ChiRightConeLiftEquality.k_frame_typed variance side) as formed.
  change (derivable [] (j_ty (D ++ Γ) (eqm (wk 2 W)
    (gen (R_frame variance side E X p T u u' a) 0) weakened_source k_target))) in formed.
  destruct (rebase_motive_base_typed variance side E X p T u u' a W t z [] Γ D
    weakened_source k_rebased (v 1) (wk 2 m) registry size E_type X_type T_type p_type u'_type formed) as (F_type & beta_type).
  assert (kp_path : derivable [] (j_tm Γ kp (equality_path_type true (gap_at side) K k k')))
    by (unfold right_cone_base_type; now rewrite right_arrow_eq_path).
  change (derivable [] (j_tm Γ (ChiRightConeLiftEquality.reflexive_lift variance side E X p T u u' a W t z m k r)
    (eqm W (gen R 0) source_lift (lft R [reflexive_rebase;k;m;z;t;W] 0)))) in center_type.
  assert (comparison : derivable [] (j_tm Γ reflexive_projection (map_path_projection_type
    W (gen R 0) B forget source_lift (lft R [reflexive_rebase;k;m;z;t;W] 0) source_base source_coordinate
    (right_base_cone_naturality variance side E X p T u u' a W t z m k reflexive_rebase)
    (ChiRightConeLiftEquality.reflexive_lift variance side E X p T u u' a W t z m k r)))).
  { destruct (ChiRightConeLiftEquality.refl_lift_inputs variance side) as (tail & C_type & r_type & rebased_type & unit).
    exact (chi_right_top_base_projection_typed variance side E X p T u u' a W t z m k
      [] Γ r reflexive_rebase _ registry signed E_type X_type T_type p_type u'_type tail C_type r_type rebased_type unit). }
  assert (center_base_type : derivable [] (j_tm Γ base_center (eqm W B source_base source_base))).
  { exact (unary_map_refl_typed [] Γ W B source_base W_type B_type source_base_type). }
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry comparison)) as comparison_formed.
  apply typed_cell_endpoints in comparison_formed as [start_route _].
  pose proof (unary_path_append_identity_typed [] Γ W B at_source source_base source_coordinate
    W_type B_type source_post_type source_base_type eta_type) as append_identity_t.
  pose proof (cylinder_endpoint_chain_typed [] Γ W B _ _ _ _ _
    W_type B_type source_post_type source_base_type source_base_type eta_type center_base_type) as centre_rhs.
  pose proof (PullbackConeComparison.square_chain_typed [] Γ W B _ _ _ _ _ _ _
    W_type B_type source_post_type source_base_type start_route eta_type centre_rhs comparison append_identity_t) as centre_cmp.
  assert (base_frame_type : derivable [] (j_tm (D ++ Γ) base_frame (mapT (wk 2 W) (wk 2 B)))).
  { pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry beta_type)) as form.
    apply typed_cell_endpoints in form as [_ target_type]. exact target_type. }
  pose proof (equality_contraction_varying_projection_typed (gap_at side) W (gen R 0) B K forget source_lift source_base
    source_coordinate k k_target base_frame k_beta (ChiRightConeLiftEquality.reflexive_lift variance side E X p T u u' a W t z m k r)
    base_center [] Γ center_cmp k' kp registry K_type k_type k'_type gap kp_path W_type R_type B_type forget_type lift_type
    source_base_type eta_type F_type base_frame_type beta_type) as projected.
  unfold RelativeMapVaryingProjection.F_point, RelativeMapVaryingProjection.Z_point, RelativeMapVaryingProjection.theta_point,
    RelativeMapVaryingProjection.point in projected.
  rewrite k_point, k_target_instance, base_frame_instance, k_beta_instance in projected.
  specialize (projected center_type center_base_type centre_cmp).
  rewrite k_target_instance, base_frame_instance, k_beta_instance in projected.
  unfold RelativeMapVaryingProjection.action, RelativeMapVaryingProjection.action_type in projected.
  rewrite frame_carrier, frame_source in projected.
  exact projected.
Qed.

Local Definition m_rebased :=
  let w := wk 2 in right_cone_rebase variance side (w E) (w X) (w p) (w T) (w u) (w u') (w a)
    (w W) (w t) (w z) (w m) (v 1) (w k) (w k') (w r) (v 0) (w kp).
Local Abbreviation m_target := (frame_lift variance side E X p T u u' a W t z m_rebased (wk 2 k') (v 1)).
Local Abbreviation m_beta := (frame_beta variance side E X p T u u' a W t z m_rebased (wk 2 k') (v 1)).
Local Definition m_center := ChiRightConeLiftEquality.k_change variance side E X p T u u' a W t z m k r k' kp.
Local Definition new_base := right_base_cone variance side E X p T u' W t z k'.
Local Definition new_base_path := k_action k' kp.
Local Definition m_frame_base := wk 2 new_base.
Local Definition m_target_action :=
  RelativeMapVaryingProjection.target_action (gap_at side) W B M source_base m m_frame_base new_base_path m' mp.
Local Definition source_post := thenm W (gen R 0) B source_lift forget.
Local Definition m_rebased_at := right_cone_rebase variance side E X p T u u' a W t z m m' k k' r mp kp.
Local Definition rebased_lift := lft R [m_rebased_at;k';m';z;t;W] 0.
Local Definition rebase := right_cone_lift_rebase variance side E X p T u u' a W t z m k r m' k' mp kp.
Local Definition target_beta := right_base_cone_naturality variance side E X p T u u' a W t z m' k' m_rebased_at.
Local Definition projected_lhs :=
  cylinder_endpoint_chain W B source_post (thenm W (gen R 0) B rebased_lift forget) new_base
    (PullbackEndpointProjectionPasting.post_path W (gen R 0) B forget source_lift rebased_lift rebase) target_beta.
Local Definition projected_rhs q := cylinder_endpoint_chain W B source_post source_base new_base source_coordinate q.
Local Definition raw_rebase_projection :=
  equality_contraction_varying_projection (gap_at side) W (gen R 0) B M forget source_lift source_base source_coordinate
    m m_target m_frame_base m_beta m_center new_base_path k_projection m' mp.
Local Definition rebase_projection_template :=
  PullbackConeComparison.square_chain W B source_post new_base projected_lhs (projected_rhs m_target_action)
    (projected_rhs new_base_path) raw_rebase_projection
    (unary_path_tail_congruence W B source_post source_base new_base source_coordinate m_target_action new_base_path
      (constant_map_path_contraction (gap_at side) W B source_base new_base M m new_base_path m' mp)).

Local Lemma m_target_instance q y :
  m_target[! [q; y]] = lft R [right_cone_rebase variance side E X p T u u' a W t z m y k k' r q kp; k'; y; z; t; W] 0.
Proof.
  rewrite frame_lift_instance. unfold m_rebased. rewrite ChiRightConeLiftEquality.right_cone_rebase_substitution.
  now rewrite !(SourceSubstitution.subst_args_cancel_wk [q; y]).
Qed.

Local Lemma m_beta_instance q y :
  m_beta[! [q; y]] = right_base_cone_naturality variance side E X p T u u' a W t z y k'
    (right_cone_rebase variance side E X p T u u' a W t z m y k k' r q kp).
Proof.
  rewrite frame_beta_instance. unfold m_rebased. rewrite ChiRightConeLiftEquality.right_cone_rebase_substitution.
  now rewrite !(SourceSubstitution.subst_args_cancel_wk [q; y]).
Qed.

Local Lemma m_base_instance q y : m_frame_base[! [q;y]] = new_base.
Proof. exact (SourceSubstitution.subst_args_cancel_wk [q;y] new_base). Qed.

Local Lemma rebase_projection_template_typed :
  derivable [] (j_tm Γ rebase_projection_template (map_varying_projection_type W (gen R 0) B forget source_lift
    rebased_lift source_base new_base source_coordinate target_beta rebase new_base_path)).
Proof.
  assert (registry : definitions_ok []) by constructor.
  pose proof (ChiRightConeLiftEquality.change_context_typed variance side) as ctx.
  assert (E_type : derivable [] (j_tm Γ E star)) by exact (variable_derivable [] Γ 16 star ctx eq_refl).
  assert (X_type : derivable [] (j_tm Γ X star)) by exact (variable_derivable [] Γ 15 star ctx eq_refl).
  assert (T_type : derivable [] (j_tm Γ T star)) by exact (variable_derivable [] Γ 13 star ctx eq_refl).
  assert (p_type : derivable [] (j_tm Γ p (mapT E X)))
    by exact (variable_derivable [] Γ 14 (mapT (v 1) (v 0)) ctx eq_refl).
  assert (u'_type : derivable [] (j_tm Γ u' (mapT T E)))
    by exact (variable_derivable [] Γ 11 (mapT (v 1) (v 4)) ctx eq_refl).
  pose proof (ChiRightConeLiftEquality.signature_typed variance side) as signed.
  pose proof (right_base_projection_typed variance side E X p T u u' a [] Γ registry E_type X_type T_type
    p_type u'_type signed) as forget_type.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry forget_type)) as forget_formed.
  destruct (Logic.proj1 (maps_formation_iff [] Γ [gen R 0] B) forget_formed) as (_ & B_type & _).
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry (ChiRightConeLiftEquality.refl_lift_checked variance side))) as lift_formed.
  destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ lift_formed) as (map_formed & lift_type & _ & _).
  destruct (Logic.proj1 (maps_formation_iff [] Γ [W] (gen R 0)) map_formed) as (_ & R_type & W_types).
  pose proof (Forall_inv W_types) as W_type.
  pose proof (ChiRightTopBaseProjection.base_beta_from_lift_typed [] Γ variance side E X p T u u' a W t z m k r
    registry E_type X_type T_type p_type u'_type lift_type) as eta_type.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry eta_type)) as eta_formed.
  apply typed_cell_endpoints in eta_formed as [source_post_type source_base_type].
  destruct (ChiRightConeLiftEquality.path_inputs variance side) as (M_type & m_type & _ & _ & m'_type & _ & mp_type & _).
  assert (gap : side_holds (s_gap Eq (gap_at side) M)) by apply ChiRightFrameSupport.right_arrow_eq_gap.
  assert (m_point : equality_path_point (gap_at side) M m = [reflT M m;m])
    by apply ChiRightFrameSupport.right_arrow_point.
  set (D := equality_path_frame true (gap_at side) M m).
  assert (size : length D = 2) by (destruct variance, side; reflexivity).
  pose proof (ChiRightConeLiftEquality.m_frame_typed variance side) as formed.
  change (derivable [] (j_ty (D ++ Γ) (eqm (wk 2 W)
    (gen (R_frame variance side E X p T u u' a) 0) weakened_source m_target))) in formed.
  destruct (rebase_motive_base_typed variance side E X p T u u' a W t z [] Γ D
    weakened_source m_rebased (wk 2 k') (v 1) registry size E_type X_type T_type p_type u'_type formed) as (F_type & beta_type).
  assert (mp_path : derivable [] (j_tm Γ mp (equality_path_type true (gap_at side) M m m')))
    by now rewrite right_arrow_eq_path.
  pose proof k_projection_typed as comparison.
  cbv zeta in comparison.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry comparison)) as comparison_form.
  apply typed_cell_endpoints in comparison_form as [_ rhs_at_k].
  unfold cylinder_endpoint_chain, glue in rhs_at_k.
  apply SignatureProjectionTyping.typed_coherence_arguments in rhs_at_k.
  cbn [app rev map] in rhs_at_k.
  apply arguments_ext_iff in rhs_at_k as [_ new_base_path_t].
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry new_base_path_t)) as action_formed.
  apply typed_cell_endpoints in action_formed as [_ new_base_type].
  assert (center_type : derivable [] (j_tm Γ m_center (eqm W (gen R 0) source_lift
    (lft R [right_cone_rebase variance side E X p T u u' a W t z m m k k' r (reflT M m) kp; k'; m; z; t; W] 0)))).
  { pose proof (ChiRightConeLiftEquality.lift_rebase_template variance side) as lift.
    apply term_derivation_iff in lift as (ps & row & premises).
    destruct (con_uses_telescope_contraction _ _ _ _ _ _ _ _ row) as (contracted & computed & inputs).
    destruct (Logic.proj1 inputs premises) as (_ & data).
    pose proof (Forall_inv (Forall_inv_tail (Forall_inv_tail data))) as at_point.
    pose proof (equality_path_contraction [] Γ true (gap_at side) M m M_type m_type gap) as contraction.
    apply telescope_contracts_iff in contraction as (K0 & computation & _ & point_at & _).
    change (contracts_to Γ (ePt true (gap_at side) M m) = Some contracted) in computed.
    rewrite computed in computation. injection computation as <-.
    rewrite <- point_at, m_point in at_point. unfold ChiRightConeLiftEquality.m_change_motive in at_point.
    rewrite ChiRightConeLiftEquality.lifted_rebase_motive_instance in at_point.
    now rewrite !(SourceSubstitution.subst_args_cancel_wk [reflT M m;m]) in at_point. }
  assert (base_shape : m_frame_base = right_base_cone variance side (wk 2 E) (wk 2 X) (wk 2 p)
    (wk 2 T) (wk 2 u') (wk 2 W) (wk 2 t) (wk 2 z) (wk 2 k')).
  { unfold m_frame_base,new_base. rewrite SourceSubstitution.wk_as_sub, right_base_cone_substitution.
    now rewrite <- !SourceSubstitution.wk_as_sub. }
  assert (Z_type : derivable [] (j_tm (D ++ Γ) m_frame_base (mapT (wk 2 W) (wk 2 B)))).
  { pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry beta_type)) as typed.
    apply typed_cell_endpoints in typed as [_ base_t].
    rewrite base_shape. exact base_t. }
  assert (beta_formed : derivable [] (j_tm (D ++ Γ) m_beta (eqm (wk 2 W) (wk 2 B)
    (thenm (wk 2 W) (wk 2 (gen R 0)) (wk 2 B) m_target (wk 2 forget)) m_frame_base))).
  { rewrite base_shape. exact beta_type. }
  pose proof (equality_contraction_varying_projection_typed (gap_at side) W (gen R 0) B M forget source_lift source_base
    source_coordinate m m_target m_frame_base m_beta m_center new_base_path [] Γ k_projection m' mp registry
    M_type m_type m'_type gap mp_path W_type R_type B_type forget_type lift_type
    source_base_type eta_type F_type Z_type beta_formed) as projected.
  unfold RelativeMapVaryingProjection.F_point, RelativeMapVaryingProjection.Z_point, RelativeMapVaryingProjection.theta_point,
    RelativeMapVaryingProjection.point in projected.
  rewrite m_point, m_target_instance, m_base_instance, m_beta_instance in projected.
  specialize (projected center_type new_base_path_t comparison).
  rewrite m_target_instance, m_base_instance, m_beta_instance in projected.
  unfold RelativeMapVaryingProjection.action, RelativeMapVaryingProjection.action_type in projected.
  rewrite frame_carrier, frame_source in projected.
  pose proof (constant_map_path_contraction_typed (gap_at side) W B source_base new_base M m new_base_path [] Γ m' mp
    registry M_type m_type m'_type gap mp_path new_base_path_t) as target_comp.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry target_comp)) as target_comp_type.
  apply typed_cell_endpoints in target_comp_type as [target_action_t _].
  pose proof (unary_path_tail_congruence_typed [] Γ W B source_post source_base new_base source_coordinate
    m_target_action new_base_path _ W_type B_type source_post_type source_base_type new_base_type eta_type
    target_action_t new_base_path_t target_comp) as rhs_comp.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry projected)) as projection_type.
  apply typed_cell_endpoints in projection_type as [lhs_t rhs_t].
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry rhs_comp)) as rhs_comp_type.
  apply typed_cell_endpoints in rhs_comp_type as [_ rhs'_t].
  exact (PullbackConeComparison.square_chain_typed [] Γ W B _ _ _ _ _ _ _
    W_type B_type source_post_type new_base_type lhs_t rhs_t rhs'_t projected rhs_comp).
Qed.
End Templates.

Definition right_cone_rebase_base_path variance side E X p T u u' a W t z m k r m' k' mp kp :=
  (new_base_path variance side)[! [kp;k';mp;m';r;k;m;z;t;W;a;u';u;T;p;X;E]].
Definition right_cone_rebase_base_projection variance side E X p T u u' a W t z m k r m' k' mp kp :=
  (rebase_projection_template variance side)[! [kp;k';mp;m';r;k;m;z;t;W;a;u';u;T;p;X;E]].

Theorem right_cone_rebase_base_projection_typed Σ Γ variance side E X p T u u' a W t z m k r m' k' mp kp :
  let R := Rsg variance side E X p T u u' a in
  let B := gen (Lsg variance side T X (thenm T E X u' p)) 0 in
  let r' := right_cone_rebase variance side E X p T u u' a W t z m m' k k' r mp kp in
  let args := [kp;k';mp;m';r;k;m;z;t;W;a;u';u;T;p;X;E] in
  definitions_ok Σ -> derivable Σ (j_sub Γ args (ChiRightConeLiftEquality.change_context variance side)) ->
  derivable Σ (j_tm Γ (right_cone_rebase_base_projection variance side E X p T u u' a W t z m k r m' k' mp kp)
    (map_varying_projection_type W (gen R 0) B (right_base_projection variance side E X p T u u' a)
      (lft R [r;k;m;z;t;W] 0) (lft R [r';k';m';z;t;W] 0)
      (right_base_cone variance side E X p T u' W t z k) (right_base_cone variance side E X p T u' W t z k')
      (right_base_cone_naturality variance side E X p T u u' a W t z m k r)
      (right_base_cone_naturality variance side E X p T u u' a W t z m' k' r')
      (right_cone_rebase_lift variance side E X p T u u' a W t z m k r m' k' mp kp)
      (right_cone_rebase_base_path variance side E X p T u u' a W t z m k r m' k' mp kp))).
Proof.
  intros R0 B0 r' args registry input.
  pose proof (derivable_registry_extension [] Σ _ (rebase_projection_template_typed variance side)) as template.
  pose proof (substitute_complete_term Σ registry _ _ _ _ _ input template) as specialized.
  rewrite RelativeMapVaryingProjection.map_varying_projection_type_substitution in specialized.
  unfold source_lift, rebased_lift, source_coordinate, target_beta, m_rebased_at, B, forget, source_base, new_base in specialized.
  change ((gen (Rsg variance side (v 16) (v 15) (v 14) (v 13) (v 12) (v 11) (v 10)) 0)[! args])
    with (gen (sub_sg (at_ args) (Rsg variance side (v 16) (v 15) (v 14) (v 13) (v 12) (v 11) (v 10))) 0) in specialized.
  change ((gen (Lsg variance side (v 13) (v 15) (thenm (v 13) (v 16) (v 15) (v 11) (v 14))) 0)[! args])
    with (gen (sub_sg (at_ args) (Lsg variance side (v 13) (v 15) (thenm (v 13) (v 16) (v 15) (v 11) (v 14)))) 0) in specialized.
  rewrite !rsg_substitution, lsg_substitution, subst_thenm, right_base_projection_substitution,
    !right_base_cone_substitution, !right_base_cone_naturality_substitution in specialized.
  assert (unpack : forall P inputs, (lft P inputs 0)[! args] = lft (sub_sg (at_ args) P) (sub_args (at_ args) inputs) 0)
    by reflexivity.
  rewrite !unpack, !rsg_substitution in specialized. cbn [sub_args map] in specialized.
  rewrite !ChiRightConeLiftEquality.right_cone_rebase_substitution in specialized.
  exact specialized.
Qed.
