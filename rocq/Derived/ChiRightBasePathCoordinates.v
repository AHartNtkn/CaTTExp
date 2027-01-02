(* The base-arrow path of a right cone keeps the two displayed coordinates. *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import SignatureProjectionTyping SubstitutionJudgment CompleteSubstitution ConeSubstitution FibrationSubstitution Presupposition RenamingSound RenamingSyntax
  ProductProjectionTyping ResidualFormation ResultTypeFormation SourceSubstitution TermFormation TypedRenaming.
From CaTTExp.Derived Require Import ChiRightBaseArrowChangeProjection ChiRightBaseCoordinate
  ChiRightBaseEndpointNaturality ChiRightBaseProjectionSubstitution ChiConeStructures ChiRightConeLiftEquality ChiRightFrameSupport
  EqualityMapCongruence FibrationCommaTyping RelativeMapPathEquations RelativeMapVaryingProjection.
Import ListNotations.
Local Abbreviation v := (var).
Module Path := ChiRightBaseArrowChangeProjection.
Module Endpoint := ChiRightBaseEndpointNaturality.
Module Context := ChiRightConeLiftEquality.

Section Template.
Context (variance : sign) (side : side) (first : bool).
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
Local Definition L := Lsg variance side T X (thenm T E X a p).
Local Definition B := gen L 0.
Local Definition C := if first then T else X.
Local Definition projection := gen L (if first then 1 else 2).
Local Definition fixed := if first then h else thenm W E X z p.
Local Definition source := Path.source_base variance side.
Local Definition target := Path.base_frame variance side.
Local Definition beta k := Endpoint.beta variance side E X p T a first W h z k.
Local Definition beta_frame :=
  let w := wk 2 in Endpoint.beta variance side (w E) (w X) (w p) (w T) (w a) first (w W) (w h) (w z) (v 1).
Local Definition centre := Path.base_center variance side.
Local Definition weakened_source := Path.frame_lift variance side E X p T u a ell W h z (wk 2 r) (wk 2 k) (wk 2 m).
Local Definition k_target := Path.frame_lift variance side E X p T u a ell W h z (Path.k_rebased variance side) (v 1) (wk 2 m).
Local Definition reflexive :=
  map_path_projection_reflexivity W B C projection source fixed (beta k).
Local Definition coordinate_template :=
  equality_contraction_projection (gap_at side) W B C K projection source fixed (beta k)
    k target beta_frame centre reflexive k' kp.

Local Lemma base_arrow_substitution rho v0 s0 E0 X0 p0 T0 a0 W0 h0 z0 k0 :
  sub rho (right_base_arrow v0 s0 E0 X0 p0 T0 a0 W0 h0 z0 k0) =
  right_base_arrow v0 s0 (sub rho E0) (sub rho X0) (sub rho p0) (sub rho T0) (sub rho a0)
    (sub rho W0) (sub rho h0) (sub rho z0) (sub rho k0).
Proof.
  pose proof (right_base_cone_substitution rho v0 s0 E0 X0 p0 T0 a0 W0 h0 z0 k0) as shape.
  unfold right_base_cone in shape.
  exact (f_equal (fun tm0 => match tm0 with lft _ (component :: _) _ => component | _ => v 0 end) shape).
Qed.

Local Lemma beta_frame_instance q y : beta_frame[! [q;y]] = beta y.
Proof.
  unfold beta_frame, beta, Endpoint.beta, Endpoint.endpoint. cbv zeta.
  rewrite Endpoint.left_beta_substitution, base_arrow_substitution, !PasteSubstitution.subst_thenm.
  now rewrite !(SourceSubstitution.subst_args_cancel_wk [q;y]).
Qed.

Local Lemma coordinate_template_typed :
  derivable [] (j_tm Γ coordinate_template
    (map_path_projection_type W B C projection source (right_base_cone variance side E X p T a W h z k')
      fixed (beta k) (beta k') (Path.new_base_path variance side))).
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
  destruct (lax_comma_generators_typed [] Γ variance side T X (thenm T E X a p) registry T_type X_type chosen)
    as (B_type & fst_t & snd_t & _).
  assert (C_type : derivable [] (j_tm Γ C star)) by (unfold C; destruct first; assumption).
  assert (projection_type : derivable [] (j_tm Γ projection (mapT B C))) by (unfold C, B, L, projection; destruct first; assumption).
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
  destruct (Endpoint.base_pair_typed variance side E X p T a first [] Γ W h z k registry
    E_type X_type T_type p_type a_type source_type) as [fixed_type beta_type].
  destruct (Context.path_inputs variance side) as (_ & _ & K_type & k_type & _ & k'_type & _ & kp_type).
  assert (gap : side_holds (s_gap Eq (gap_at side) K)) by apply ChiRightFrameSupport.right_arrow_eq_gap.
  assert (kp_path : derivable [] (j_tm Γ kp (equality_path_type true (gap_at side) K k k')))
    by (unfold right_cone_base_type; now rewrite right_arrow_eq_path).
  assert (k_point : equality_path_point (gap_at side) K k = [reflT K k;k])
    by apply ChiRightFrameSupport.right_arrow_point.
  set (D := equality_path_frame true (gap_at side) K k).
  assert (size : length D = 2) by (destruct variance, side; reflexivity).
  pose proof (Context.k_frame_typed variance side) as formed.
  change (derivable [] (j_ty (D ++ Γ) (eqm (wk 2 W)
    (gen (Path.R_frame variance side E X p T u a ell) 0) weakened_source k_target))) in formed.
  destruct (Path.rebase_motive_base_typed variance side E X p T u a ell W h z [] Γ D
    weakened_source (Path.k_rebased variance side) (v 1) (wk 2 m)
    registry size E_type X_type T_type p_type a_type formed) as (F_type & base_beta_type).
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry base_beta_type)) as base_beta_formed.
  apply typed_cell_endpoints in base_beta_formed as [_ Z_type].
  change (derivable [] (j_tm (D ++ Γ) target (mapT (wk 2 W) (wk 2 B)))) in Z_type.
  pose proof (fun a U typed => weaken_typed_term_aligned [] Γ D a U registry (type_context _ _ _ formed) typed) as weak.
  rewrite size in weak.
  assert (Lw : wk_sg 2 L = Lsg variance side (wk 2 T) (wk 2 X)
    (thenm (wk 2 T) (wk 2 E) (wk 2 X) (wk 2 a) (wk 2 p))).
  { unfold L. rewrite ConeSubstitution.wk_sg_as_sub, lsg_substitution, PasteSubstitution.subst_thenm.
    now rewrite <- !SourceSubstitution.wk_as_sub. }
  pose proof Z_type as Z_at.
  change (derivable [] (j_tm (D ++ Γ) target (mapT (wk 2 W) (gen (wk_sg 2 L) 0)))) in Z_at.
  rewrite Lw in Z_at.
  destruct (Endpoint.base_pair_typed variance side (wk 2 E) (wk 2 X) (wk 2 p) (wk 2 T) (wk 2 a) first
    [] (D ++ Γ) (wk 2 W) (wk 2 h) (wk 2 z) (v 1) registry
    (weak _ _ E_type) (weak _ _ X_type) (weak _ _ T_type) (weak _ _ p_type) (weak _ _ a_type) Z_at)
    as [_ equation_frame].
  assert (theta_t : derivable [] (j_tm (D ++ Γ) beta_frame (eqm (wk 2 W) (wk 2 C)
    (thenm (wk 2 W) (wk 2 B) (wk 2 C) target (wk 2 projection)) (wk 2 fixed)))).
  { unfold C, fixed, projection, B.
    change (wk 2 (gen L 0)) with (gen (wk_sg 2 L) 0).
    change (wk 2 (gen L (if first then 1 else 2))) with (gen (wk_sg 2 L) (if first then 1 else 2)).
    rewrite Lw. unfold beta_frame, target, Path.base_frame.
    unfold Endpoint.at_base, Endpoint.pi, Endpoint.C, Endpoint.at_coordinate, Endpoint.endpoint in equation_frame.
    destruct first; [exact equation_frame|].
    assert (wk_total : wk 2 (thenm W E X z p) = thenm (wk 2 W) (wk 2 E) (wk 2 X) (wk 2 z) (wk 2 p)).
    { now rewrite !SourceSubstitution.wk_as_sub, PasteSubstitution.subst_thenm. }
    rewrite wk_total. exact equation_frame. }
  pose proof (UnaryMapEquations.unary_map_refl_typed [] Γ W B source W_type B_type source_type) as centre_type.
  pose proof (map_path_projection_reflexivity_typed [] Γ W B C projection source fixed (beta k)
    W_type B_type C_type projection_type source_type fixed_type beta_type) as centre_cmp.
  pose proof (equality_contraction_projection_typed (gap_at side) W B C K projection source fixed (beta k)
    k target beta_frame centre [] Γ reflexive k' kp registry K_type k_type k'_type gap kp_path
    W_type B_type C_type projection_type source_type fixed_type beta_type Z_type theta_t) as typed.
  unfold RelativeMapPathEquations.F_point, RelativeMapPathEquations.theta_point, RelativeMapPathEquations.point in typed.
  unfold target in typed.
  rewrite k_point, Path.base_frame_instance, beta_frame_instance in typed.
  specialize (typed centre_type centre_cmp).
  rewrite Path.base_frame_instance, beta_frame_instance in typed.
  exact typed.
Qed.
End Template.

Definition right_cone_base_path_coordinate variance side first E X p T u a ell W h z m k r m' k' mp kp :=
  (coordinate_template variance side first)[! [kp;k';mp;m';r;k;m;z;h;W;ell;a;u;T;p;X;E]].

Theorem right_cone_base_path_coordinate_typed Σ Γ variance side (first : bool) E X p T u a ell W h z m k r m' k' mp kp :
  let args := [kp;k';mp;m';r;k;m;z;h;W;ell;a;u;T;p;X;E] in
  let C := if first then T else X in
  let L := Lsg variance side T X (thenm T E X a p) in
  definitions_ok Σ -> derivable Σ (j_sub Γ args (Context.change_context variance side)) ->
  derivable Σ (j_tm Γ (right_cone_base_path_coordinate variance side first E X p T u a ell W h z m k r m' k' mp kp)
    (map_path_projection_type W (gen L 0) C (gen L (if first then 1 else 2))
      (right_base_cone variance side E X p T a W h z k)
      (right_base_cone variance side E X p T a W h z k')
      (if first then h else thenm W E X z p)
      (Endpoint.beta variance side E X p T a first W h z k)
      (Endpoint.beta variance side E X p T a first W h z k')
      (right_cone_rebase_base_path variance side E X p T u a ell W h z m k r m' k' mp kp))).
Proof.
  intros args C0 L0 registry input.
  pose proof (derivable_registry_extension [] Σ _ (coordinate_template_typed variance side first)) as template.
  pose proof (substitute_complete_term Σ registry _ _ _ _ _ input template) as specialized.
  rewrite RelativeMapPathEquations.map_path_projection_type_substitution in specialized.
  unfold B,C,projection,source,fixed,beta,Path.source_base in specialized.
  change ((gen (L variance side) 0)[! args]) with (gen (sub_sg (at_ args) (L variance side)) 0) in specialized.
  change ((gen (L variance side) (if first then 1 else 2))[! args])
    with (gen (sub_sg (at_ args) (L variance side)) (if first then 1 else 2)) in specialized.
  unfold L in specialized.
  rewrite lsg_substitution, PasteSubstitution.subst_thenm, !right_base_cone_substitution in specialized.
  unfold Endpoint.beta, Endpoint.endpoint in specialized.
  rewrite !Endpoint.left_beta_substitution, !base_arrow_substitution, !PasteSubstitution.subst_thenm in specialized.
  destruct first; exact specialized.
Qed.
