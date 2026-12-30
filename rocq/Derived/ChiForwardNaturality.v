(* The reverse followed by χ is the lift of χ's pointwise image of the right cone. *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ConeSubstitution FibrationSubstitution JudgmentPresentations
  MorphismTelescopeFormation Presupposition RecordedSignatureSyntax RenamingSound RuleWidths
  SourceSubstitution SubstitutionJudgment TermFormation.
From CaTTExp.Derived Require Import ChiConeAction ChiConeStructures ChiIdentityMaps ChiLeftInverse
  ChiSourceChange FibrationCommaTyping LastMapNaturality LastRelativeMapNaturality.
Import ListNotations.
Local Abbreviation v := var.

Local Definition forward_body sign side E X p T u :=
  chi_into_right sign side (wk 4 E) (wk 4 X) (wk 4 p) (wk 4 T) (wk 4 u) (v 3) (v 2) (v 1) (v 0).

Local Lemma forward_body_at sign side E X p T u W t z m :
  (forward_body sign side E X p T u)[! [m; z; t; W]] =
  chi_into_right sign side E X p T u W t z m.
Proof.
  unfold forward_body. rewrite ChiConeAction.into_right_substitution.
  change 4 with (length [m; z; t; W]) at 1 2 3 4 5.
  now rewrite !SourceSubstitution.subst_args_cancel_wk.
Qed.

Local Lemma read_left_cone Σ Γ sign side E T u W t z m :
  derivable Σ (j_args Γ [m; z; t; W] (sg_ctx (entries (identity_chi_left sign side E T u)))) ->
  derivable Σ (j_tm Γ W star) /\ derivable Σ (j_tm Γ t (mapT W T)) /\
  derivable Σ (j_tm Γ z (mapT W E)) /\
  derivable Σ (j_tm Γ m (arrv sign side W E (thenm W T E t u) z)).
Proof.
  unfold identity_chi_left. rewrite ChiSourceChange.left_chi_shape.
  intro args. apply arguments_ext_iff in args as [args m_typed].
  apply arguments_ext_iff in args as [args z_typed]. apply arguments_ext_iff in args as [args t_typed].
  apply arguments_ext_iff in args as [_ W_typed].
  split; [exact W_typed|].
  split.
  - change (derivable Σ (j_tm Γ t (mapT W ((wk (length [W]) T)[! [W]])))) in t_typed.
    now rewrite SourceSubstitution.subst_args_cancel_wk in t_typed.
  - split.
    + change (derivable Σ (j_tm Γ z (mapT W ((wk (length [t; W]) E)[! [t; W]])))) in z_typed.
      now rewrite SourceSubstitution.subst_args_cancel_wk in z_typed.
    + destruct sign.
      * change (derivable Σ (j_tm Γ m (cellT side W ((wk (length [z; t; W]) E)[! [z; t; W]])
          (thenm W ((wk (length [z; t; W]) T)[! [z; t; W]]) ((wk (length [z; t; W]) E)[! [z; t; W]])
            t ((wk (length [z; t; W]) u)[! [z; t; W]])) z))) in m_typed.
        now rewrite !SourceSubstitution.subst_args_cancel_wk in m_typed.
      * change (derivable Σ (j_tm Γ m (cellT side W ((wk (length [z; t; W]) E)[! [z; t; W]]) z
          (thenm W ((wk (length [z; t; W]) T)[! [z; t; W]]) ((wk (length [z; t; W]) E)[! [z; t; W]])
            t ((wk (length [z; t; W]) u)[! [z; t; W]]))))) in m_typed.
        now rewrite !SourceSubstitution.subst_args_cancel_wk in m_typed.
Qed.

Local Lemma forward_body_typed Σ Γ sign side E X p T u :
  definitions_ok Σ -> derivable Σ (j_tm Γ E star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ p (mapT E X)) -> derivable Σ (j_tm Γ T star) -> derivable Σ (j_tm Γ u (mapT T E)) ->
  let L := identity_chi_left sign side E T u in let R := identity_chi_right sign side E X p T u in
  let Δ := sg_ctx (entries L) ++ Γ in
  derivable Σ (j_ctx Δ) ->
  derivable Σ (j_tm Δ (forward_body sign side E X p T u) (mapT (v 3) (wk 4 (gen R 0)))).
Proof.
  intros checked E_typed X_typed p_typed T_typed u_typed L R Δ formed.
  set (display := sg_ctx (entries L)).
  assert (size : length display = 4)
    by (unfold display, L, identity_chi_left; rewrite ChiSourceChange.left_chi_shape, sg_ctx_length; reflexivity).
  pose proof (weaken_typed_term_aligned Σ Γ display _ _ checked formed E_typed) as e.
  pose proof (weaken_typed_term_aligned Σ Γ display _ _ checked formed X_typed) as x.
  pose proof (weaken_typed_term_aligned Σ Γ display _ _ checked formed p_typed) as p'.
  pose proof (weaken_typed_term_aligned Σ Γ display _ _ checked formed T_typed) as t.
  pose proof (weaken_typed_term_aligned Σ Γ display _ _ checked formed u_typed) as f.
  rewrite size in e, x, p', t, f. fold Δ in e, x, p', t, f.
  pose proof (variables_of_weakened_telescope Σ Γ display [] formed) as values.
  change (derivable Σ (j_args Δ (vs 0 (length display)) (sub_ctx (shift_variables (length display)) display))) in values.
  rewrite size in values. change (vs 0 4) with [v 0; v 1; v 2; v 3] in values.
  assert (ηL : Sg Last (entries L) = L)
    by (unfold L, identity_chi_left; now rewrite ChiSourceChange.left_chi_shape).
  unfold display in values.
  rewrite <- (weakened_operation_signature_context Last 4 (entries L)) in values by apply identity_chi_left_operations.
  rewrite ηL in values.
  assert (L_wk : wk_sg 4 L = identity_chi_left sign side (wk 4 E) (wk 4 T) (wk 4 u)).
  { unfold L, identity_chi_left. rewrite ConeSubstitution.wk_sg_as_sub, lsg_substitution.
    now rewrite <- !SourceSubstitution.wk_as_sub. }
  rewrite L_wk in values.
  destruct (read_left_cone Σ Δ sign side (wk 4 E) (wk 4 T) (wk 4 u) (v 3) (v 2) (v 1) (v 0) values)
    as (W' & t' & z' & m').
  pose proof (chi_into_right_typed Σ Δ sign side (wk 4 E) (wk 4 X) (wk 4 p) (wk 4 T) (wk 4 u)
    (v 3) (v 2) (v 1) (v 0) checked e x p' t f W' t' z' m') as forward.
  assert (R_wk : wk_sg 4 R = identity_chi_right sign side (wk 4 E) (wk 4 X) (wk 4 p) (wk 4 T) (wk 4 u)).
  { unfold R. rewrite ConeSubstitution.wk_sg_as_sub, ChiConeAction.identity_R_substitution.
    now rewrite <- !SourceSubstitution.wk_as_sub. }
  change (wk 4 (gen R 0)) with (gen (wk_sg 4 R) 0). now rewrite R_wk.
Qed.

Definition back_then_chi_naturality sign side E X p T u :=
  let L := identity_chi_left sign side E T u in let R := identity_chi_right sign side E X p T u in
  let σ := [gen R 3; gen R 2; gen R 1; gen R 0] in
  natural_last_map L σ (gens L) (lifts L σ 4) (gen R 0) (forward_body sign side E X p T u).

Theorem back_then_chi_naturality_typed Σ Γ sign side E X p T u :
  definitions_ok Σ -> derivable Σ (j_tm Γ E star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ p (mapT E X)) -> derivable Σ (j_tm Γ T star) -> derivable Σ (j_tm Γ u (mapT T E)) ->
  let L := identity_chi_left sign side E T u in let R := identity_chi_right sign side E X p T u in
  derivable Σ (j_tm Γ (back_then_chi_naturality sign side E X p T u)
    (eqm (gen R 0) (gen R 0)
      (thenm (gen R 0) (gen L 0) (gen R 0)
         (identity_chi_reverse sign side E X p T u) (identity_chi sign side E X p T u))
      (chi_into_right sign side E X p T u (gen R 0) (gen R 1) (gen R 2) (gen R 3)))).
Proof.
  intros checked E_typed X_typed p_typed T_typed u_typed L R.
  destruct (identity_chi_right_structure Σ Γ sign side E X p T u checked E_typed X_typed p_typed T_typed u_typed)
    as [signed_R _]. fold R in signed_R.
  pose proof (generated_structure_typed Σ Γ Last (entries R) signed_R) as gens_R.
  assert (Rη : Sg Last (entries R) = R) by apply identity_chi_right_direction.
  rewrite Rη in gens_R.
  assert (known : gens R = [gen R 5; gen R 4; gen R 3; gen R 2; gen R 1; gen R 0]).
  { assert (width : sg_size R = 6) by exact (Logic.proj1 (identity_chi_right_widths sign side E X p T u)).
    unfold gens. now rewrite width. }
  rewrite known in gens_R.
  pose proof (identity_chi_right_context sign side E X p T u) as display.
  cbv zeta in display. fold R L in display. rewrite display in gens_R.
  apply arguments_ext_iff in gens_R as [gens_R _]. apply arguments_ext_iff in gens_R as [gens_R _].
  set (σ := [gen R 3; gen R 2; gen R 1; gen R 0]) in *.
  destruct (read_left_cone Σ Γ sign side E T u (gen R 0) (gen R 1) (gen R 2) (gen R 3) gens_R)
    as (R_typed & t_typed & z_typed & m_typed).
  pose proof (chi_into_right_typed Σ Γ sign side E X p T u (gen R 0) (gen R 1) (gen R 2) (gen R 3)
    checked E_typed X_typed p_typed T_typed u_typed R_typed t_typed z_typed m_typed) as at_source.
  pose proof (lax_comma_signature_formed Σ Γ sign side T E u checked T_typed E_typed u_typed) as signed_L.
  change (signature_over Σ Γ Last (entries L)) in signed_L.
  pose proof (Logic.proj1 (signature_over_iff Σ Γ Last (entries L)) signed_L) as signature.
  pose proof (Forall_inv (Forall_inv_tail signature)) as formed.
  pose proof (forward_body_typed Σ Γ sign side E X p T u checked E_typed X_typed p_typed T_typed u_typed formed)
    as relative.
  set (later := ChiLeftInverse.left_fields sign side E T u).
  pose proof (ChiLeftInverse.left_carrier_shape sign side E T u) as shape. fold L later in shape.
  change (derivable Σ (j_tm (sg_ctx (entries L) ++ Γ)
    (forward_body sign side E X p T u) (mapT (v 3) (wk 4 (gen R 0))))) in relative.
  pose proof (last_relative_map_naturality later Σ Γ σ (gen R 0) (forward_body sign side E X p T u) checked) as natural.
  rewrite shape in natural.
  assert (width_L : sg_size L = 4) by (unfold L, identity_chi_left; rewrite ChiSourceChange.left_chi_shape; reflexivity).
  assert (width_L_mor : sg_mor L = 4) by (unfold L, identity_chi_left; rewrite ChiSourceChange.left_chi_shape; reflexivity).
  rewrite width_L, width_L_mor in natural.
  pose proof (identity_chi_left_operations sign side E T u) as ops. fold L in ops.
  assert (term : derivable Σ (j_tm Γ (back_then_chi_naturality sign side E X p T u)
    (eqm (gen R 0) (gen R 0)
      (thenm (gen R 0) (gen L 0) (gen R 0) (lft L σ 0) ((forward_body sign side E X p T u)[! gens L]))
      ((forward_body sign side E X p T u)[! σ])))).
  { unfold back_then_chi_naturality. fold L R σ.
    apply natural; try assumption. change (derivable Σ (j_tm Γ ((forward_body sign side E X p T u)[!
      [gen R 3; gen R 2; gen R 1; gen R 0]]) (mapT (gen R 0) (gen R 0)))).
    now rewrite forward_body_at. }
  assert (known_L : gens L = [gen L 3; gen L 2; gen L 1; gen L 0]) by (unfold gens; now rewrite width_L).
  rewrite known_L in term. unfold σ in term. rewrite !forward_body_at in term.
  rewrite identity_chi_at_generators. exact term.
Qed.
