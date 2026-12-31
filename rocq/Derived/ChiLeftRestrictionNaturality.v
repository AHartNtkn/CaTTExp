(* Restricting a left cone lift agrees with lifting its pointwise restriction. *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ConeSubstitution FibrationSubstitution JudgmentPresentations
  Presupposition MorphismTelescopeFormation ProductProjectionTyping RecordedSignatureSyntax RenamingSound ResidualFormation ResultTypeFormation RuleWidths
  SelfPullSupportingCoherences SourceSubstitution TermFormation UnaryMapEquations PullbackLiftTotalArrow.
From CaTTExp.Derived Require Import ChiConeStructures ChiForwardNaturality ChiLeftInverse ChiLeftRestriction
  ChiRestrictionEquation ChiSourceChange FibrationCommaTyping LastMapNaturality LastRelativeMapNaturality.
Import ListNotations.
Local Abbreviation v := var.

Definition chi_left_restricted_lift variance side E T a V h W t z m :=
  lft (Lsg variance side T E a) (chi_left_restriction_arguments variance side E T a V h W t z m) 0.

Local Lemma restricted_lift_typed Sigma Gamma variance side E T a V h W t z m :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma E star) -> derivable Sigma (j_tm Gamma T star) ->
  derivable Sigma (j_tm Gamma a (mapT T E)) -> derivable Sigma (j_tm Gamma V star) ->
  derivable Sigma (j_tm Gamma h (mapT V T)) ->
  derivable Sigma (j_args Gamma [m; z; t; W] (sg_ctx (entries (restricted_chi_left variance side E T a V h)))) ->
  derivable Sigma (j_tm Gamma (chi_left_restricted_lift variance side E T a V h W t z m)
    (mapT W (gen (Lsg variance side T E a) 0))).
Proof.
  intros registry E_type T_type a_type V_type h_type values.
  destruct (read_left_cone Sigma Gamma variance side E V (thenm V T E h a) W t z m values)
    as (W_type & t_type & z_type & m_type).
  pose proof (thenm_typed Sigma Gamma V T E h a V_type T_type E_type h_type a_type) as endpoint_type.
  pose proof (thenm_typed Sigma Gamma W V T t h W_type V_type T_type t_type h_type) as restricted_t_type.
  pose proof (thenm_typed Sigma Gamma W V E t (thenm V T E h a) W_type V_type E_type t_type endpoint_type) as source_type.
  pose proof (thenm_typed Sigma Gamma W T E (thenm W V T t h) a W_type T_type E_type restricted_t_type a_type) as target_type.
  pose proof (assoc3_typed Sigma Gamma W V T E t h a W_type V_type T_type E_type t_type h_type a_type) as reassociate.
  pose proof (unary_map_refl_typed Sigma Gamma W E z W_type E_type z_type) as refl_z.
  pose proof (PullbackLiftTotalArrow.move_lift_leg_typed Sigma Gamma variance side W E (thenm W V E t (thenm V T E h a))
    z (thenm W T E (thenm W V T t h) a) z _ _ m W_type E_type source_type z_type target_type z_type
    reassociate refl_z m_type) as restricted_arrow_type.
  exact (chi_into_left_typed Sigma Gamma variance side E T a W (thenm W V T t h) z _
    registry E_type T_type a_type W_type restricted_t_type z_type restricted_arrow_type).
Qed.

Local Definition body variance side E T a V h :=
  chi_left_restricted_lift variance side (wk 4 E) (wk 4 T) (wk 4 a) (wk 4 V) (wk 4 h) (v 3) (v 2) (v 1) (v 0).

Local Lemma body_at variance side E T a V h W t z m :
  (body variance side E T a V h)[! [m; z; t; W]] = chi_left_restricted_lift variance side E T a V h W t z m.
Proof.
  unfold body, chi_left_restricted_lift, chi_left_restriction_arguments.
  cbn [sub tr_tm map]. fold sub sub_sg.
  rewrite lsg_substitution, restrict_m_substitution, PasteSubstitution.subst_thenm.
  change 4 with (length [m; z; t; W]) at 1 2 3 4 5.
  now rewrite !SourceSubstitution.subst_args_cancel_wk.
Qed.

Local Lemma body_typed Sigma Gamma variance side E T a V h :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma E star) -> derivable Sigma (j_tm Gamma T star) ->
  derivable Sigma (j_tm Gamma a (mapT T E)) -> derivable Sigma (j_tm Gamma V star) ->
  derivable Sigma (j_tm Gamma h (mapT V T)) ->
  let J := restricted_chi_left variance side E T a V h in
  let L := Lsg variance side T E a in
  let frame := sg_ctx (entries J) in
  derivable Sigma (j_ctx (frame ++ Gamma)) ->
  derivable Sigma (j_tm (frame ++ Gamma) (body variance side E T a V h) (mapT (v 3) (wk 4 (gen L 0)))).
Proof.
  intros registry E_type T_type a_type V_type h_type J L frame ctx.
  assert (frame_width : length frame = 4)
    by (unfold frame, J, restricted_chi_left; rewrite ChiSourceChange.left_chi_shape, sg_ctx_length; reflexivity).
  pose proof (weaken_typed_term_aligned Sigma Gamma frame E star registry ctx E_type) as e.
  pose proof (weaken_typed_term_aligned Sigma Gamma frame T star registry ctx T_type) as t.
  pose proof (weaken_typed_term_aligned Sigma Gamma frame a (mapT T E) registry ctx a_type) as a'.
  pose proof (weaken_typed_term_aligned Sigma Gamma frame V star registry ctx V_type) as v'.
  pose proof (weaken_typed_term_aligned Sigma Gamma frame h (mapT V T) registry ctx h_type) as h'.
  rewrite frame_width in e, t, a', v', h'.
  pose proof (variables_of_weakened_telescope Sigma Gamma frame [] ctx) as values.
  change (derivable Sigma (j_args (frame ++ Gamma) (vs 0 (length frame))
    (sub_ctx (shift_variables (length frame)) frame))) in values.
  rewrite frame_width in values. change (vs 0 4) with [v 0; v 1; v 2; v 3] in values.
  assert (J_shape : Sg Last (entries J) = J)
    by (unfold J, restricted_chi_left; now rewrite ChiSourceChange.left_chi_shape).
  unfold frame in values.
  rewrite <- (weakened_operation_signature_context Last 4 (entries J)) in values
    by (unfold J, restricted_chi_left; apply identity_chi_left_operations).
  rewrite J_shape in values.
  assert (J_wk : wk_sg 4 J = restricted_chi_left variance side (wk 4 E) (wk 4 T) (wk 4 a) (wk 4 V) (wk 4 h)).
  { unfold J, restricted_chi_left. rewrite ConeSubstitution.wk_sg_as_sub, lsg_substitution, PasteSubstitution.subst_thenm.
    now rewrite <- !SourceSubstitution.wk_as_sub. }
  rewrite J_wk in values.
  pose proof (restricted_lift_typed Sigma (frame ++ Gamma) variance side (wk 4 E) (wk 4 T) (wk 4 a)
    (wk 4 V) (wk 4 h) (v 3) (v 2) (v 1) (v 0) registry e t a' v' h' values) as body_type.
  assert (L_wk : wk_sg 4 L = Lsg variance side (wk 4 T) (wk 4 E) (wk 4 a)).
  { unfold L. rewrite ConeSubstitution.wk_sg_as_sub, lsg_substitution.
    now rewrite <- !SourceSubstitution.wk_as_sub. }
  change (wk 4 (gen L 0)) with (gen (wk_sg 4 L) 0). now rewrite L_wk.
Qed.

Definition chi_left_restriction_naturality variance side E T a V h W t z m :=
  let J := restricted_chi_left variance side E T a V h in let L := Lsg variance side T E a in
  let args := [m; z; t; W] in
  natural_last_map J args (gens J) (lifts J args 4) (gen L 0) (body variance side E T a V h).

Theorem chi_left_restriction_naturality_typed Sigma Gamma variance side E T a V h W t z m :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma E star) -> derivable Sigma (j_tm Gamma T star) ->
  derivable Sigma (j_tm Gamma a (mapT T E)) -> derivable Sigma (j_tm Gamma V star) ->
  derivable Sigma (j_tm Gamma h (mapT V T)) ->
  let J := restricted_chi_left variance side E T a V h in let L := Lsg variance side T E a in
  let args := [m; z; t; W] in
  derivable Sigma (j_args Gamma args (sg_ctx (entries J))) ->
  derivable Sigma (j_tm Gamma (chi_left_restriction_naturality variance side E T a V h W t z m)
    (eqm W (gen L 0) (thenm W (gen J 0) (gen L 0) (lft J args 0) (chi_left_restriction variance side E T a V h))
      (chi_left_restricted_lift variance side E T a V h W t z m))).
Proof.
  intros registry E_type T_type a_type V_type h_type J L args cone.
  pose proof (restricted_lift_typed Sigma Gamma variance side E T a V h W t z m registry
    E_type T_type a_type V_type h_type cone) as image.
  destruct (Logic.proj1 (maps_formation_iff Sigma Gamma [W] (gen L 0))
    (Logic.proj2 (term_presupposition _ _ _ _ registry image))) as (_ & L_type & _).
  pose proof (thenm_typed Sigma Gamma V T E h a V_type T_type E_type h_type a_type) as endpoint_type.
  pose proof (lax_comma_signature_formed Sigma Gamma variance side V E (thenm V T E h a)
    registry V_type E_type endpoint_type) as signed.
  change (signature_over Sigma Gamma Last (entries J)) in signed.
  pose proof ((Logic.proj1 (signature_over_iff _ _ _ _)) signed) as signature.
  pose proof (Forall_inv (Forall_inv_tail signature)) as formed.
  pose proof (body_typed Sigma Gamma variance side E T a V h registry E_type T_type a_type V_type h_type formed) as relative.
  set (later := ChiLeftInverse.left_fields variance side E V (thenm V T E h a)).
  assert (shape : Sg Last (later ++ [carrier]) = J) by apply ChiLeftInverse.left_carrier_shape.
  pose proof (last_relative_map_naturality later Sigma Gamma args (gen L 0) (body variance side E T a V h) registry)
    as natural.
  rewrite shape in natural.
  assert (width_J : sg_size J = 4) by (unfold J, restricted_chi_left; rewrite ChiSourceChange.left_chi_shape; reflexivity).
  assert (width_mor : sg_mor J = 4) by (unfold J, restricted_chi_left; rewrite ChiSourceChange.left_chi_shape; reflexivity).
  rewrite width_J, width_mor in natural.
  pose proof (identity_chi_left_operations variance side E V (thenm V T E h a)) as ops. fold J in ops.
  assert (term : derivable Sigma (j_tm Gamma (chi_left_restriction_naturality variance side E T a V h W t z m)
    (eqm W (gen L 0)
      (thenm W (gen J 0) (gen L 0) (lft J args 0) ((body variance side E T a V h)[! gens J]))
      ((body variance side E T a V h)[! args])))).
  { unfold chi_left_restriction_naturality. fold J args.
    apply natural; try assumption.
    change (derivable Sigma (j_tm Gamma ((body variance side E T a V h)[! [m; z; t; W]]) (mapT W (gen L 0)))).
    now rewrite body_at. }
  assert (known : gens J = [gen J 3; gen J 2; gen J 1; gen J 0]) by (unfold gens; now rewrite width_J).
  rewrite known in term. unfold args in term. rewrite !body_at in term.
  exact term.
Qed.
