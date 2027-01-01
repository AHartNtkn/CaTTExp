(* Change the supplied coordinate path of an unrestriction lift. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ContractionReflexivityTyping ConeSubstitution FibrationSubstitution
  FibrationUnaryWhiskering PasteSubstitution Presupposition MorphismTelescopeFormation RenamingSound ResidualFormation ResultTypeFormation SelfPullSubstitution
  SourceSubstitution SubstitutionJudgment TermFormation TypedRenaming UnaryWhiskeringEquations.
From CaTTExp.Derived Require Import ChiConeStructures ChiRestrictionEquation ChiRightUnrestriction
  ChiRightUnrestrictionCongruence EqualityMapCongruence.
Import ListNotations.

Lemma right_unrestriction_at_cone_substitution f variance side W E X p T u u' ell V h t s coord z m k r :
  sub f (right_unrestriction_at_cone variance side W E X p T u u' ell V h t s coord z m k r) =
  right_unrestriction_at_cone variance side (sub f W) (sub f E) (sub f X) (sub f p) (sub f T)
    (sub f u) (sub f u') (sub f ell) (sub f V) (sub f h) (sub f t) (sub f s)
    (sub f coord) (sub f z) (sub f m) (sub f k) (sub f r).
Proof.
  unfold right_unrestriction_at_cone.
  rewrite unrestriction_at_prefix_substitution.
  unfold ChiRightUnrestriction.canonical_prefix, ChiRightUnrestriction.prefix_readout, ChiRightUnrestriction.prefix_template.
  reflexivity.
Qed.

Section Change.
Context (variance : sign) (side : side) (W E X p T u u' ell V h t s z m k r : tm).
Local Abbreviation H := (restricted_chi_right variance side E X p T u u' ell V h).
Local Abbreviation R := (Rsg variance side E X p T u u' ell).
Local Abbreviation A := (eqm W T (thenm W V T t h) s).
Local Abbreviation w := (wk 1).
Local Definition body_at coord :=
  right_unrestriction_at_cone variance side W E X p T u u' ell V h t s coord z m k r.
Local Definition body :=
  right_unrestriction_at_cone variance side (w W) (w E) (w X) (w p) (w T) (w u) (w u') (w ell)
    (w V) (w h) (w t) (w s) (var 0) (w z) (w m) (w k) (w r).
Local Lemma body_instance coord : body[! [coord]] = body_at coord.
Proof.
  unfold body, body_at. rewrite right_unrestriction_at_cone_substitution.
  change 1 with (length [coord]) at 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15 16.
  now rewrite !SourceSubstitution.subst_args_cancel_wk.
Qed.

Definition right_unrestriction_coordinate_congruence x y path :=
  map_path_congruence true 1 W (gen H 0) A body x y path.

Theorem right_unrestriction_coordinate_congruence_typed Sigma Gamma x y path :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma E star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma p (mapT E X)) -> derivable Sigma (j_tm Gamma T star) ->
  derivable Sigma (j_tm Gamma u (mapT T E)) -> derivable Sigma (j_tm Gamma u' (mapT T E)) ->
  derivable Sigma (j_tm Gamma ell (arrv variance side T E u u')) ->
  derivable Sigma (j_tm Gamma V star) -> derivable Sigma (j_tm Gamma h (mapT V T)) ->
  derivable Sigma (j_tm Gamma t (mapT W V)) ->
  derivable Sigma (j_args Gamma [r;k;m;z;s;W] (sg_ctx (entries R))) ->
  derivable Sigma (j_tm Gamma path (eqq W T (thenm W V T t h) s x y)) ->
  derivable Sigma (j_tm Gamma (right_unrestriction_coordinate_congruence x y path)
    (eqm W (gen H 0) (body_at x) (body_at y))).
Proof.
  intros registry E_type X_type p_type T_type u_type u'_type ell_type V_type h_type t_type fields compared.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry compared)) as formed.
  destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ formed) as (A_type & x_type & y_type & gap).
  pose proof (right_unrestriction_at_cone_typed variance side W E X p T u u' ell V h t s x z m k r Sigma Gamma
    registry E_type X_type p_type T_type u_type u'_type ell_type V_type h_type t_type x_type fields) as carrier.
  destruct (Logic.proj1 (maps_formation_iff Sigma Gamma [W] (gen H 0))
    (Logic.proj2 (term_presupposition _ _ _ _ registry carrier))) as (_ & H_type & W_sources).
  pose proof (Forall_inv W_sources) as W_type.
  pose proof (reflexivity_context_extend Sigma Gamma A A_type) as frame.
  pose proof (fun value A typed => weaken_typed_term_aligned Sigma Gamma [eqm W T (thenm W V T t h) s]
    value A registry frame typed) as weaken.
  cbn [length] in weaken.
  pose proof (weaken_relative_arguments Sigma Gamma [A] _ _ registry frame fields) as body_fields.
  cbn [app map length] in body_fields.
  rewrite ChiRightUnrestrictionCongruence.weakened_right_context in body_fields.
  assert (coordinate_variable : derivable Sigma (j_tm (A :: Gamma) (var 0) (wk_ty 1 A))).
  { apply variable_derivable; [exact frame|reflexivity]. }
  rewrite ChiRightUnrestrictionCongruence.wk_ty_as_sub, subst_eqm, subst_thenm in coordinate_variable.
  unfold shift_variables in coordinate_variable. rewrite <- !wk_as_sub in coordinate_variable.
  pose proof (weaken ell _ ell_type) as ell_w.
  rewrite ChiRightUnrestrictionCongruence.wk_ty_as_sub, FibrationUnaryWhiskering.whisker_type_substitution in ell_w.
  unfold shift_variables in ell_w. rewrite <- !wk_as_sub in ell_w.
  pose proof (right_unrestriction_at_cone_typed variance side (w W) (w E) (w X) (w p) (w T) (w u) (w u')
    (w ell) (w V) (w h) (w t) (w s) (var 0) (w z) (w m) (w k) (w r) Sigma (A :: Gamma)
    registry (weaken _ _ E_type) (weaken _ _ X_type) (weaken _ _ p_type) (weaken _ _ T_type)
    (weaken _ _ u_type) (weaken _ _ u'_type) ell_w (weaken _ _ V_type) (weaken _ _ h_type) (weaken _ _ t_type)
    coordinate_variable body_fields) as carrier_body.
  assert (weakened_carrier : w (gen H 0) =
    gen (restricted_chi_right variance side (w E) (w X) (w p) (w T) (w u) (w u') (w ell) (w V) (w h)) 0).
  { rewrite (wk_as_sub 1 (gen H 0)).
    change (gen (sub_sg (shift_variables 1) H) 0 =
      gen (restricted_chi_right variance side (w E) (w X) (w p) (w T) (w u) (w u') (w ell) (w V) (w h)) 0).
    unfold restricted_chi_right, ChiRestrictionEquation.restrict, ChiRestrictionEquation.arrow.
    rewrite rsg_substitution, !subst_thenm, UnaryWhiskeringEquations.pre_lift_cell_substitution.
    unfold shift_variables. now rewrite <- !wk_as_sub. }
  assert (body_type : derivable Sigma (j_tm (A :: Gamma) body (wk_ty 1 (mapT W (gen H 0))))).
  { rewrite ChiRightUnrestrictionCongruence.wk_ty_as_sub, SelfPullSubstitution.subst_mapT.
    unfold shift_variables. rewrite <- (wk_as_sub 1 W), <- (wk_as_sub 1 (gen H 0)), weakened_carrier.
    exact carrier_body. }
  pose proof (map_path_congruence_typed Sigma Gamma true 1 W (gen H 0) A body x y path
    registry W_type H_type A_type gap body_type x_type y_type compared) as result.
  now rewrite !body_instance in result.
Qed.
End Change.
