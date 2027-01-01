(* Right unrestriction evaluated on a canonical lift into the coordinate pullback. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import FibrationSubstitution FibrationUnaryWhiskering JudgmentPresentations MorphismTelescopeFormation
  PullbackConeUniqueness PullbackFormation Presupposition ResidualFormation ResultTypeFormation PullbackMorphismFormation RenamingSound SourceSubstitution TermFormation TypedRenaming.
From CaTTExp.Derived Require Import ChiConeStructures ChiForwardNaturality ChiRestrictionEquation ChiRightCoordinate
  ChiRightRestrictionPoint ChiRightUnrestriction ChiRightUnrestrictionOfMap ChiRightUnrestrictionOfMapSubstitution ChiRightUnrestrictionCongruence
  LastMapNaturality LastRelativeMapNaturality.
Import ListNotations.

Section Pullback.
Context (variance : sign) (side : side) (E X p T u u' ell V h : tm).
Local Abbreviation R := (Rsg variance side E X p T u u' ell).
Local Abbreviation U := (gen R 0).
Local Abbreviation pi := (gen R 1).
Local Abbreviation H := (restricted_chi_right variance side E X p T u u' ell V h).
Local Definition D := pull_sg V U T h pi.
Local Abbreviation D0 := (gen D 0).
Local Abbreviation w := (wk 4).
Local Abbreviation K := (sg_ctx (entries D)).
Local Abbreviation unrestrict := (right_unrestriction_of_map variance side E X p T u u' ell V h).
Local Definition body :=
  right_unrestriction_of_map variance side (w E) (w X) (w p) (w T) (w u) (w u') (w ell)
    (w V) (w h) (var 3) (var 2) (var 1) (var 0).
Definition right_unrestriction_pullback_map := unrestrict D0 (gen D 1) (gen D 2) (gen D 3).

Local Lemma body_at W t j coord : body[! [coord;j;t;W]] = unrestrict W t j coord.
Proof.
  unfold body. rewrite right_unrestriction_of_map_substitution.
  now rewrite !SourceSubstitution.subst_args_cancel_wk.
Qed.
Local Lemma body_gen : body[! gens D] = right_unrestriction_pullback_map.
Proof. change (body[! [gen D 3;gen D 2;gen D 1;D0]] = right_unrestriction_pullback_map). apply body_at. Qed.

Local Lemma body_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma E star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma p (mapT E X)) -> derivable Sigma (j_tm Gamma T star) ->
  derivable Sigma (j_tm Gamma u (mapT T E)) -> derivable Sigma (j_tm Gamma u' (mapT T E)) ->
  derivable Sigma (j_tm Gamma ell (arrv variance side T E u u')) ->
  derivable Sigma (j_tm Gamma V star) -> derivable Sigma (j_tm Gamma h (mapT V T)) ->
  derivable Sigma (j_ctx (K ++ Gamma)) ->
  derivable Sigma (j_tm (K ++ Gamma) body (mapT (var 3) (w (gen H 0)))).
Proof.
  intros registry E_type X_type p_type T_type u_type u'_type ell_type V_type h_type frame.
  pose proof (fun value A typed => weaken_typed_term_aligned Sigma Gamma K value A registry frame typed) as weaken.
  change (length K) with 4 in weaken.
  pose proof (weaken _ _ ell_type) as ell_frame.
  rewrite ChiRightUnrestrictionCongruence.wk_ty_as_sub, FibrationUnaryWhiskering.whisker_type_substitution in ell_frame.
  unfold MorphismTelescopeFormation.shift_variables in ell_frame. rewrite <- !wk_as_sub in ell_frame.
  assert (gen_w : forall i, w (gen R i) = gen (Rsg variance side (w E) (w X) (w p) (w T) (w u) (w u') (w ell)) i).
  { intro i. rewrite wk_as_sub. cbn [sub tr_tm]. fold sub_sg. rewrite rsg_substitution.
    now rewrite <- !wk_as_sub. }
  assert (carrier_w : w (gen H 0) =
    gen (restricted_chi_right variance side (w E) (w X) (w p) (w T) (w u) (w u') (w ell) (w V) (w h)) 0).
  { rewrite wk_as_sub. cbn [sub tr_tm]. fold sub_sg. rewrite restricted_chi_right_signature_substitution.
    now rewrite <- !wk_as_sub. }
  assert (W_frame : derivable Sigma (j_tm (K ++ Gamma) (var 3) star)).
  { change star with (wk_ty 4 star). apply variable_derivable; [exact frame|reflexivity]. }
  assert (t_frame : derivable Sigma (j_tm (K ++ Gamma) (var 2) (mapT (var 3) (w V)))).
  { replace (w V) with (wk 3 (wk 1 V)) by now rewrite wk_add.
    apply (variable_derivable Sigma _ 2 (mapT (var 0) (wk 1 V))); [exact frame|reflexivity]. }
  assert (j_frame : derivable Sigma (j_tm (K ++ Gamma) (var 1) (mapT (var 3) (w U)))).
  { replace (w U) with (wk 2 (wk 2 U)) by now rewrite wk_add.
    apply (variable_derivable Sigma _ 1 (mapT (var 1) (wk 2 U))); [exact frame|reflexivity]. }
  assert (coord_frame : derivable Sigma (j_tm (K ++ Gamma) (var 0)
    (eqm (var 3) (w T) (thenm (var 3) (w V) (w T) (var 2) (w h))
      (thenm (var 3) (w U) (w T) (var 1) (w pi))))).
  { replace (w T) with (wk 1 (wk 3 T)) by now rewrite wk_add.
    replace (w V) with (wk 1 (wk 3 V)) by now rewrite wk_add.
    replace (w U) with (wk 1 (wk 3 U)) by now rewrite wk_add.
    replace (w h) with (wk 1 (wk 3 h)) by now rewrite wk_add.
    replace (w pi) with (wk 1 (wk 3 pi)) by now rewrite wk_add.
    change (derivable Sigma (j_tm (K ++ Gamma) (var 0) (wk_ty 1
      (eqm (var 2) (wk 3 T) (thenm (var 2) (wk 3 V) (wk 3 T) (var 1) (wk 3 h))
        (thenm (var 2) (wk 3 U) (wk 3 T) (var 0) (wk 3 pi)))))).
    apply variable_derivable; [exact frame|reflexivity]. }
  rewrite carrier_w. unfold body.
  refine (right_unrestriction_of_map_typed variance side (w E) (w X) (w p) (w T) (w u) (w u') (w ell)
    (w V) (w h) (var 3) (var 2) (var 1) Sigma (K ++ Gamma) (var 0)
    registry (weaken _ _ E_type) (weaken _ _ X_type) (weaken _ _ p_type) (weaken _ _ T_type)
    (weaken _ _ u_type) (weaken _ _ u'_type) ell_frame (weaken _ _ V_type) W_frame
    (weaken _ _ h_type) t_frame _ _).
  - now rewrite <- gen_w.
  - unfold ChiRightUnrestrictionOfMap.original_coordinate. now rewrite <- !gen_w.
Qed.

Definition right_unrestriction_pullback_eval W t j coord :=
  let args := [coord;j;t;W] in
  natural_last_map D args (gens D) (lifts D args 4) (gen H 0) body.

Theorem right_unrestriction_pullback_eval_typed Sigma Gamma W t j coord :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma E star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma p (mapT E X)) -> derivable Sigma (j_tm Gamma T star) ->
  derivable Sigma (j_tm Gamma u (mapT T E)) -> derivable Sigma (j_tm Gamma u' (mapT T E)) ->
  derivable Sigma (j_tm Gamma ell (arrv variance side T E u u')) ->
  derivable Sigma (j_tm Gamma V star) -> derivable Sigma (j_tm Gamma h (mapT V T)) ->
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma t (mapT W V)) ->
  derivable Sigma (j_tm Gamma j (mapT W U)) ->
  derivable Sigma (j_tm Gamma coord (eqm W T (thenm W V T t h) (thenm W U T j pi))) ->
  derivable Sigma (j_tm Gamma (right_unrestriction_pullback_eval W t j coord)
    (eqm W (gen H 0)
      (thenm W D0 (gen H 0) (into_pull V U T h pi W t j coord) right_unrestriction_pullback_map)
      (unrestrict W t j coord))).
Proof.
  intros registry E_type X_type p_type T_type u_type u'_type ell_type V_type h_type W_type t_type j_type coord_type.
  destruct (chi_right_structure Sigma Gamma variance side E X p T u u' ell
    registry E_type X_type p_type T_type u_type u'_type ell_type) as (signed_R & _).
  pose proof (right_coordinate_typed variance side E X p T u u' ell Sigma Gamma signed_R) as pi_type.
  pose proof (ChiRightUnrestrictionOfMap.generated_cone_typed variance side E X p T u u' ell
    Sigma Gamma signed_R) as fields_R.
  pose proof (ChiRightUnrestrictionOfMap.generated_carrier_typed variance side E X p T u u' ell
    Sigma Gamma fields_R) as U_type.
  pose proof (into_pull_typed Sigma Gamma V U T h pi W t j coord
    registry V_type U_type T_type h_type pi_type W_type t_type j_type coord_type) as into.
  destruct (pullback_cone_lift_inputs_typed V U T h pi W t j coord Sigma Gamma into)
    as (signed_D & fields_D).
  pose proof (Forall_inv (Forall_inv_tail (Logic.proj1 (signature_over_iff Sigma Gamma Last (entries D)) signed_D)))
    as frame.
  pose proof (right_unrestriction_of_map_typed variance side E X p T u u' ell V h W t j Sigma Gamma coord
    registry E_type X_type p_type T_type u_type u'_type ell_type V_type W_type h_type t_type j_type coord_type) as at_point.
  destruct (Logic.proj1 (maps_formation_iff Sigma Gamma [W] (gen H 0))
    (Logic.proj2 (term_presupposition _ _ _ _ registry at_point))) as (_ & H_type & _).
  assert (shape : Sg Last (firstn 3 (entries D) ++ [carrier]) = D) by reflexivity.
  pose proof (last_relative_map_naturality (firstn 3 (entries D)) Sigma Gamma [coord;j;t;W] (gen H 0) body registry)
    as natural.
  cbv zeta in natural. rewrite shape in natural.
  rewrite body_at, body_gen in natural.
  exact (natural (pullback_operation_entries V U T h pi) signed_D fields_D H_type at_point
    (body_typed Sigma Gamma registry E_type X_type p_type T_type u_type u'_type ell_type V_type h_type frame)).
Qed.
End Pullback.
