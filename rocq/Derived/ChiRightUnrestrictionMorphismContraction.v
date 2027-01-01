(* Reduce the universal unrestriction path to the identity ordinary morphism. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ConeSubstitution EqualityTelescopeFormation FibrationSubstitution
  JudgmentPresentations LaxCommaTransport OrdinaryMorphismFormation PlacesAmbientSyntax PasteSubstitution Presupposition ProductProjectionTyping
  ResultTypeFormation RenamingSound RuleWidths SelfPullSubstitution UnaryArrowTransport SourceSubstitution TermFormation TypedRenaming UnaryMapEquations.
From CaTTExp.Derived Require Import ChiConeStructures ChiForwardNaturality ChiRestrictionEquation
  ChiRightUnrestrictionCongruence ChiRightConeTopChange ChiRightFirstArrowReadout ChiRightRestrictionNaturality ChiRightRestrictionPoint ChiRightUnrestriction
  ChiLeftCoordinateIdentity ChiSourceChange ChiRightUnrestrictionMorphismFrame ChiRightUnrestrictionMorphismPoint ChiRightUnrestrictionMorphismPointAssembly ChiRightUnrestrictionCarriedEquation ChiRightUnrestrictionWhiskeredEquation ChiRightUnrestrictionOfMapSubstitution LastRelativeMapNaturality.
Import ListNotations.
Local Abbreviation v := var.

Section Contraction.
Context (variance : sign) (side : side) (E X p T u u' ell V h W t z m k r : tm).
Local Abbreviation s := (thenm W V T t h).
Local Abbreviation R := (Rsg variance side E X p T u u' ell).
Local Abbreviation args := [r;k;m;z;s;W].
Local Abbreviation F := (morphism_frame R args).
Local Abbreviation H := (restricted_chi_right variance side E X p T u u' ell V h).
Local Abbreviation w := (wk 12).
Local Abbreviation target := (gen H 0).
Local Abbreviation body := (right_unrestriction_in_morphism_frame variance side E X p T u u' ell V h W t s z m k r).
Local Definition returned :=
  right_unrestriction_at_cone variance side W E X p T u u' ell V h t s (reflT (mapT W T) s) z m k r.
Definition right_unrestriction_morphism_motive := eqm (w W) (w target) body (w returned).
Local Abbreviation M := right_unrestriction_morphism_motive.
Local Abbreviation at_point := (morphism_point R args).
Local Abbreviation at_lift := (lifts R args 6 ++ gens R).
Definition right_unrestriction_morphism_contraction point :=
  con (ordinary_motive (eMor R args)) M point at_lift.

Local Lemma right_morphism_point_instance :
  M[^at_point] = right_identity_unrestriction_point_type variance side E X p T u u' ell V h W t z m k r.
Proof.
  unfold right_unrestriction_morphism_motive. rewrite subst_eqm.
  assert (point : at_point =
    let ones := one_mor Last (entries R) args in
    [nth 0 ones (v 0);nth 1 ones (v 0);nth 2 ones (v 0);nth 3 ones (v 0);
     carried_one (ChiLeftCoordinateIdentity.part T W s);id_ob W;r;k;m;z;s;W]).
  {
    unfold morphism_point. change (dir_of R) with Last.
    set (ones := one_mor Last (entries R) args).
    assert (tail : skipn 4 ones =
      [carried_one (ChiLeftCoordinateIdentity.part T W s); id_ob W]).
    { unfold ones. rewrite right_cone_shape, ChiSourceChange.left_chi_shape. reflexivity. }
    destruct ones as [|b5 [|b4 [|b3 [|b2 tail_ones]]]]; try discriminate tail.
    now cbn [skipn] in tail; rewrite tail.
  }
  cbv zeta in point. rewrite point, !SourceSubstitution.subst_args_cancel_wk,
    ChiRightUnrestrictionMorphismFrame.right_unrestriction_morphism_frame_instance.
  unfold right_identity_unrestriction_point_type.
  unfold ChiRightUnrestrictionMorphismPointAssembly.returned, returned.
  reflexivity.
Qed.

Local Abbreviation U := (gen R 0).
Local Abbreviation pi := (gen R 1).
Local Abbreviation j := (lft R args 0).
Local Abbreviation beta := (right_first_arrow_coordinate_beta variance side E X p T u u' ell W s z m k r).
Local Abbreviation outer := (reverse_map_equality W T (thenm W U T j pi) s beta).
Local Definition evaluated :=
  right_unrestriction_from_whiskered_equation variance side W U E X T j p u u' ell V h t pi outer
    (gen R 2) (gen R 3) (gen R 4)
    (carried_ (part_at R args 5) (lifts R args 5 ++ [gen R 4;gen R 3;gen R 2;gen R 1;gen R 0])).
Local Lemma right_morphism_lift_instance :
  M[^at_lift] = eqm W target evaluated returned.
Proof.
  unfold right_unrestriction_morphism_motive. rewrite subst_eqm.
  destruct (ChiRightRestrictionNaturality.right_cone_widths variance side E X p T u u' ell) as (size & _).
  assert (generated : gens R = [gen R 5;gen R 4;gen R 3;gen R 2;gen R 1;gen R 0]).
  { unfold gens. now rewrite size. }
  unfold lifts. cbn [seq rev map app]. rewrite generated.
  rewrite ChiRightUnrestrictionMorphismFrame.right_unrestriction_morphism_frame_instance.
  rewrite !SourceSubstitution.subst_args_cancel_wk.
  unfold evaluated, right_first_arrow_coordinate_beta.
  assert (part_shape : LaxCommaTransport.part variance side T E u W s z m 1 = ChiLeftCoordinateIdentity.part T W s).
  { unfold LaxCommaTransport.part.
    change (part_at (Lsg variance side T E u) [m;z;s;W] 1 = ChiLeftCoordinateIdentity.part T W s).
    now rewrite ChiSourceChange.left_chi_shape. }
  rewrite part_shape.
  reflexivity.
Qed.

Theorem right_unrestriction_morphism_contraction_typed Sigma Gamma point :
  definitions_ok Sigma ->
  signature_over Sigma Gamma Last (entries R) ->
  derivable Sigma (j_args Gamma args (sg_ctx (entries R))) ->
  derivable Sigma (j_tm Gamma E star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma p (mapT E X)) ->
  derivable Sigma (j_tm Gamma T star) -> derivable Sigma (j_tm Gamma u (mapT T E)) ->
  derivable Sigma (j_tm Gamma u' (mapT T E)) ->
  derivable Sigma (j_tm Gamma ell (arrv variance side T E u u')) ->
  derivable Sigma (j_tm Gamma V star) -> derivable Sigma (j_tm Gamma h (mapT V T)) ->
  derivable Sigma (j_tm Gamma t (mapT W V)) ->
  derivable Sigma (j_tm Gamma point (M[^at_point])) ->
  derivable Sigma (j_tm Gamma (right_unrestriction_morphism_contraction point) (M[^at_lift])).
Proof.
  intros registry signature fields E_type X_type p_type T_type u_type u'_type ell_type V_type h_type t_type point_type.
  destruct (read_right_cone Sigma Gamma variance side E X p T u u' ell W s z m k r fields) as (left & _).
  destruct (read_left_cone Sigma Gamma variance side E T u W s z m left) as (W_type & s_type & _).
  destruct (right_cone_carrier_shape variance side E X p T u u' ell) as (shape & count).
  destruct (ChiRightRestrictionNaturality.right_cone_widths variance side E X p T u u' ell) as (size & mors).
  pose proof (LastRelativeMapNaturality.last_relative_map_frame_typed (firstn 5 (entries R)) Sigma Gamma args registry)
    as data.
  cbv zeta in data. rewrite shape, size, mors in data.
  destruct (data (right_cone_operations variance side E X p T u u' ell) signature fields)
    as (contract & actual & _ & carrier & j_type & _).
  pose proof (term_context _ _ _ _ carrier) as frame.
  pose proof (right_unrestriction_in_morphism_frame_typed variance side E X p T u u' ell V h W t s z m k r
    Sigma Gamma registry signature fields frame E_type X_type p_type T_type u_type u'_type ell_type V_type h_type
    t_type j_type) as body_type.
  assert (anchor : w s = thenm (w W) (w V) (w T) (w t) (w h)).
  { rewrite !wk_as_sub, subst_thenm. reflexivity. }
  specialize (body_type anchor).
  assert (target_shape : w target =
    gen (restricted_chi_right variance side (w E) (w X) (w p) (w T) (w u) (w u') (w ell) (w V) (w h)) 0).
  {
    rewrite !wk_as_sub.
    change (gen (sub_sg (fun i => var (12 + i)) H) 0 = gen (restricted_chi_right variance side (sub (fun i => var (12 + i)) E) (sub (fun i => var (12 + i)) X) (sub (fun i => var (12 + i)) p) (sub (fun i => var (12 + i)) T) (sub (fun i => var (12 + i)) u) (sub (fun i => var (12 + i)) u') (sub (fun i => var (12 + i)) ell) (sub (fun i => var (12 + i)) V) (sub (fun i => var (12 + i)) h)) 0).
    now rewrite restricted_chi_right_signature_substitution.
  }
  rewrite <- target_shape in body_type.
  assert (width : length F = 12) by (now rewrite morphism_frame_width, size, mors).
  pose proof (unary_map_refl_typed Sigma Gamma W T s W_type T_type s_type) as coordinate.
  pose proof (right_unrestriction_at_cone_typed variance side W E X p T u u' ell V h t s
    (reflT (mapT W T) s) z m k r Sigma Gamma registry E_type X_type p_type T_type u_type u'_type ell_type
    V_type h_type t_type coordinate fields) as return_type.
  fold returned in return_type.
  pose proof (weaken_typed_term_aligned Sigma Gamma F _ _ registry frame return_type) as returned_frame.
  rewrite width, ChiRightUnrestrictionCongruence.wk_ty_as_sub, SelfPullSubstitution.subst_mapT in returned_frame.
  unfold MorphismTelescopeFormation.shift_variables in returned_frame.
  rewrite <- !wk_as_sub in returned_frame.
  assert (formed : derivable Sigma (j_ty (F ++ Gamma) M)).
  {
    unfold right_unrestriction_morphism_motive.
    apply equality_type_formation_at_last_gap; [|exact body_type|exact returned_frame].
    exact (Logic.proj2 (term_presupposition _ _ _ _ registry body_type)).
  }
  assert (guard : displayed_natural R M no_families).
  {
    apply displayed_maps; [exact I| |].
    - change (Forall (over_ctx (total entry_size (dummies (sg_mor R) ++ entries R))) [w W]).
      rewrite total_entry_size_app, morphism_dummies_width, mors.
      change (total entry_size (entries R)) with (sg_size R). rewrite size.
      constructor; [now exists W|constructor].
    - apply cov_fixed, fixed_over. rewrite app_nil_r, total_entry_size_app, morphism_dummies_width, mors.
      change (total entry_size (entries R)) with (sg_size R). rewrite size.
      now exists target.
  }
  destruct (ordinary_morphism_contraction_rules Sigma Gamma R args M point contract formed guard point_type) as (_ & action).
  exact (action at_lift actual).
Qed.
End Contraction.
