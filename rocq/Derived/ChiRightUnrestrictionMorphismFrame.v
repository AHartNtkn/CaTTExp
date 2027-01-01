(* Read unrestriction along the generic ordinary morphism of the right cone. *)
From Stdlib Require Import Lia.
From CaTTExp.Kernel Require Import Judgments Scope.
From CaTTExp.Facts Require Import CheckedSignaturePrefixes CompleteSubstitution ConePartsSubstitution ConeSubstitution FibrationSubstitution FibrationUnaryWhiskering JudgmentPresentations
  MorphismContextSubstitution RuleWidths OrdinaryLastLiftFormation SignatureScope
  RecordedMorphismSources RecordedSignatureSyntax PullConeSubstitution RenamingSound RenamingSyntax ResultTypeFormation ScopePremises Substitution
  EqualityTelescopeFormation LaxCommaTransport MorphismPrefixFormation MorphismTelescopeFormation OrdinaryMorphismFormation Presupposition ProductProjectionTyping SourceSubstitution SubstitutionJudgment
  TermFormation PasteSubstitution TypedRenaming UnaryArrowTransport UnaryMapEquations.
From CaTTExp.Derived Require Import ChiConeStructures ChiForwardNaturality ChiRestrictionEquation ChiRightRestrictionPoint ChiRightCanonicalCoordinate ChiRightConeTopChange ChiRightConeTyping ChiRightRestrictionNaturality
  ChiRightUnrestriction ChiLeftCoordinateIdentity ChiRightUnrestrictionCongruence ChiRightUnrestrictionWhiskeredEquation ChiRightUpperLiftComponents ChiRightUpperMorphismReadout
  ChiSourceChange ChiTransportedEquationReturn LastCarrierTopCarriedSubstitution LastFrameMorphismVariables UnaryDirectedTransport.
Import ListNotations.
Local Abbreviation v := var.

Local Lemma whiskered_left_endpoint Sigma Gamma variance side W X a b x y l r :
  derivable Sigma (j_ty Gamma (eqT (eqT (arrv variance side W X a b) x y) l r)) ->
  derivable Sigma (j_tm Gamma l (eqT (arrv variance side W X a b) x y)).
Proof. destruct variance, side; intros formed; exact (Logic.proj1 (typed_cell_endpoints _ _ _ _ _ _ _ formed)). Qed.

Section Frame.
Context (variance : sign) (side : side) (E X p T u u' ell V h W t s z m k r : tm).
Local Abbreviation R := (Rsg variance side E X p T u u' ell).
Local Abbreviation args := [r;k;m;z;s;W].
Local Abbreviation F := (morphism_frame R args).
Local Abbreviation w := (wk 12).
Local Abbreviation Q := (Rsg variance side (w E) (w X) (w p) (w T) (w u) (w u') (w ell)).
Local Abbreviation target := [v 6;v 7;v 8;v 9;v 10;v 11].
Local Abbreviation prefix := [v 0;v 1;v 2;v 3;v 4;v 5].
Local Abbreviation input := [v 1;v 2;v 3;v 4;v 5].
Local Abbreviation low := [v 7;v 8;v 9;v 10;v 11].
Local Abbreviation from := (thenm (w W) (v 11) (w T) (v 5) (v 10)).
Local Abbreviation to := (w s).
Local Abbreviation coord := (ChiRightCanonicalCoordinate.canonical_in_frame T W s).
Local Abbreviation outer := (reverse_map_equality (w W) (w T) from to coord).
Local Abbreviation carried := (carried_ (part_at Q [w r;w k;w m;w z;w s;w W] 5) (input ++ low)).
Local Abbreviation equation_type := (right_whiskered_equation_type variance side (w W) (v 11) (w E) (w X) (w T)
  (v 5) (w p) (w u) (w u') (w ell) (v 10) (v 9) (v 8) (v 7)).
Definition right_unrestriction_in_morphism_frame :=
  right_unrestriction_from_whiskered_equation variance side (w W) (v 11) (w E) (w X) (w T) (v 5)
    (w p) (w u) (w u') (w ell) (w V) (w h) (w t) (v 10) outer (v 9) (v 8) (v 7) carried.
Local Lemma frame_signature : wk_sg 12 R = Q.
Proof. now rewrite ConeSubstitution.wk_sg_as_sub, rsg_substitution, <- !wk_as_sub. Qed.

Local Lemma right_unrestriction_morphism_frame_instance h5 h4 h3 h2 h1 h0 s5 s4 s3 s2 s1 s0 :
  let inputs := [h5;h4;h3;h2;h1;h0;s5;s4;s3;s2;s1;s0] in
  let coord_image := unary_map_span W T (carried_ (ChiLeftCoordinateIdentity.part T W s) [h0;s0])
    (thenm W s0 T h0 s1) s h1 (drop_ (ChiLeftCoordinateIdentity.part T W s) [h0;s0]) in
  right_unrestriction_in_morphism_frame[! inputs] =
  right_unrestriction_from_whiskered_equation variance side W s0 E X T h0 p u u' ell V h t s1
    (reverse_map_equality W T (thenm W s0 T h0 s1) s coord_image) s2 s3 s4
    (carried_ (part_at R args 5) [h4;h3;h2;h1;h0;s4;s3;s2;s1;s0]).
Proof.
  cbv zeta. unfold right_unrestriction_in_morphism_frame.
  rewrite right_unrestriction_from_whiskered_equation_substitution, reverse_map_equality_substitution, subst_thenm.
  unfold ChiRightCanonicalCoordinate.canonical_in_frame; cbv zeta.
  change (unary_map_span _ _ _ _ _ _ _) with
    (map_span (w W) (w T) (carried_ (ChiLeftCoordinateIdentity.part (w T) (w W) (w s)) [v 5;v 11])
      (thenm (w W) (v 11) (w T) (v 5) (v 10)) (w s) (v 4)
      (drop_ (ChiLeftCoordinateIdentity.part (w T) (w W) (w s)) [v 5;v 11])) at 1.
  rewrite map_span_substitution, subst_thenm.
  rewrite (carried_substitution _ _ _ (ChiRightCanonicalCoordinate.first_part_substitution _ _ _ _)).
  rewrite (drop_substitution _ _ _ (ChiRightCanonicalCoordinate.first_part_substitution _ _ _ _)).
  assert (carried_image :
    (carried_ (part_at Q [w r;w k;w m;w z;w s;w W] 5) (input ++ low))[!
      [h5;h4;h3;h2;h1;h0;s5;s4;s3;s2;s1;s0]] =
    carried_ (part_at R args 5) [h4;h3;h2;h1;h0;s4;s3;s2;s1;s0]).
  {
    set (ins := [h5;h4;h3;h2;h1;h0;s5;s4;s3;s2;s1;s0]).
    set (upper := ChiRightUpperLiftComponents.upper variance side (w E) (w X) (w p) (w T) (w u) (w u')).
    set (typ := ChiRightUpperLiftComponents.r_type variance side (w E) (w X) (w p) (w T) (w u) (w u') (w ell)).
    assert (Q_shape : Q = Sg Last (field typ [Some 1] :: upper)).
    { unfold typ, upper. rewrite right_cone_shape, ChiSourceChange.left_chi_shape. reflexivity. }
    assert (base : base_of (view typ) = Some ([v 4], wk 5 (w X))).
    { unfold typ, ChiRightUpperLiftComponents.r_type, right_cone_comparison_type. destruct variance, side; reflexivity. }
    assert (carrier : carrier_cone upper) by apply ChiRightUpperLiftComponents.upper_carrier.
    assert (placed : Forall (recorded_source_placement upper) (sources (atom_of typ [Some 1]))).
    { unfold atom_of, inputs. rewrite base. constructor; [|constructor].
      change (1 <= 5 /\ over_ctx 4 (v 4)). split; [lia|now exists (v 0)]. }
    pose proof (last_carrier_top_carried_substitution (at_ ins) (firstn 4 upper) typ (wk 5 (w X)) (w r)
      [w k;w m;w z;w s;w W] (input ++ low) carrier base placed eq_refl) as action.
    change (((carried_ (part_at (Sg Last (field typ [Some 1] :: upper))
      [w r;w k;w m;w z;w s;w W] 5) (input ++ low))[!ins]) =
      carried_ (part_at (sub_sg (at_ ins) (Sg Last (field typ [Some 1] :: upper)))
        (sub_args (at_ ins) (wks 12 args)) 5) (sub_args (at_ ins) (input ++ low))) in action.
    rewrite <- Q_shape, <- frame_signature in action.
    assert (sub_signature : sub_sg (at_ ins) (wk_sg 12 R) = R).
    { pose proof (instantiate_weakened_telescope_term 12 ins (gen R 0) eq_refl) as same.
      change (gen (sub_sg (at_ ins) (wk_sg 12 R)) 0 = gen R 0) in same.
      exact (f_equal (fun t => match t with gen P _ => P | _ => R end) same). }
    rewrite sub_signature in action. unfold wks in action.
    rewrite instantiate_weakened_telescope_arguments in action by reflexivity.
    rewrite frame_signature in action. exact action.
  }
  rewrite carried_image.
  cbn [sub_args map app]. now rewrite !SourceSubstitution.subst_args_cancel_wk.
Qed.

Theorem right_unrestriction_in_morphism_frame_typed Sigma Gamma :
  definitions_ok Sigma ->
  signature_over Sigma Gamma Last (entries R) ->
  derivable Sigma (j_args Gamma args (sg_ctx (entries R))) ->
  derivable Sigma (j_ctx (F ++ Gamma)) ->
  derivable Sigma (j_tm Gamma E star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma p (mapT E X)) ->
  derivable Sigma (j_tm Gamma T star) -> derivable Sigma (j_tm Gamma u (mapT T E)) ->
  derivable Sigma (j_tm Gamma u' (mapT T E)) ->
  derivable Sigma (j_tm Gamma ell (arrv variance side T E u u')) ->
  derivable Sigma (j_tm Gamma V star) -> derivable Sigma (j_tm Gamma h (mapT V T)) ->
  derivable Sigma (j_tm Gamma t (mapT W V)) ->
  derivable Sigma (j_tm (F ++ Gamma) (v 5) (mapT (w W) (v 11))) ->
  w s = thenm (w W) (w V) (w T) (w t) (w h) ->
  derivable Sigma (j_tm (F ++ Gamma) right_unrestriction_in_morphism_frame
    (mapT (w W) (gen (restricted_chi_right variance side (w E) (w X) (w p) (w T) (w u) (w u') (w ell) (w V) (w h)) 0))).
Proof.
  intros registry signature fields frame E_type X_type p_type T_type u_type u'_type ell_type V_type h_type t_type j_type anchor.
  destruct (read_right_cone Sigma Gamma variance side E X p T u u' ell W s z m k r fields) as (left & _).
  destruct (read_left_cone Sigma Gamma variance side E T u W s z m left) as (W_type & s_type & _).
  destruct (ChiRightRestrictionNaturality.right_cone_widths variance side E X p T u u' ell) as (size & mors).
  assert (width : length F = 12) by (now rewrite morphism_frame_width, size, mors).
  pose proof (fun value A typed => weaken_typed_term_aligned Sigma Gamma F value A registry frame typed) as weak.
  rewrite width in weak.
  pose proof (last_frame_morphism_variables Sigma Gamma (entries R) args registry signature fields frame) as vars.
  change (derivable Sigma (j_args (F ++ Gamma) (vs (sg_mor R) (sg_size R))
    (sg_ctx (entries (wk_sg (sg_size R + sg_mor R) R)))) /\
    derivable Sigma (j_args (F ++ Gamma) (vs 0 (sg_mor R)) (mor_ctx (wk_sg (sg_size R + sg_mor R) R)
      (wks (sg_size R + sg_mor R) args) (vs (sg_mor R) (sg_size R))
      (one_mor Last (entries (wk_sg (sg_size R + sg_mor R) R)) (wks (sg_size R + sg_mor R) args))))) in vars.
  rewrite size, mors in vars. change (6 + 6) with 12 in vars. rewrite frame_signature in vars.
  change (derivable Sigma (j_args (F ++ Gamma) target (sg_ctx (entries Q))) /\
    derivable Sigma (j_args (F ++ Gamma) prefix (mor_ctx Q [w r;w k;w m;w z;w s;w W] target
      (one_mor Last (entries Q) [w r;w k;w m;w z;w s;w W])))) in vars.
  destruct vars as [target_type prefix_type].
  destruct (read_right_cone Sigma (F ++ Gamma) variance side (w E) (w X) (w p) (w T) (w u) (w u') (w ell)
    (v 11) (v 10) (v 9) (v 8) (v 7) (v 6) target_type) as (target_left & target_k & _).
  destruct (read_left_cone Sigma (F ++ Gamma) variance side (w E) (w T) (w u) (v 11) (v 10) (v 9) (v 8)
    target_left) as (carrier & target_coord & _).
  pose proof (ChiRightCanonicalCoordinate.canonical_frame_typed variance side E X p T u u' ell W s z m k r
    Sigma Gamma registry frame (weak _ _ W_type) (weak _ _ T_type) (weak _ _ s_type)
    carrier j_type target_coord) as beta.
  pose proof (thenm_typed Sigma (F ++ Gamma) (w W) (v 11) (w T) (v 5) (v 10)
    (weak _ _ W_type) carrier (weak _ _ T_type) j_type target_coord) as projected.
  pose proof (reverse_map_equality_typed Sigma (F ++ Gamma) (w W) (w T) from to coord
    (weak _ _ W_type) (weak _ _ T_type) projected (weak _ _ s_type) beta) as outer_type.
  assert (outer_typed : derivable Sigma (j_tm (F ++ Gamma) outer
    (eqm (w W) (w T) (thenm (w W) (w V) (w T) (w t) (w h)) from))).
  { rewrite <- anchor. exact outer_type. }
  pose proof (formed_signature_placement_in_any Sigma Gamma Last (entries R) signature) as placed.
  destruct (any_signature_entries _ placed) as (base & base_placed).
  apply signature_over_iff in signature as checks.
  destruct (CheckedSignaturePrefixes.checked_signature_scopes Sigma Gamma Last (entries R) registry placed (Forall_inv_tail checks))
    as (scope & context).
  destruct (morphism_signature_weakening (length Gamma) 12 Last (entries R) AnySignature base_placed scope context)
    as (pQ & sQ & cQ).
  change (all_entries AnySignature [] [] (PlacesAmbientFrame.place_base (shift_variables 12) [] base)
    (entries (wk_sg 12 R))) in pQ.
  change (scoped_sg (12 + length Gamma) (wk_sg 12 R)) in sQ.
  change (scoped_ctx (12 + length Gamma) (sg_ctx (entries (wk_sg 12 R)))) in cQ.
  rewrite frame_signature in pQ, sQ, cQ.
  replace (12 + length Gamma) with (length (F ++ Gamma)) in sQ, cQ by now rewrite length_app, width.
  assert (shifted_args : derivable Sigma (j_args (F ++ Gamma) [w r;w k;w m;w z;w s;w W] (sg_ctx (entries Q)))).
  {
    pose proof (weaken_relative_arguments Sigma Gamma F args (sg_ctx (entries R)) registry frame fields)
      as weakened.
    rewrite width in weakened.
    rewrite <- frame_signature.
    change (derivable Sigma (j_args (F ++ Gamma) (wks 12 args) (sg_ctx (entries (wk_sg 12 (Sg Last (entries R))))))).
    rewrite (weakened_operation_signature_context Last 12 (entries R)) by apply right_cone_operations.
    exact weakened.
  }
  assert (morsQ : sg_mor Q = 6).
  { apply (Logic.proj2 (ChiRightRestrictionNaturality.right_cone_widths variance side
      (w E) (w X) (w p) (w T) (w u) (w u') (w ell))). }
  pose proof (morphism_prefix_suffix Q [w r;w k;w m;w z;w s;w W] target
    (one_mor Last (entries Q) [w r;w k;w m;w z;w s;w W]) (sg_mor Q) (Nat.le_refl _)) as all_components.
  rewrite Nat.sub_diag in all_components.
  cbn [skipn] in all_components.
  rewrite all_components, morsQ in prefix_type.
  pose proof (typed_morphism_prefix_at Sigma (F ++ Gamma) AnySignature _ Last (entries Q)
    [w r;w k;w m;w z;w s;w W] target (one_mor Last (entries Q) [w r;w k;w m;w z;w s;w W]) prefix 6 5
    pQ sQ cQ ltac:(reflexivity) ltac:(reflexivity) (one_mor_length _ _ _) ltac:(lia)
    ltac:(change (6 <= sg_mor Q); rewrite morsQ; lia) prefix_type) as equation.
  change (derivable Sigma (j_tm (F ++ Gamma) (v 0)
    (mor_ty Last (entries Q) 5 [w r;w k;w m;w z;w s;w W] target input
      (one_mor Last (entries Q) [w r;w k;w m;w z;w s;w W])))) in equation.
  rewrite right_upper_morphism_readout in equation.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry equation)) as equation_formed.
  assert (carried_type : derivable Sigma (j_tm (F ++ Gamma) carried equation_type)).
  { unfold right_upper_morphism_readout_type, ChiRightUpperMorphismReadout.equation_type, right_whiskered_equation_type in equation_formed.
    eapply whiskered_left_endpoint. exact equation_formed. }
  pose proof (weak _ _ ell_type) as shifted_ell.
  rewrite ChiTransportedEquationReturn.shifted_arrow in shifted_ell.
  unfold right_unrestriction_in_morphism_frame.
  pose proof (right_cone_tail_args Sigma (F ++ Gamma) variance side (w E) (w X) (w p) (w T)
    (w u) (w u') (w ell) (v 11) (v 10) (v 9) (v 8) (v 7) target_left target_k) as lower.
  exact (right_unrestriction_from_whiskered_equation_typed Sigma (F ++ Gamma) variance side (w W) (v 11)
    (w E) (w X) (w T) (v 5) (w p) (w u) (w u') (w ell) (w V) (w h) (w t) (v 10) outer (v 9) (v 8) (v 7)
    carried registry (weak _ _ W_type) carrier (weak _ _ E_type) (weak _ _ X_type) (weak _ _ T_type)
    (weak _ _ V_type) j_type (weak _ _ h_type) (weak _ _ p_type) (weak _ _ u_type) (weak _ _ u'_type)
    shifted_ell (weak _ _ t_type) outer_typed lower carried_type).
Qed.
End Frame.
