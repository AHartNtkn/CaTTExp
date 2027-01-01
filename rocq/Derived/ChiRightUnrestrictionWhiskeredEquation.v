From CaTTExp.Facts Require Import DirectedArrowPrecomposition.
(* Vary the pre-whiskered equation while keeping the lower right-cone fields fixed. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ConeSubstitution ContractionReflexivityTyping DirectedArrowEquality
  FibrationSubstitution FibrationUnaryWhiskering JudgmentPresentations LaxCommaProjectionTransport
  LiftArrowTransformEquations LiftCarrierFormation MorphismTelescopeFormation PasteSubstitution
  Presupposition PullbackLiftTotalArrow RenamingSound ResidualFormation ResultTypeFormation
  SelfPullDataSubstitution SourceSubstitution SubstitutionJudgment TermFormation TypedRenaming
  UnaryArrowTransport UnaryWhiskeringEquations UnaryWhiskeringInterchange.
From CaTTExp.Derived Require Import ChiConeStructures ChiForwardNaturality ChiLeftRestriction
  ChiRestrictionBoundary ChiRestrictionEquation ChiRestrictionTermSubstitution ChiRightConePrecomposition
  ChiRightConePrecompositionInput ChiRightConePrecompositionSubstitution ChiRightConeRebase
  ChiRightConeTopChange ChiRightConeTyping ChiRightUnrestriction
  ChiRightUnrestrictionCoordinateCongruence ChiRightUnrestrictionOfMapSubstitution ChiSourceChange
  EqualityMapCongruence.

(* Ambient substitutions commute with precomposition of right cone fields. *)
Module InputSubstitution.
Import ListNotations.
Module Cone := ChiRightConePrecompositionInput.

Local Lemma directed_pair_substitution f variance side W U X j a b c m k :
  sub f (precompose_directed_pair variance side W U X j a b c m k) =
  precompose_directed_pair variance side (sub f W) (sub f U) (sub f X) (sub f j) (sub f a) (sub f b) (sub f c) (sub f m) (sub f k).
Proof. reflexivity. Qed.

Local Lemma directed_transport_substitution f variance side W X a b c A B C left middle right old_m old_p old_k m p compared moved_m moved_p :
  sub f (precompose_directed_transport variance side W X a b c A B C left middle right old_m old_p old_k m p compared moved_m moved_p) =
  precompose_directed_transport variance side (sub f W) (sub f X) (sub f a) (sub f b) (sub f c) (sub f A) (sub f B) (sub f C) (sub f left) (sub f middle) (sub f right) (sub f old_m) (sub f old_p) (sub f old_k) (sub f m) (sub f p) (sub f compared) (sub f moved_m) (sub f moved_p).
Proof. reflexivity. Qed.

Local Lemma interchange_substitution f variance side W U E X j a b m p :
  sub f (lift_arrow_whiskering_interchange variance side W U E X j a b m p) =
  lift_arrow_whiskering_interchange variance side (sub f W) (sub f U) (sub f E) (sub f X) (sub f j) (sub f a) (sub f b) (sub f m) (sub f p).
Proof. destruct variance; reflexivity. Qed.

Local Lemma comparison_syntax_substitution f variance side W U E X T j p u u' ell s z m k r :
  sub f (Cone.pulled_comparison_from variance side W U E X T j p u u' ell s z m k r) =
  Cone.pulled_comparison_from variance side (sub f W) (sub f U) (sub f E) (sub f X) (sub f T)
    (sub f j) (sub f p) (sub f u) (sub f u') (sub f ell) (sub f s) (sub f z) (sub f m) (sub f k) (sub f r).
Proof.
  unfold Cone.pulled_comparison_from, directed_arrow_equality_chain, directed_arrow_equality_reverse.
  rewrite !ChiRightConePrecompositionSubstitution.chain_substitution, !directed_pair_substitution, subst_reflT,
    FibrationUnaryWhiskering.whisker_type_substitution.
  unfold Cone.lifted_m, Cone.lifted_composed, Cone.paired, Cone.composed, Cone.lifted_prefix, Cone.nested_k,
    Cone.pulled_base, Cone.base, Cone.a, Cone.b, Cone.post_m, Cone.post_prefix, Cone.prefix.
  change DirectedArrowPrecomposition.seq_ with ChiRightConeRebase.prefix_compose.
  rewrite !UnaryWhiskeringEquations.pre_lift_cell_substitution, !ChiRightConeRebase.prefix_compose_substitution.
  rewrite !UnaryWhiskeringEquations.post_lift_cell_substitution,
    !UnaryWhiskeringEquations.pre_lift_cell_substitution, !subst_thenm.
  unfold Cone.a, Cone.b.
  now rewrite !UnaryWhiskeringEquations.post_lift_cell_substitution, !UnaryWhiskeringEquations.pre_lift_cell_substitution, !subst_thenm.
Qed.

Lemma precomposed_right_equation_from_whiskered_substitution f variance side W U E X T j p u u' ell s z m k r :
  sub f (precomposed_right_equation_from_whiskered variance side W U E X T j p u u' ell s z m k r) =
  precomposed_right_equation_from_whiskered variance side (sub f W) (sub f U) (sub f E) (sub f X) (sub f T)
    (sub f j) (sub f p) (sub f u) (sub f u') (sub f ell) (sub f s) (sub f z) (sub f m) (sub f k) (sub f r).
Proof.
  unfold precomposed_right_equation_from_whiskered, Cone.pulled_equation_from.
  rewrite cone_comparison_substitution, directed_transport_substitution,
    comparison_syntax_substitution, !interchange_substitution.
  unfold Cone.pulled_k, Cone.nested_k, Cone.post_pulled_m, Cone.post_pulled_prefix, Cone.lifted_m, Cone.lifted_prefix,
    Cone.pulled_prefix, Cone.pulled_m, Cone.pulled, Cone.pulled_base, Cone.flat_base, Cone.boundary, Cone.base,
    Cone.a, Cone.b, Cone.post_m, Cone.post_prefix, Cone.prefix.
  rewrite !move_arrow_substitution, !UnaryWhiskeringEquations.pre_lift_cell_substitution.
  rewrite !UnaryWhiskeringEquations.post_lift_cell_substitution.
  rewrite !UnaryWhiskeringEquations.pre_lift_cell_substitution.
  unfold Cone.pulled, Cone.a, Cone.b.
  now rewrite !subst_assoc3, !subst_thenm.
Qed.
End InputSubstitution.

Import InputSubstitution.
Import ListNotations.
Module Input := ChiRightConePrecompositionInput.
Module Cone := ChiRightConePrecomposition.
Local Abbreviation v := var.

Definition right_whiskered_equation_type variance side W U E X T j p u u' ell s z m k :=
  eqT (arrv variance side W X
    (Input.pulled_base W U E X j p (Input.a U E T u s)) (Input.pulled_base W U E X j p z))
    (Input.lifted_m variance side W U E X T j p u s z m)
    (Input.lifted_composed variance side W U E X T j p u u' ell s z k).

Definition right_unrestriction_from_whiskered_equation variance side W U E X T j p u u' ell V h t s coordinate z m k e :=
  right_unrestriction_at_cone variance side W E X p T u u' ell V h t (thenm W U T j s) coordinate
    (Cone.precomposed_right_total W U E j z)
    (Cone.precomposed_right_first variance side W U E T j u s z m)
    (Cone.precomposed_right_second variance side W U E X T j p u' s z k)
    (Input.precomposed_right_equation_from_whiskered variance side W U E X T j p u u' ell s z m k e).

Lemma right_unrestriction_from_whiskered_equation_substitution f variance side W U E X T j p u u' ell V h t s coordinate z m k e :
  sub f (right_unrestriction_from_whiskered_equation variance side W U E X T j p u u' ell V h t s coordinate z m k e) =
  right_unrestriction_from_whiskered_equation variance side (sub f W) (sub f U) (sub f E) (sub f X) (sub f T)
    (sub f j) (sub f p) (sub f u) (sub f u') (sub f ell) (sub f V) (sub f h) (sub f t) (sub f s) (sub f coordinate)
    (sub f z) (sub f m) (sub f k) (sub f e).
Proof.
  unfold right_unrestriction_from_whiskered_equation, Cone.precomposed_right_total, Cone.pulled.
  now rewrite right_unrestriction_at_cone_substitution,
    precomposed_right_first_substitution, precomposed_right_second_substitution,
    precomposed_right_equation_from_whiskered_substitution, !subst_thenm.
Qed.

Theorem right_unrestriction_from_whiskered_equation_typed Sigma Gamma variance side W U E X T j p u u' ell V h t s coordinate z m k e :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma U star) ->
  derivable Sigma (j_tm Gamma E star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma T star) -> derivable Sigma (j_tm Gamma V star) ->
  derivable Sigma (j_tm Gamma j (mapT W U)) -> derivable Sigma (j_tm Gamma h (mapT V T)) ->
  derivable Sigma (j_tm Gamma p (mapT E X)) -> derivable Sigma (j_tm Gamma u (mapT T E)) ->
  derivable Sigma (j_tm Gamma u' (mapT T E)) ->
  derivable Sigma (j_tm Gamma ell (arrv variance side T E u u')) ->
  derivable Sigma (j_tm Gamma t (mapT W V)) ->
  derivable Sigma (j_tm Gamma coordinate (eqm W T (thenm W V T t h) (thenm W U T j s))) ->
  derivable Sigma (j_args Gamma [k;m;z;s;U] (skipn 1 (sg_ctx (entries (Rsg variance side E X p T u u' ell))))) ->
  derivable Sigma (j_tm Gamma e (right_whiskered_equation_type variance side W U E X T j p u u' ell s z m k)) ->
  derivable Sigma (j_tm Gamma
    (right_unrestriction_from_whiskered_equation variance side W U E X T j p u u' ell V h t s coordinate z m k e)
    (mapT W (gen (restricted_chi_right variance side E X p T u u' ell V h) 0))).
Proof.
  intros registry W_type U_type E_type X_type T_type V_type j_type h_type p_type u_type u'_type
    ell_type t_type coordinate_type target equation.
  unfold right_whiskered_equation_type in equation.
  pose proof (precomposed_right_fields_from_whiskered_typed variance side W U E X T j p u u' ell s z m k Sigma Gamma e
    registry W_type U_type E_type X_type T_type j_type p_type u_type u'_type ell_type target equation) as fields.
  assert (first_shape :
    Input.precomposed_right_first variance side W U E T j u s z m =
    Cone.precomposed_right_first variance side W U E T j u s z m).
  { unfold Input.precomposed_right_first, Cone.precomposed_right_first,
      Input.pulled_m, Cone.pulled_m, Input.a, Cone.a, Input.pulled, Cone.pulled. reflexivity. }
  assert (second_shape :
    Input.precomposed_right_second variance side W U E X T j p u' s z k =
    Cone.precomposed_right_second variance side W U E X T j p u' s z k).
  { unfold Input.precomposed_right_second, Cone.precomposed_right_second, Input.pulled_k, Cone.pulled_k,
      Input.nested_k, Cone.nested_k, Input.b, Cone.b, Input.base, Cone.base,
      Input.pulled_base, Cone.pulled_base, Input.flat_base, Cone.flat_base,
      Input.pulled, Cone.pulled, Input.boundary, Cone.boundary. reflexivity. }
  unfold Input.precomposed_right_fields_from_whiskered in fields.
  rewrite first_shape, second_shape in fields.
  unfold right_unrestriction_from_whiskered_equation.
  eapply right_unrestriction_at_cone_typed; eassumption.
Qed.

Local Lemma right_whiskered_equation_type_substitution f variance side W U E X T j p u u' ell s z m k :
  sub_ty f (right_whiskered_equation_type variance side W U E X T j p u u' ell s z m k) =
  right_whiskered_equation_type variance side (sub f W) (sub f U) (sub f E) (sub f X) (sub f T)
    (sub f j) (sub f p) (sub f u) (sub f u') (sub f ell) (sub f s) (sub f z) (sub f m) (sub f k).
Proof.
  unfold right_whiskered_equation_type, Input.lifted_m, Input.lifted_composed, Input.pulled_base, Input.base,
    Input.a, Input.b, Input.post_m, Input.composed, Input.post_prefix, Input.prefix.
  change DirectedArrowPrecomposition.seq_ with ChiRightConeRebase.prefix_compose.
  now rewrite subst_eqT, FibrationUnaryWhiskering.whisker_type_substitution,
    !UnaryWhiskeringEquations.pre_lift_cell_substitution, !ChiRightConeRebase.prefix_compose_substitution,
    !UnaryWhiskeringEquations.post_lift_cell_substitution, !UnaryWhiskeringEquations.pre_lift_cell_substitution,
    !subst_thenm.
Qed.

Section Congruence.
Context (variance : sign) (side : side) (W U E X T j p u u' ell V h t s coordinate z m k : tm).
Local Abbreviation H := (restricted_chi_right variance side E X p T u u' ell V h).
Local Abbreviation A := (right_whiskered_equation_type variance side W U E X T j p u u' ell s z m k).
Local Abbreviation cone := (right_unrestriction_from_whiskered_equation variance side W U E X T j p u u' ell V h t s coordinate z m k).
Local Abbreviation w := (wk 1).
Local Definition body :=
  right_unrestriction_from_whiskered_equation variance side (w W) (w U) (w E) (w X) (w T)
    (w j) (w p) (w u) (w u') (w ell) (w V) (w h) (w t) (w s) (w coordinate) (w z) (w m) (w k) (v 0).
Local Lemma body_instance x : body[! [x]] = cone x.
Proof.
  unfold body. rewrite right_unrestriction_from_whiskered_equation_substitution.
  now rewrite !SourceSubstitution.subst_args_cancel_wk.
Qed.

Definition right_unrestriction_whiskered_equation_congruence x y e :=
  map_path_congruence true (gap_at side) W (gen H 0) A body x y e.

Theorem right_unrestriction_whiskered_equation_congruence_typed Sigma Gamma x y e :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma U star) ->
  derivable Sigma (j_tm Gamma E star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma T star) -> derivable Sigma (j_tm Gamma V star) ->
  derivable Sigma (j_tm Gamma j (mapT W U)) -> derivable Sigma (j_tm Gamma h (mapT V T)) ->
  derivable Sigma (j_tm Gamma p (mapT E X)) -> derivable Sigma (j_tm Gamma u (mapT T E)) ->
  derivable Sigma (j_tm Gamma u' (mapT T E)) ->
  derivable Sigma (j_tm Gamma ell (arrv variance side T E u u')) ->
  derivable Sigma (j_tm Gamma t (mapT W V)) ->
  derivable Sigma (j_tm Gamma coordinate (eqm W T (thenm W V T t h) (thenm W U T j s))) ->
  derivable Sigma (j_args Gamma [k;m;z;s;U] (skipn 1 (sg_ctx (entries (Rsg variance side E X p T u u' ell))))) ->
  derivable Sigma (j_tm Gamma x A) -> derivable Sigma (j_tm Gamma y A) ->
  derivable Sigma (j_tm Gamma e (eqT A x y)) ->
  derivable Sigma (j_tm Gamma (right_unrestriction_whiskered_equation_congruence x y e) (eqm W (gen H 0) (cone x) (cone y))).
Proof.
  intros registry W_type U_type E_type X_type T_type V_type j_type h_type p_type u_type u'_type
    ell_type t_type coordinate_type target x_type y_type e_type.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry x_type)) as A_type.
  pose proof (reflexivity_context_extend Sigma Gamma A A_type) as extended.
  pose proof (fun t B typed => weaken_typed_term_aligned Sigma Gamma [A] t B registry extended typed) as weaken.
  assert (A_shift : wk_ty 1 A = right_whiskered_equation_type variance side (w W) (w U) (w E) (w X) (w T)
    (w j) (w p) (w u) (w u') (w ell) (w s) (w z) (w m) (w k)).
  { unfold wk_ty. rewrite (ren_ty_as_sub (Nat.add 1)), right_whiskered_equation_type_substitution.
    now rewrite <- !wk_as_sub. }
  assert (bound : derivable Sigma (j_tm (A :: Gamma) (v 0)
    (right_whiskered_equation_type variance side (w W) (w U) (w E) (w X) (w T)
      (w j) (w p) (w u) (w u') (w ell) (w s) (w z) (w m) (w k)))).
  { rewrite <- A_shift. now apply variable_derivable. }
  pose proof (weaken W star W_type) as ww.
  pose proof (weaken U star U_type) as uu.
  pose proof (weaken E star E_type) as ee.
  pose proof (weaken X star X_type) as xx.
  pose proof (weaken T star T_type) as tt.
  pose proof (weaken V star V_type) as vv.
  pose proof (weaken j (mapT W U) j_type) as jj.
  pose proof (weaken h (mapT V T) h_type) as hh.
  pose proof (weaken p (mapT E X) p_type) as pp.
  pose proof (weaken u (mapT T E) u_type) as u1.
  pose proof (weaken u' (mapT T E) u'_type) as u2.
  assert (el : derivable Sigma (j_tm (A :: Gamma) (w ell) (arrv variance side (w T) (w E) (w u) (w u')))).
  { destruct variance; exact (weaken ell _ ell_type). }
  pose proof (weaken t (mapT W V) t_type) as t0.
  assert (coord : derivable Sigma (j_tm (A :: Gamma) (w coordinate)
    (eqm (w W) (w T) (thenm (w W) (w V) (w T) (w t) (w h)) (thenm (w W) (w U) (w T) (w j) (w s))))).
  { exact (weaken coordinate _ coordinate_type). }
  assert (target_w : derivable Sigma (j_args (A :: Gamma) [w k;w m;w z;w s;w U]
    (skipn 1 (sg_ctx (entries (Rsg variance side (w E) (w X) (w p) (w T) (w u) (w u') (w ell))))))).
  { rewrite right_cone_context_shape in target.
    apply arguments_ext_iff in target as [left_fields k_type].
    rewrite right_cone_base_type_substitution in k_type.
    change 4 with (length [m;z;s;U]) in k_type at 1 2 3 4 5.
    rewrite !SourceSubstitution.subst_args_cancel_wk in k_type.
    destruct (read_left_cone Sigma Gamma variance side E T u U s z m left_fields) as (_ & s_type & z_type & m_type).
    pose proof (weaken s _ s_type) as s_w.
    pose proof (weaken z _ z_type) as z_w.
    assert (m_w : derivable Sigma (j_tm (A :: Gamma) (w m)
      (arrv variance side (w U) (w E) (thenm (w U) (w T) (w E) (w s) (w u)) (w z)))).
    { destruct variance; exact (weaken m _ m_type). }
    assert (k_w : derivable Sigma (j_tm (A :: Gamma) (w k)
      (right_cone_base_type variance side (w E) (w X) (w p) (w T) (w u') (w U) (w s) (w z)))).
    { destruct variance; exact (weaken k _ k_type). }
    pose proof (ChiSourceChange.chi_into_left_typed Sigma (A :: Gamma) variance side (w E) (w T) (w u)
      (w U) (w s) (w z) (w m) registry ee tt u1 uu s_w z_w m_w) as left_lift.
    apply term_derivation_iff in left_lift as (rows & rule & checked).
    destruct (lift_rule_inputs _ _ _ _ _ _ _ rule checked) as (_ & _ & _ & source).
    now apply right_cone_tail_args. }
  pose proof (right_unrestriction_from_whiskered_equation_typed Sigma (A :: Gamma) variance side (w W) (w U)
    (w E) (w X) (w T) (w j) (w p) (w u) (w u') (w ell) (w V) (w h) (w t) (w s) (w coordinate)
    (w z) (w m) (w k) (v 0) registry ww uu ee xx tt vv jj hh pp u1 u2 el t0 coord target_w bound)
    as typed_body.
  pose proof (right_unrestriction_from_whiskered_equation_typed Sigma Gamma variance side W U E X T j p u u' ell
    V h t s coordinate z m k x registry W_type U_type E_type X_type T_type V_type j_type h_type p_type
    u_type u'_type ell_type t_type coordinate_type target x_type) as typed_x.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry typed_x)) as map_type.
  apply maps_formation_iff in map_type as (_ & H_type & _).
  assert (gap : side_holds (s_gap Eq (gap_at side) A)) by apply ChiRightConeTopChange.comparison_gap.
  assert (path : equality_path_type true (gap_at side) A x y = eqT A x y) by apply ChiRightConeTopChange.comparison_path.
  assert (H_shift : gen (restricted_chi_right variance side (w E) (w X) (w p) (w T) (w u) (w u') (w ell)
    (w V) (w h)) 0 = w (gen H 0)).
  { rewrite !wk_as_sub.
    change (gen (restricted_chi_right variance side (sub (shift_variables 1) E) (sub (shift_variables 1) X)
      (sub (shift_variables 1) p) (sub (shift_variables 1) T) (sub (shift_variables 1) u) (sub (shift_variables 1) u')
      (sub (shift_variables 1) ell) (sub (shift_variables 1) V) (sub (shift_variables 1) h)) 0 =
      gen (sub_sg (shift_variables 1) H) 0).
    now rewrite restricted_chi_right_signature_substitution. }
  rewrite H_shift in typed_body.
  pose proof (map_path_congruence_typed Sigma Gamma true (gap_at side) W (gen H 0) A body x y e
    registry W_type H_type A_type gap typed_body x_type y_type ltac:(now rewrite path)) as result.
  now rewrite !body_instance in result.
Qed.
End Congruence.
