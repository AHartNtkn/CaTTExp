From CaTTExp.Derived Require Import ChiRightEquationTransport.
(* Read the top field transported by total-coordinate contraction as an explicit equation. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ContractionReflexivityTyping ConeSubstitution EqualityTelescopeFormation FibrationUnaryWhiskering RenamingSound
  ContractionReflexivityTyping PasteSubstitution Presupposition ProductProjectionTyping RenamingSound ResultTypeFormation SelfPullSubstitution
  SourceSubstitution TermFormation UnaryMapEquations UnaryWhiskeringEquations.
From CaTTExp.Derived Require Import ChiConeStructures ChiRightConeRebase ChiRightUnrestriction ChiRightConeTopChange ChiRightUnrestrictionCongruence ChiRightTotalEquationExplicit
  ChiRightTotalRebase ChiRightTotalRebaseUnit ChiRightTotalEquationReflexive ChiRightUnrestrictionPathCongruence ChiTransportedEquationReflexivity
  EqualityMapCongruence.
Import ListNotations.
Local Abbreviation w := (wk 2).
Local Abbreviation v := var.

Local Lemma equation_chain_from_paths Sigma Gamma variance side W X a b x y c d f e e' :
  let A := arrv variance side W X a b in
  let B := eqT A x y in
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma a (mapT W X)) -> derivable Sigma (j_tm Gamma b (mapT W X)) ->
  derivable Sigma (j_tm Gamma e (eqT B c d)) -> derivable Sigma (j_tm Gamma e' (eqT B d f)) ->
  derivable Sigma (j_tm Gamma (ChiTransportedEquationReflexivity.equation_chain variance side W X a b x y c d f e e')
    (eqT B c f)).
Proof.
  intros A B registry W_type X_type a_type b_type h h'.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry h)) as formed.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry h')) as formed'.
  destruct variance, side;
    destruct (typed_cell_endpoints _ _ _ _ _ _ _ formed) as (c_type & d_type);
    destruct (typed_cell_endpoints _ _ _ _ _ _ _ formed') as (_ & f_type);
    pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry d_type)) as eq_formed;
    destruct (typed_cell_endpoints _ _ _ _ _ _ _ eq_formed) as (x_type & y_type);
    lazymatch goal with
    | |- derivable _ (j_tm _ (ChiTransportedEquationReflexivity.equation_chain ?sgn ?sd _ _ _ _ _ _ _ _ _ _ _) _) =>
      exact (ChiTransportedEquationReflexivity.equation_chain_typed Sigma Gamma sgn sd W X a b x y c d f e e'
        W_type X_type a_type b_type x_type y_type c_type d_type f_type h h')
    end.
Qed.

Section Readout.
Context (variance : sign) (side : side) (E X p T u u' ell W t z m k r : tm).
Local Abbreviation A := (mapT W E).
Local Abbreviation a := (thenm W T E t u).
Local Abbreviation b := (thenm W T E t u').
Local Abbreviation prefix := (pre_lift_cell variance side W T E t u u' ell).
Local Abbreviation pref := (post_lift_cell variance side W E X a b prefix p).
Local Abbreviation m_type := (arrv variance side W E a z).
Local Abbreviation k_type := (right_cone_base_type variance side E X p T u' W t z).
Local Abbreviation r_type := (right_cone_comparison_type variance side E X p T u u' ell W t z m k).
Local Abbreviation rebased := (right_total_rebased_equation variance side E X p T u u' ell W t z m k r).
Local Abbreviation rebased_w := (right_total_rebased_equation variance side (w E) (w X) (w p) (w T) (w u) (w u')
  (w ell) (w W) (w t) (w z) (w m) (w k) (w r)).
Local Abbreviation explicit := (right_total_equation_explicit variance side W E X p a b z).
Local Abbreviation explicit_w := (right_total_equation_explicit variance side (w W) (w E) (w X) (w p) (w a) (w b) (w z)).
Local Abbreviation top := (ChiRightTotalRebase.top variance side E X p T u u' ell W t z m k).
Local Abbreviation eq_body := (ChiRightTotalRebase.motive variance side E X p T u u' ell W t z m k).
Local Abbreviation center := (ChiRightTotalRebase.at_point variance side E X p T u u' ell W t z m k r).
Local Abbreviation beta := (ChiRightTotalRebase.base_path variance side E X p T u u' ell W t z m k r).
Local Abbreviation I := (reflT A z).
Local Definition compare_motive := eqT eq_body (rebased_w (v 1) (v 0)) (explicit_w (v 1) (v 0) (w prefix) (w m) (w k) (w r)).
Local Definition compare_point :=
  ChiTransportedEquationReflexivity.equation_chain variance side W X (thenm W E X a p) (thenm W E X z p)
    (ChiRightConeRebase.image variance side W E X p a z (right_total_first_moved variance side W E a z z I m))
    (ChiRightConeRebase.composite variance side W E X p a b z pref (right_total_second_moved variance side W E X p b z z I k))
    (rebased z I) center (explicit z I prefix m k r) beta
    (explicit_total_reflexive_comparison variance side W E X p a b z prefix m k r).
Definition right_total_equation_explicit_readout B q :=
  con (ordinary_motive (ePt true 1 A z)) compare_motive compare_point [q;B].
Definition right_total_equation_explicit_readout_type B q :=
  eqT (top B q) (rebased B q) (explicit B q prefix m k r).
Local Lemma compare_motive_instance B q : (compare_motive[^ [q;B]]) = right_total_equation_explicit_readout_type B q.
Proof.
  unfold compare_motive, right_total_equation_explicit_readout_type. rewrite subst_eqT,
    ChiRightTotalRebase.motive_instance, ChiRightTotalRebase.rebased_equation_substitution,
    right_total_equation_explicit_substitution.
  now rewrite !SourceSubstitution.subst_args_cancel_wk.
Qed.

Theorem right_total_equation_explicit_readout_typed Sigma Gamma B q :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma E star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma p (mapT E X)) -> derivable Sigma (j_tm Gamma T star) ->
  derivable Sigma (j_tm Gamma u (mapT T E)) -> derivable Sigma (j_tm Gamma u' (mapT T E)) ->
  derivable Sigma (j_tm Gamma ell (arrv variance side T E u u')) ->
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma t (mapT W T)) ->
  derivable Sigma (j_tm Gamma z A) -> derivable Sigma (j_tm Gamma m m_type) ->
  derivable Sigma (j_tm Gamma k k_type) -> derivable Sigma (j_tm Gamma r r_type) ->
  derivable Sigma (j_tm Gamma B A) -> derivable Sigma (j_tm Gamma q (eqm W E z B)) ->
  derivable Sigma (j_tm Gamma (right_total_equation_explicit_readout B q) (right_total_equation_explicit_readout_type B q)).
Proof.
  intros registry E_type X_type p_type T_type u_type u'_type ell_type W_type t_type z_type m_typed k_typed r_typed B_type q_type.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry z_type)) as A_type.
  assert (gap : side_holds (s_gap Eq 1 A)) by (split; [discriminate|apply Nat.le_refl]).
  pose proof (ChiRightTotalRebase.frame_motive_typed Sigma Gamma variance side E X p T u u' ell W t z m k r
    registry E_type X_type p_type T_type u_type u'_type ell_type W_type t_type z_type m_typed k_typed r_typed)
    as eq_motive.
  pose proof (ChiRightUnrestrictionPathCongruence.maps_equality_frame_typed Sigma Gamma W E z
    registry A_type z_type gap) as (frame & new_z & path).
  set (D := equality_path_frame true 1 A z).
  set (F := D ++ Gamma).
  fold F in frame, new_z, path, eq_motive.
  pose proof (fun x C typed => weaken_typed_term_aligned Sigma Gamma D x C registry frame typed) as weaken.
  pose proof (weaken E star E_type) as e_w.
  pose proof (weaken X star X_type) as x_w.
  pose proof (weaken p (mapT E X) p_type) as p_w.
  pose proof (weaken T star T_type) as T_w.
  pose proof (weaken W star W_type) as W_w.
  pose proof (weaken t (mapT W T) t_type) as t_w.
  pose proof (weaken u (mapT T E) u_type) as u_w.
  pose proof (weaken u' (mapT T E) u'_type) as u'_w.
  pose proof (weaken ell (arrv variance side T E u u') ell_type) as ell_w.
  pose proof (weaken z A z_type) as z_w.
  pose proof (weaken m m_type m_typed) as m_w.
  pose proof (weaken k k_type k_typed) as k_w.
  pose proof (weaken r r_type r_typed) as r_w.
  assert (width : length D = 2) by reflexivity.
  rewrite width in e_w, x_w, p_w, T_w, W_w, t_w, u_w, u'_w, ell_w, z_w, m_w, k_w, r_w.
  rewrite ChiRightUnrestrictionCongruence.wk_ty_as_sub, FibrationUnaryWhiskering.whisker_type_substitution in ell_w, m_w.
  rewrite ChiRightUnrestrictionCongruence.wk_ty_as_sub, right_cone_base_type_substitution in k_w.
  rewrite ChiRightUnrestrictionCongruence.wk_ty_as_sub, right_cone_comparison_type_substitution in r_w.
  unfold MorphismTelescopeFormation.shift_variables in ell_w, m_w, k_w, r_w.
  rewrite <- !wk_as_sub in ell_w, m_w, k_w, r_w.
  assert (a_shape : w a = thenm (w W) (w T) (w E) (w t) (w u)).
  { rewrite !wk_as_sub, subst_thenm. reflexivity. }
  assert (b_shape : w b = thenm (w W) (w T) (w E) (w t) (w u')).
  { rewrite !wk_as_sub, subst_thenm. reflexivity. }
  rewrite a_shape in m_w.
  pose proof (thenm_typed Sigma F (w W) (w T) (w E) (w t) (w u) W_w T_w e_w t_w u_w) as aw.
  pose proof (thenm_typed Sigma F (w W) (w T) (w E) (w t) (w u') W_w T_w e_w t_w u'_w) as bw.
  pose proof (pre_lift_cell_typed Sigma F variance side (w W) (w T) (w E) (w t) (w u) (w u') (w ell)
    registry W_w T_w e_w t_w u_w u'_w ell_w) as prefix_w.
  assert (prefix_shape : w prefix = pre_lift_cell variance side (w W) (w T) (w E) (w t) (w u) (w u') (w ell)).
  { rewrite !wk_as_sub, UnaryWhiskeringEquations.pre_lift_cell_substitution. reflexivity. }
  assert (k_weakened : derivable Sigma (j_tm F (w k)
    (right_cone_base_type variance side (w E) (w X) (w p) (w T) (w u') (w W) (w t) (w z)))).
  { rewrite !wk_as_sub. rewrite !wk_as_sub in k_w. exact k_w. }
  assert (r_weakened : derivable Sigma (j_tm F (w r)
    (right_cone_comparison_type variance side (w E) (w X) (w p) (w T) (w u) (w u') (w ell) (w W) (w t)
      (w z) (w m) (w k)))).
  { rewrite !wk_as_sub. rewrite !wk_as_sub in r_w. exact r_w. }
  pose proof (ChiRightTotalRebase.equation_at Sigma F variance side (w E) (w X) (w p) (w T) (w u) (w u') (w ell)
    (w W) (w t) (w z) (w m) (w k) (w r) registry e_w x_w p_w T_w u_w u'_w ell_w W_w t_w z_w m_w k_weakened r_weakened
    (v 1) (v 0) new_z path) as rebased_formed.
  rewrite ChiRightEquationTransport.right_comparison_shape in r_weakened.
  pose proof (right_total_equation_explicit_typed Sigma F variance side (w W) (w E) (w X) (w p)
    (thenm (w W) (w T) (w E) (w t) (w u)) (thenm (w W) (w T) (w E) (w t) (w u'))
    (w z) (v 1) (v 0) _ (w m) (w k) (w r)
    registry W_w e_w x_w p_w aw bw z_w new_z path prefix_w m_w k_weakened r_weakened) as explicit_formed.
  unfold ChiRightTotalRebase.top in rebased_formed.
  assert (mot : derivable Sigma (j_ty F compare_motive)).
  {
    unfold compare_motive.
    rewrite a_shape, b_shape, prefix_shape.
    unfold ChiRightTotalRebase.motive. cbv zeta.
    eapply equality_type_formation_at_last_gap.
    - exact eq_motive.
    - exact rebased_formed.
    - rewrite ChiRightEquationTransport.right_comparison_shape. exact explicit_formed.
  }
  pose proof (ChiRightTotalRebase.beta_typed Sigma Gamma variance side E X p T u u' ell W t z m k r
    registry E_type X_type p_type T_type u_type u'_type ell_type W_type t_type z_type m_typed k_typed r_typed) as beta_type.
  pose proof (thenm_typed Sigma Gamma W T E t u W_type T_type E_type t_type u_type) as a_type.
  pose proof (thenm_typed Sigma Gamma W T E t u' W_type T_type E_type t_type u'_type) as b_type.
  pose proof (pre_lift_cell_typed Sigma Gamma variance side W T E t u u' ell registry W_type T_type E_type
    t_type u_type u'_type ell_type) as prefix_type.
  rewrite ChiRightEquationTransport.right_comparison_shape in r_typed.
  pose proof (explicit_total_reflexive_comparison_typed variance side W E X p a b z prefix m k r Sigma Gamma
    registry W_type E_type X_type p_type a_type b_type z_type prefix_type m_typed k_typed r_typed) as explicit_beta.
  pose proof (thenm_typed Sigma Gamma W E X a p W_type E_type X_type a_type p_type) as on_a.
  pose proof (thenm_typed Sigma Gamma W E X z p W_type E_type X_type z_type p_type) as on_z.
  unfold ChiRightTotalRebase.top in beta_type.
  rewrite ChiRightEquationTransport.right_comparison_shape in beta_type.
  assert (point : derivable Sigma (j_tm Gamma compare_point (compare_motive[^ [I;z]]))).
  {
    rewrite compare_motive_instance.
    unfold compare_point, right_total_equation_explicit_readout_type, ChiRightTotalRebase.top.
    rewrite ChiRightEquationTransport.right_comparison_shape.
    lazymatch goal with
    | |- derivable _ (j_tm _ (ChiTransportedEquationReflexivity.equation_chain ?sgn ?sd
        ?W ?X ?a ?z ?x ?y ?f ?g ?j ?e ?e') _) =>
      exact (equation_chain_from_paths Sigma Gamma sgn sd W X a z x y f g j e e'
        registry W_type X_type on_a on_z beta_type explicit_beta)
    end.
  }
  unfold right_total_equation_explicit_readout.
  rewrite <- compare_motive_instance.
  apply equality_path_eliminate_typed; try eassumption.
  - destruct variance, side; discriminate.
Qed.
End Readout.
