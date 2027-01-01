(* Compare universal unrestriction with the pointwise base-directed return. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CanonicalCylinderPostcomposition CoherenceSound ContractionReflexivityTyping CylinderEvaluationPostcomposition
  Presupposition PullbackEndpointProjectionPasting PullbackLiftTotalArrow RunSound SubstitutionJudgment TermFormation
  UnaryArrowTransport FibrationUnaryWhiskering LaxCommaProjectionTransport ProductProjectionTyping
  PullbackConeCenterComputation ResultTypeFormation SelfPullSupportingCoherences SphereBridgeTyping UnaryMapEquations.
From CaTTExp.Derived Require Import ChiConeStructures ChiForwardNaturality ChiRestrictionCoordinates ChiRestrictionEquation
  ChiRightCanonicalCoordinate ChiRightConePrecomposition ChiRightFirstArrowReadout ChiRightFirstUniversalReturn
  ChiRightRestriction ChiRightRestrictionPoint ChiRightSecondPrecompositionAtCone ChiRightSecondPrecompositionReadout ChiRightUnrestriction
  ChiRightUnrestrictionPullbackUnit.
Import ListNotations.
Local Abbreviation v := var.
Local Abbreviation move := PullbackLiftTotalArrow.move_lift_leg.
Local Abbreviation chain := cylinder_endpoint_chain.
Local Abbreviation post := PullbackEndpointProjectionPasting.post_path.
Local Abbreviation inv := reverse_map_equality.

Section Return.
Context (variance : sign) (side : side) (W E X p a b d e f s l back total unit z m : tm).
Local Definition on x := thenm W E X x p.
Local Definition into_first := chain W E f a d s back.
Local Definition total_inverse := inv W E e b total.
Local Definition posted_source := post W E X p f d into_first.
Local Definition posted_unit := post W E X p e e (reflT (mapT W E) e).
Local Definition returned := move variance side W X (on d) (on e) (on f) (on e) posted_source posted_unit m.
Local Definition returned_rebased :=
  move variance side W X (on f) (on e) (on f) (on b)
    (reflT (mapT W X) (on f)) (post W E X p b e total_inverse) returned.
Local Definition plain_return :=
  move variance side W X (on a) (on b) (on f) (on b)
    (post W E X p f a (chain W E f a a s unit)) (post W E X p b b (reflT (mapT W E) b)) z.
Local Definition pulled := move variance side W X (on a) (on b) (on d) (on e)
  (post W E X p d a l) (post W E X p e b total) z.
Definition right_second_universal_return_type := eqT (arrv variance side W X (on f) (on b)) returned_rebased plain_return.
End Return.

Local Abbreviation paste3 := ChiRightSecondPrecompositionReadout.paste3.

Section EndpointPaths.
Context (W E X p : tm).
Local Abbreviation Xof x := (on W E X p x).
Local Abbreviation post_ a b c := (post W E X p a b c).
Local Definition return_source_type a d f s l back unit :=
  eqq W X (Xof f) (Xof a)
    (paste3 W X (Xof a) (Xof d) (Xof f) (Xof f)
      (post_ d a l) (post_ f d (chain W E f a d s back)) (reflT (mapT W X) (Xof f)))
    (post_ f a (chain W E f a a s unit)).
Local Definition return_target_type b e total :=
  eqq W X (Xof b) (Xof b)
    (paste3 W X (Xof b) (Xof e) (Xof e) (Xof b)
      (post_ e b total) (post_ e e (reflT (mapT W E) e)) (post_ b e (inv W E e b total)))
    (post_ b b (reflT (mapT W E) b)).
End EndpointPaths.

Local Definition source_parameters :=
  [star;star;star;mapT (v 1) (v 2);mapT (v 0) (v 1);mapT (v 0) (v 1);mapT (v 0) (v 1);
    eqm (v 0) (v 1) (v 6) (v 4);eqm (v 0) (v 1) (v 5) (v 4);eqm (v 0) (v 1) (v 4) (v 5);
    eqm (v 0) (v 1) (v 4) (v 4);eqq (v 0) (v 1) (v 4) (v 5) (v 9) (inv (v 0) (v 1) (v 5) (v 4) (v 8));
    eqq (v 0) (v 1) (v 4) (v 4) (v 10) (reflT (mapT (v 0) (v 1)) (v 4))].
Local Definition source_template := lower_ty 13 (return_source_type (v 0) (v 1) (v 2) (v 3) (v 4) (v 5)
  (v 6) (v 7) (v 8) (v 9) (v 10)).
Local Lemma source_coherent : side_holds (s_coherent (tel_ctx source_parameters) source_template).
Proof. apply (coherent_b_sound 85). vm_compute. reflexivity. Qed.
Local Lemma source_formed : derivable [] (j_ty (tel_ctx source_parameters) source_template).
Proof.
  apply (run_sound [] 65 []).
  - eapply derive; [apply r_empty|constructor].
  - vm_compute. reflexivity.
Qed.

Local Definition target_parameters :=
  [star;star;star;mapT (v 1) (v 2);mapT (v 0) (v 1);mapT (v 0) (v 1);eqm (v 0) (v 1) (v 5) (v 4)].
Local Definition target_template := lower_ty 7 (return_target_type (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6)).
Local Lemma target_coherent : side_holds (s_coherent (tel_ctx target_parameters) target_template).
Proof. apply (coherent_b_sound 75). vm_compute. reflexivity. Qed.
Local Lemma target_formed : derivable [] (j_ty (tel_ctx target_parameters) target_template).
Proof.
  apply (run_sound [] 60 []).
  - eapply derive; [apply r_empty|constructor].
  - vm_compute. reflexivity.
Qed.

Local Definition return_source W E X p a d f s l back unit inverse_comparison unit_comparison :=
  coh (tel_ctx source_parameters) source_template [unit_comparison;inverse_comparison;unit;back;l;s;f;d;a;p;X;E;W].
Local Definition return_target W E X p b e total :=
  coh (tel_ctx target_parameters) target_template [total;e;b;p;X;E;W].

Local Lemma return_source_typed Sigma Gamma W E X p a d f s l back unit inverse_comparison unit_comparison :
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma E star) ->
  derivable Sigma (j_tm Gamma X star) -> derivable Sigma (j_tm Gamma p (mapT E X)) ->
  derivable Sigma (j_tm Gamma a (mapT W E)) -> derivable Sigma (j_tm Gamma d (mapT W E)) ->
  derivable Sigma (j_tm Gamma f (mapT W E)) ->
  derivable Sigma (j_tm Gamma s (eqm W E f a)) -> derivable Sigma (j_tm Gamma l (eqm W E d a)) ->
  derivable Sigma (j_tm Gamma back (eqm W E a d)) -> derivable Sigma (j_tm Gamma unit (eqm W E a a)) ->
  derivable Sigma (j_tm Gamma inverse_comparison (eqq W E a d back (inv W E d a l))) ->
  derivable Sigma (j_tm Gamma unit_comparison (eqq W E a a unit (reflT (mapT W E) a))) ->
  derivable Sigma (j_tm Gamma (return_source W E X p a d f s l back unit inverse_comparison unit_comparison)
    (return_source_type W E X p a d f s l back unit)).
Proof.
  intros T_W T_E T_X T_p T_a T_d T_f T_s T_l T_back T_unit T_inverse T_compare.
  set (args := [unit_comparison;inverse_comparison;unit;back;l;s;f;d;a;p;X;E;W]).
  change (derivable Sigma (j_tm Gamma (coh (tel_ctx source_parameters) source_template args) (source_template[^args]))).
  pose proof (derivable_registry_extension [] Sigma _ source_formed) as formed.
  apply reflexivity_apply_coherence; [exact formed|exact source_coherent|].
  apply substitution_iff. split; [exact (type_context _ _ _ formed)|].
  repeat (apply arguments_ext_iff; split; [|assumption]).
  apply arguments_empty_iff. exact (term_context _ _ _ _ T_W).
Qed.

Local Lemma return_target_typed Sigma Gamma W E X p b e total :
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma E star) ->
  derivable Sigma (j_tm Gamma X star) -> derivable Sigma (j_tm Gamma p (mapT E X)) ->
  derivable Sigma (j_tm Gamma b (mapT W E)) -> derivable Sigma (j_tm Gamma e (mapT W E)) ->
  derivable Sigma (j_tm Gamma total (eqm W E e b)) ->
  derivable Sigma (j_tm Gamma (return_target W E X p b e total) (return_target_type W E X p b e total)).
Proof.
  intros T_W T_E T_X T_p T_b T_e T_total.
  set (args := [total;e;b;p;X;E;W]).
  change (derivable Sigma (j_tm Gamma (coh (tel_ctx target_parameters) target_template args) (target_template[^args]))).
  pose proof (derivable_registry_extension [] Sigma _ target_formed) as formed.
  apply reflexivity_apply_coherence; [exact formed|exact target_coherent|].
  apply substitution_iff. split; [exact (type_context _ _ _ formed)|].
  repeat (apply arguments_ext_iff; split; [|assumption]).
  apply arguments_empty_iff. exact (term_context _ _ _ _ T_W).
Qed.

Definition right_second_universal_return variance side W E X p a b d e f s l back total unit z m
  inverse_comparison unit_comparison readout :=
  let Xof := on W E X p in
  second_precomposition_flatten variance side W X (Xof a) (Xof b) (Xof d) (Xof e)
    (Xof f) (Xof e) (Xof f) (Xof b)
    (post W E X p d a l) (post W E X p e b total)
    (posted_source W E X p a d f s back) (posted_unit W E X p e)
    (reflT (mapT W X) (Xof f)) (post W E X p b e (inv W E e b total))
    (post W E X p f a (chain W E f a a s unit)) (posted_unit W E X p b)
    z m readout (return_source W E X p a d f s l back unit inverse_comparison unit_comparison)
    (return_target W E X p b e total).

Theorem right_second_universal_return_typed Sigma Gamma variance side W E X p a b d e f s l back total unit z m
  inverse_comparison unit_comparison readout :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma E star) ->
  derivable Sigma (j_tm Gamma X star) -> derivable Sigma (j_tm Gamma p (mapT E X)) ->
  derivable Sigma (j_tm Gamma a (mapT W E)) -> derivable Sigma (j_tm Gamma b (mapT W E)) ->
  derivable Sigma (j_tm Gamma d (mapT W E)) -> derivable Sigma (j_tm Gamma e (mapT W E)) ->
  derivable Sigma (j_tm Gamma f (mapT W E)) ->
  derivable Sigma (j_tm Gamma s (eqm W E f a)) ->
  derivable Sigma (j_tm Gamma l (eqm W E d a)) ->
  derivable Sigma (j_tm Gamma back (eqm W E a d)) ->
  derivable Sigma (j_tm Gamma total (eqm W E e b)) ->
  derivable Sigma (j_tm Gamma unit (eqm W E a a)) ->
  derivable Sigma (j_tm Gamma z (arrv variance side W X (on W E X p a) (on W E X p b))) ->
  derivable Sigma (j_tm Gamma m (arrv variance side W X (on W E X p d) (on W E X p e))) ->
  derivable Sigma (j_tm Gamma inverse_comparison (eqq W E a d back (inv W E d a l))) ->
  derivable Sigma (j_tm Gamma unit_comparison (eqq W E a a unit (reflT (mapT W E) a))) ->
  derivable Sigma (j_tm Gamma readout
    (eqT (arrv variance side W X (on W E X p d) (on W E X p e)) m
      (pulled variance side W E X p a b d e l total z))) ->
  derivable Sigma (j_tm Gamma (right_second_universal_return variance side W E X p a b d e f s l back total unit z m
    inverse_comparison unit_comparison readout) (right_second_universal_return_type variance side W E X p
      a b d e f s back total unit z m)).
Proof.
  intros registry W_type E_type X_type p_type a_type b_type d_type e_type f_type s_type l_type back_type total_type
    unit_type z_type m_type inverse_type unit_comparison_type readout_type.
  pose proof (fun x typed => thenm_typed Sigma Gamma W E X x p W_type E_type X_type typed p_type) as on_type.
  pose proof (fun x y h xt yt ht => sphere_post_equation_typed Sigma Gamma W E X x y h p registry
    W_type E_type X_type xt yt ht p_type) as post_type.
  pose proof (fun x typed => unary_map_refl_typed Sigma Gamma W E x W_type E_type typed) as refl_type.
  pose proof (cylinder_endpoint_chain_typed Sigma Gamma W E f a d s back
    W_type E_type f_type a_type d_type s_type back_type) as change_source.
  pose proof (cylinder_endpoint_chain_typed Sigma Gamma W E f a a s unit
    W_type E_type f_type a_type a_type s_type unit_type) as point_source.
  pose proof (reverse_map_equality_typed Sigma Gamma W E e b total W_type E_type e_type b_type total_type)
    as inverse_total.
  pose proof (unary_map_refl_typed Sigma Gamma W X (on W E X p f) W_type X_type (on_type f f_type)) as source_refl.
  pose proof (return_source_typed Sigma Gamma W E X p a d f s l back unit _ _ W_type E_type X_type p_type
    a_type d_type f_type s_type l_type back_type unit_type inverse_type unit_comparison_type) as source_comparison.
  pose proof (return_target_typed Sigma Gamma W E X p b e total W_type E_type X_type p_type b_type e_type total_type)
    as target_comparison.
  set (Xof := on W E X p).
  exact (second_precomposition_flatten_typed Sigma Gamma variance side W X (Xof a) (Xof b) (Xof d) (Xof e)
    (Xof f) (Xof e) (Xof f) (Xof b) _ _ _ _ _ _ _ _ z m readout _ _
    W_type X_type (on_type a a_type) (on_type b b_type) (on_type d d_type) (on_type e e_type)
    (on_type f f_type) (on_type e e_type) (on_type f f_type) (on_type b b_type)
    (post_type d a l d_type a_type l_type) (post_type e b total e_type b_type total_type)
    (post_type f d _ f_type d_type change_source) (post_type e e _ e_type e_type (refl_type e e_type))
    source_refl (post_type b e _ b_type e_type inverse_total)
    (post_type f a _ f_type a_type point_source) (post_type b b _ b_type b_type (refl_type b b_type))
    z_type m_type readout_type source_comparison target_comparison).
Qed.

Section Universal.
Context (variance : sign) (side : side) (E X p T u u' ell V h : tm).
Local Abbreviation R := (Rsg variance side E X p T u u' ell).
Local Abbreviation H := (restricted_chi_right variance side E X p T u u' ell V h).
Local Abbreviation W := (gen H 0).
Local Abbreviation t := (gen H 1).
Local Abbreviation z := (gen H 2).
Local Abbreviation m := (gen H 3).
Local Abbreviation k := (gen H 4).
Local Abbreviation r := (gen H 5).
Local Abbreviation U := (gen R 0).
Local Abbreviation pi := (gen R 1).
Local Abbreviation y := (gen R 2).
Local Abbreviation rho := (chi_right_restriction variance side E X p T u u' ell V h).
Local Abbreviation s := (thenm W V T t h).
Local Abbreviation observed := (thenm W U T rho pi).
Local Abbreviation z_rho := (thenm W U E rho y).
Local Abbreviation k_rho := (precomposed_right_second variance side W U E X T rho p u' pi y (gen R 4)).
Local Abbreviation rm := (restrict_m variance side E T u V h W t z m).
Local Abbreviation rk := (restrict_k variance side E X p T u' V h W t z k).
Local Abbreviation rr := (cone_comparison variance side E X p T u u' ell V h W t z m k r).
Local Abbreviation a := (thenm W T E s u').
Local Abbreviation d := (thenm W T E observed u').
Local Abbreviation f := (thenm W V E t (thenm V T E h u')).
Local Abbreviation source := (reverse_map_equality W E a f (assoc3 W V T E t h u')).
Local Abbreviation coord_natural := (chi_restriction_first_coordinate variance side E X p T u u' ell V h).
Local Abbreviation coord_canonical := (right_first_arrow_coordinate_beta variance side E X p T u u' ell W s z rm rk rr).
Local Abbreviation beta_total := (right_first_arrow_total_beta variance side E X p T u u' ell W s z rm rk rr).
Local Abbreviation out := (post W T E u' observed s coord_canonical).
Local Abbreviation back := (post W T E u' s observed
  (right_unrestriction_pullback_section_square variance side E X p T u u' ell V h)).
Local Abbreviation unit := (post W T E u' s s (reflT (mapT W T) s)).
Local Abbreviation coord_compared := (right_restriction_canonical_coordinate variance side E X p T u u' ell V h).
Local Abbreviation second_compared := (right_carrier_second_precomposition_readout variance side E X p T u u' ell W s z rm rk rr).

Definition right_restriction_second_universal_return :=
  right_second_universal_return variance side W E X p a z d z_rho f source out back beta_total unit rk k_rho
    (ChiRightFirstUniversalReturn.posted_inverse W T E u' observed s coord_natural coord_canonical coord_compared)
    (PullbackConeCenterComputation.post_refl W T E u' s) second_compared.
Definition right_restriction_second_universal_return_type :=
  right_second_universal_return_type variance side W E X p a z d z_rho f source back beta_total unit rk k_rho.

Theorem right_restriction_second_universal_return_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma E star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma p (mapT E X)) -> derivable Sigma (j_tm Gamma T star) ->
  derivable Sigma (j_tm Gamma u (mapT T E)) -> derivable Sigma (j_tm Gamma u' (mapT T E)) ->
  derivable Sigma (j_tm Gamma ell (arrv variance side T E u u')) ->
  derivable Sigma (j_tm Gamma V star) -> derivable Sigma (j_tm Gamma h (mapT V T)) ->
  derivable Sigma (j_tm Gamma right_restriction_second_universal_return right_restriction_second_universal_return_type).
Proof.
  intros registry E_type X_type p_type T_type u_type u'_type ell_type V_type h_type.
  pose proof (ChiRightUnrestriction.right_restriction_generators_typed variance side E X p T u u' ell V h
    Sigma Gamma registry E_type X_type p_type T_type u_type u'_type ell_type V_type h_type) as fields.
  destruct (read_right_cone Sigma Gamma variance side E X p V (thenm V T E h u) (thenm V T E h u')
    (pre_lift_cell variance side V T E h u u' ell) W t z m k r fields) as (restricted_left & _).
  destruct (read_left_cone Sigma Gamma variance side E V (thenm V T E h u) W t z m restricted_left)
    as (W_type & t_type & z_type & _).
  destruct (chi_right_structure Sigma Gamma variance side E X p T u u' ell
    registry E_type X_type p_type T_type u_type u'_type ell_type) as (signed & _).
  pose proof (chi_right_restriction_point_typed Sigma Gamma variance side E X p T u u' ell V h W t z m k r
    registry E_type X_type p_type T_type u_type u'_type ell_type V_type h_type fields) as point.
  destruct (read_right_cone Sigma Gamma variance side E X p T u u' ell W s z rm rk rr point) as (left & raw_type & _).
  destruct (read_left_cone Sigma Gamma variance side E T u W s z rm left) as (_ & s_type & _ & _).
  destruct (right_first_arrow_normalized_typed variance side E X p T u u' ell W s z rm rk rr Sigma Gamma
    registry T_type E_type u_type signed point) as (canonical_type & total_type & _).
  assert (rho_shape : rho = lft R [rr;rk;rm;z;s;W] 0) by now rewrite right_restriction_at_generators.
  rewrite <- rho_shape in canonical_type, total_type.
  pose proof (right_carrier_second_precomposition_readout_typed variance side E X p T u u' ell W s z rm rk rr Sigma Gamma
    registry T_type E_type X_type p_type u_type u'_type signed point) as precomposed.
  pose proof (right_restriction_canonical_coordinate_typed variance side E X p T u u' ell V h Sigma Gamma
    registry E_type X_type p_type T_type u_type u'_type ell_type V_type h_type) as canonical_compared.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry canonical_compared)) as beta_formed.
  destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ beta_formed) as (beta_frame & natural_type & _ & _).
  destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ beta_frame) as (_ & obs_type & _ & _).
  pose proof (thenm_typed Sigma Gamma W T E s u' W_type T_type E_type s_type u'_type) as a_type.
  pose proof (thenm_typed Sigma Gamma W T E observed u' W_type T_type E_type obs_type u'_type) as d_type.
  pose proof (thenm_typed Sigma Gamma V T E h u' V_type T_type E_type h_type u'_type) as hu_type.
  pose proof (thenm_typed Sigma Gamma W V E t (thenm V T E h u') W_type V_type E_type t_type hu_type) as f_type.
  pose proof (assoc3_typed Sigma Gamma W V T E t h u' W_type V_type T_type E_type t_type h_type u'_type) as assoc_type.
  pose proof (reverse_map_equality_typed Sigma Gamma W E a f _ W_type E_type a_type f_type assoc_type) as source_type.
  pose proof (reverse_map_equality_typed Sigma Gamma W T observed s _ W_type T_type obs_type s_type natural_type)
    as coord_inverse.
  pose proof (sphere_post_equation_typed Sigma Gamma W T E s observed _ u' registry W_type T_type E_type
    s_type obs_type coord_inverse u'_type) as back_type.
  pose proof (sphere_post_equation_typed Sigma Gamma W T E observed s _ u' registry W_type T_type E_type
    obs_type s_type canonical_type u'_type) as out_type.
  pose proof (unary_map_refl_typed Sigma Gamma W T s W_type T_type s_type) as unit_path.
  pose proof (sphere_post_equation_typed Sigma Gamma W T E s s _ u' registry W_type T_type E_type
    s_type s_type unit_path u'_type) as unit_type.
  pose proof (ChiRightFirstUniversalReturn.posted_inverse_typed Sigma Gamma W T E u' observed s _ _ _ W_type T_type E_type u'_type obs_type s_type
    natural_type canonical_type canonical_compared) as inverse_match.
  pose proof (PullbackConeCenterComputation.post_refl_typed Sigma Gamma W T E u' s W_type T_type E_type u'_type s_type)
    as unit_match.
  unfold right_carrier_second_precomposition_readout_type in precomposed.
  rewrite <- rho_shape in precomposed.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry total_type)) as total_formed.
  destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ total_formed) as (_ & z_rho_type & _ & _).
  destruct (LaxCommaProjectionTransport.directed_equality_endpoints Sigma Gamma variance side W X (on W E X p d) (on W E X p z_rho)
    _ _ _ registry precomposed) as (k_rho_type & _).
  exact (right_second_universal_return_typed Sigma Gamma variance side W E X p a z d z_rho f source out back beta_total unit
    rk k_rho _ _ _ registry W_type E_type X_type p_type a_type z_type d_type z_rho_type f_type source_type out_type back_type total_type unit_type
    raw_type k_rho_type inverse_match unit_match precomposed).
Qed.
End Universal.
