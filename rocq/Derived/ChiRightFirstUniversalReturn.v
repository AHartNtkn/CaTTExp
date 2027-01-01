(* Cancel the coordinate and total paths in the first field of the universal return. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CoherenceSound ContractionReflexivityTyping CylinderEvaluationPostcomposition
  Presupposition PullbackEndpointProjectionPasting PullbackLiftTotalArrow RunSound SubstitutionJudgment TermFormation UnaryArrowTransport.
From CaTTExp.Facts Require Import FibrationUnaryWhiskering LaxCommaProjectionTransport ProductProjectionTyping PullbackConeCenterComputation
  ResultTypeFormation SelfPullSupportingCoherences SphereBridgeTyping UnaryMapEquations.
From CaTTExp.Derived Require Import ChiConeStructures ChiForwardNaturality ChiRestrictionCoordinates ChiRestrictionEquation
  ChiRightCanonicalCoordinate ChiRightConePrecomposition ChiRightFirstArrowReadout ChiRightFirstPrecompositionReadout
  ChiRightRestriction ChiRightRestrictionPoint ChiRightUnrestriction ChiRightUnrestrictionPullbackUnit.
Import ListNotations.
Local Abbreviation v := var.
Local Abbreviation move := PullbackLiftTotalArrow.move_lift_leg.
Local Abbreviation chain := cylinder_endpoint_chain.

Section Return.
Context (variance : sign) (side : side) (W E a b d e f s l l' q unit z m : tm).
Local Definition into_first := chain W E f a d s l'.
Local Definition total_inverse := reverse_map_equality W E e b q.
Local Definition returned := move variance side W E d e f e into_first (reflT (mapT W E) e) m.
Local Definition returned_rebased :=
  move variance side W E f e f b (reflT (mapT W E) f) total_inverse returned.
Local Definition plain_return :=
  move variance side W E a b f b (chain W E f a a s unit) (reflT (mapT W E) b) z.
Local Definition pulled := move variance side W E a b d e l q z.
Definition right_first_universal_return_type := eqT (arrv variance side W E f b) returned_rebased plain_return.
End Return.

Local Definition parameters variance side :=
  [star;star;mapT (v 0) (v 1);mapT (v 0) (v 1);mapT (v 0) (v 1);mapT (v 0) (v 1);mapT (v 0) (v 1);
   eqm (v 0) (v 1) (v 6) (v 2);eqm (v 0) (v 1) (v 4) (v 2);eqm (v 0) (v 1) (v 2) (v 4);
   eqm (v 0) (v 1) (v 5) (v 3);eqm (v 0) (v 1) (v 2) (v 2);
   arrv variance side (v 0) (v 1) (v 2) (v 3);arrv variance side (v 0) (v 1) (v 4) (v 5);
   eqq (v 0) (v 1) (v 2) (v 4) (v 9) (reverse_map_equality (v 0) (v 1) (v 4) (v 2) (v 8));
   eqq (v 0) (v 1) (v 2) (v 2) (v 11) (reflT (mapT (v 0) (v 1)) (v 2));
   eqT (arrv variance side (v 0) (v 1) (v 4) (v 5)) (v 13)
     (pulled variance side (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 8) (v 10) (v 12))].
Local Definition template variance side := lower_ty 17
  (right_first_universal_return_type variance side (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6)
    (v 7) (v 9) (v 10) (v 11) (v 12) (v 13)).
Local Lemma coherent variance side : side_holds (s_coherent (tel_ctx (parameters variance side)) (template variance side)).
Proof. apply (coherent_b_sound 100). destruct variance, side; vm_compute; reflexivity. Qed.
Local Lemma formed variance side :
  derivable [] (j_ty (tel_ctx (parameters variance side)) (template variance side)).
Proof.
  apply (run_sound [] 75 []).
  - eapply derive; [apply r_empty|constructor].
  - destruct variance, side; vm_compute; reflexivity.
Qed.
Definition right_first_universal_return variance side W E a b d e f s l l' q unit z m reverse_path unit_path compared :=
  coh (tel_ctx (parameters variance side)) (template variance side)
    [compared;unit_path;reverse_path;m;z;unit;q;l';l;s;f;e;d;b;a;E;W].
Theorem right_first_universal_return_typed Sigma Gamma variance side W E a b d e f s l l' q unit z m
  reverse_path unit_path compared :
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma E star) ->
  derivable Sigma (j_tm Gamma a (mapT W E)) -> derivable Sigma (j_tm Gamma b (mapT W E)) ->
  derivable Sigma (j_tm Gamma d (mapT W E)) -> derivable Sigma (j_tm Gamma e (mapT W E)) ->
  derivable Sigma (j_tm Gamma f (mapT W E)) ->
  derivable Sigma (j_tm Gamma s (eqm W E f a)) -> derivable Sigma (j_tm Gamma l (eqm W E d a)) ->
  derivable Sigma (j_tm Gamma l' (eqm W E a d)) -> derivable Sigma (j_tm Gamma q (eqm W E e b)) ->
  derivable Sigma (j_tm Gamma unit (eqm W E a a)) ->
  derivable Sigma (j_tm Gamma z (arrv variance side W E a b)) ->
  derivable Sigma (j_tm Gamma m (arrv variance side W E d e)) ->
  derivable Sigma (j_tm Gamma reverse_path (eqq W E a d l' (reverse_map_equality W E d a l))) ->
  derivable Sigma (j_tm Gamma unit_path (eqq W E a a unit (reflT (mapT W E) a))) ->
  derivable Sigma (j_tm Gamma compared (eqT (arrv variance side W E d e) m (pulled variance side W E a b d e l q z))) ->
  derivable Sigma (j_tm Gamma (right_first_universal_return variance side W E a b d e f s l l' q unit z m
    reverse_path unit_path compared) (right_first_universal_return_type variance side W E a b d e f s l' q unit z m)).
Proof.
  intros W_type E_type a_type b_type d_type e_type f_type s_type l_type l'_type q_type unit_type z_type
    m_type reverse_path_type unit_path_type compared_type.
  set (args := [compared;unit_path;reverse_path;m;z;unit;q;l';l;s;f;e;d;b;a;E;W]).
  assert (instance : (template variance side)[^args] =
    right_first_universal_return_type variance side W E a b d e f s l' q unit z m).
  { unfold template, args. destruct variance, side; reflexivity. }
  rewrite <- instance. unfold right_first_universal_return. fold args.
  pose proof (derivable_registry_extension [] Sigma _ (formed variance side)) as typed_template.
  apply reflexivity_apply_coherence; [exact typed_template|apply coherent|].
  apply substitution_iff. split; [exact (type_context _ _ _ typed_template)|].
  unfold args, parameters. destruct variance, side;
    repeat (apply arguments_ext_iff; split; [|assumption]);
    apply arguments_empty_iff; exact (term_context _ _ _ _ W_type).
Qed.

Local Abbreviation post := PullbackEndpointProjectionPasting.post_path.
Local Definition posted_inverse_type W T E u a b p q :=
  eqq W E (thenm W T E b u) (thenm W T E a u)
    (post W T E u b a (reverse_map_equality W T a b p))
    (reverse_map_equality W E (thenm W T E a u) (thenm W T E b u) (post W T E u a b q)).
Local Definition inverse_parameters :=
  [star;star;star;mapT (v 1) (v 2);mapT (v 0) (v 1);mapT (v 0) (v 1);
   eqm (v 0) (v 1) (v 4) (v 5);eqm (v 0) (v 1) (v 4) (v 5);eqq (v 0) (v 1) (v 4) (v 5) (v 6) (v 7)].
Local Definition inverse_template := lower_ty 9 (posted_inverse_type
  (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7)).
Local Lemma inverse_coherent : side_holds (s_coherent (tel_ctx inverse_parameters) inverse_template).
Proof. apply (coherent_b_sound 90). vm_compute. reflexivity. Qed.
Local Lemma inverse_formed : derivable [] (j_ty (tel_ctx inverse_parameters) inverse_template).
Proof.
  apply (run_sound [] 60 []).
  - eapply derive; [apply r_empty|constructor].
  - vm_compute. reflexivity.
Qed.
Local Definition posted_inverse W T E u a b p q comparison :=
  coh (tel_ctx inverse_parameters) inverse_template [comparison;q;p;b;a;u;E;T;W].
Local Lemma posted_inverse_typed Sigma Gamma W T E u a b p q comparison :
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma T star) ->
  derivable Sigma (j_tm Gamma E star) -> derivable Sigma (j_tm Gamma u (mapT T E)) ->
  derivable Sigma (j_tm Gamma a (mapT W T)) -> derivable Sigma (j_tm Gamma b (mapT W T)) ->
  derivable Sigma (j_tm Gamma p (eqm W T a b)) -> derivable Sigma (j_tm Gamma q (eqm W T a b)) ->
  derivable Sigma (j_tm Gamma comparison (eqq W T a b p q)) ->
  derivable Sigma (j_tm Gamma (posted_inverse W T E u a b p q comparison)
    (posted_inverse_type W T E u a b p q)).
Proof.
  intros W_type T_type E_type u_type a_type b_type p_type q_type comparison_type.
  set (args := [comparison;q;p;b;a;u;E;T;W]).
  change (derivable Sigma (j_tm Gamma (coh (tel_ctx inverse_parameters) inverse_template args) (inverse_template[^args]))).
  pose proof (derivable_registry_extension [] Sigma _ inverse_formed) as typed_template.
  apply reflexivity_apply_coherence; [exact typed_template|exact inverse_coherent|].
  apply substitution_iff. split; [exact (type_context _ _ _ typed_template)|].
  repeat (apply arguments_ext_iff; split; [|assumption]).
  apply arguments_empty_iff. exact (term_context _ _ _ _ W_type).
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
Local Abbreviation m_rho := (precomposed_right_first variance side W U E T rho u pi y (gen R 3)).
Local Abbreviation rm := (restrict_m variance side E T u V h W t z m).
Local Abbreviation rk := (restrict_k variance side E X p T u' V h W t z k).
Local Abbreviation rr := (cone_comparison variance side E X p T u u' ell V h W t z m k r).
Local Abbreviation a := (thenm W T E s u).
Local Abbreviation d := (thenm W T E observed u).
Local Abbreviation f := (thenm W V E t (thenm V T E h u)).
Local Abbreviation source := (reverse_map_equality W E a f (assoc3 W V T E t h u)).
Local Abbreviation coord_natural := (chi_restriction_first_coordinate variance side E X p T u u' ell V h).
Local Abbreviation coord_canonical := (right_first_arrow_coordinate_beta variance side E X p T u u' ell W s z rm rk rr).
Local Abbreviation beta_total := (right_first_arrow_total_beta variance side E X p T u u' ell W s z rm rk rr).
Local Abbreviation out := (post W T E u observed s coord_canonical).
Local Abbreviation back := (post W T E u s observed
  (right_unrestriction_pullback_section_square variance side E X p T u u' ell V h)).
Local Abbreviation unit := (post W T E u s s (reflT (mapT W T) s)).
Local Abbreviation coord_compared := (right_restriction_canonical_coordinate variance side E X p T u u' ell V h).
Local Abbreviation first_compared := (right_carrier_first_precomposition_readout variance side E X p T u u' ell W s z rm rk rr).

Definition right_restriction_first_universal_return :=
  right_first_universal_return variance side W E a z d z_rho f source out back beta_total unit rm m_rho
    (posted_inverse W T E u observed s coord_natural coord_canonical coord_compared)
    (PullbackConeCenterComputation.post_refl W T E u s) first_compared.
Definition right_restriction_first_universal_return_type :=
  right_first_universal_return_type variance side W E a z d z_rho f source back beta_total unit rm m_rho.

Theorem right_restriction_first_universal_return_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma E star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma p (mapT E X)) -> derivable Sigma (j_tm Gamma T star) ->
  derivable Sigma (j_tm Gamma u (mapT T E)) -> derivable Sigma (j_tm Gamma u' (mapT T E)) ->
  derivable Sigma (j_tm Gamma ell (arrv variance side T E u u')) ->
  derivable Sigma (j_tm Gamma V star) -> derivable Sigma (j_tm Gamma h (mapT V T)) ->
  derivable Sigma (j_tm Gamma right_restriction_first_universal_return right_restriction_first_universal_return_type).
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
  destruct (read_right_cone Sigma Gamma variance side E X p T u u' ell W s z rm rk rr point) as (left & _).
  destruct (read_left_cone Sigma Gamma variance side E T u W s z rm left) as (_ & s_type & _ & raw_type).
  destruct (right_first_arrow_normalized_typed variance side E X p T u u' ell W s z rm rk rr Sigma Gamma
    registry T_type E_type u_type signed point) as (canonical_type & total_type & _).
  assert (rho_shape : rho = lft R [rr;rk;rm;z;s;W] 0) by now rewrite right_restriction_at_generators.
  rewrite <- rho_shape in canonical_type, total_type.
  pose proof (right_carrier_first_precomposition_readout_typed variance side E X p T u u' ell W s z rm rk rr Sigma Gamma
    registry T_type E_type u_type signed point) as precomposed.
  pose proof (right_restriction_canonical_coordinate_typed variance side E X p T u u' ell V h Sigma Gamma
    registry E_type X_type p_type T_type u_type u'_type ell_type V_type h_type) as canonical_compared.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry canonical_compared)) as beta_formed.
  destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ beta_formed) as (beta_frame & natural_type & _ & _).
  destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ beta_frame) as (_ & obs_type & _ & _).
  pose proof (thenm_typed Sigma Gamma W T E s u W_type T_type E_type s_type u_type) as a_type.
  pose proof (thenm_typed Sigma Gamma W T E observed u W_type T_type E_type obs_type u_type) as d_type.
  pose proof (thenm_typed Sigma Gamma V T E h u V_type T_type E_type h_type u_type) as hu_type.
  pose proof (thenm_typed Sigma Gamma W V E t (thenm V T E h u) W_type V_type E_type t_type hu_type) as f_type.
  pose proof (assoc3_typed Sigma Gamma W V T E t h u W_type V_type T_type E_type t_type h_type u_type) as assoc_type.
  pose proof (reverse_map_equality_typed Sigma Gamma W E a f _ W_type E_type a_type f_type assoc_type) as source_type.
  pose proof (reverse_map_equality_typed Sigma Gamma W T observed s _ W_type T_type obs_type s_type natural_type)
    as coord_inverse.
  pose proof (sphere_post_equation_typed Sigma Gamma W T E s observed _ u registry W_type T_type E_type
    s_type obs_type coord_inverse u_type) as back_type.
  pose proof (sphere_post_equation_typed Sigma Gamma W T E observed s _ u registry W_type T_type E_type
    obs_type s_type canonical_type u_type) as out_type.
  pose proof (unary_map_refl_typed Sigma Gamma W T s W_type T_type s_type) as unit_path.
  pose proof (sphere_post_equation_typed Sigma Gamma W T E s s _ u registry W_type T_type E_type
    s_type s_type unit_path u_type) as unit_type.
  pose proof (posted_inverse_typed Sigma Gamma W T E u observed s _ _ _ W_type T_type E_type u_type obs_type s_type
    natural_type canonical_type canonical_compared) as inverse_match.
  pose proof (PullbackConeCenterComputation.post_refl_typed Sigma Gamma W T E u s W_type T_type E_type u_type s_type)
    as unit_match.
  unfold right_carrier_first_precomposition_readout_type in precomposed.
  rewrite <- rho_shape in precomposed.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry total_type)) as total_formed.
  destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ total_formed) as (_ & z_rho_type & _ & _).
  destruct (LaxCommaProjectionTransport.directed_equality_endpoints Sigma Gamma variance side W E d z_rho
    _ _ _ registry precomposed) as (m_rho_type & _).
  exact (right_first_universal_return_typed Sigma Gamma variance side W E a z d z_rho f source out back beta_total unit
    rm m_rho _ _ _ W_type E_type a_type z_type d_type z_rho_type f_type source_type out_type back_type total_type unit_type
    raw_type m_rho_type inverse_match unit_match precomposed).
Qed.
End Universal.
