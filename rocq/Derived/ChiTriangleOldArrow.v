(* Read the old lift's directed entry through the forward cone projection. *)
From Stdlib Require Import Lia.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CompleteSubstitution ConeSubstitution ContractionReflexivityTyping DirectedArrowEquality
  FibrationCommaFormation FibrationPremiseTyping FibrationUnaryWhiskering LaxCommaProjectionTransport LiftArrowTransformEquations
  PasteSubstitution Presupposition ProductProjectionTyping PullbackConeBaseNaturality PullbackEndpointProjectionPasting
  PullbackLiftTotalArrow ResidualFormation ResultTypeFormation RunSound SphereBridgeTyping
  SelfPullSupportingCoherences SubstitutionJudgment TermFormation UnaryWhiskeringEquations.
From CaTTExp.Derived Require Import ChiLeftArrowReadout ChiRestrictionTermSubstitution WeightedArrowComparison FamilyChiRestrictionCone FamilyChiTriangleCoordinates FibrationCommaTyping.
Import ListNotations.
Local Abbreviation v := var.
Local Abbreviation post := PullbackEndpointProjectionPasting.post_path.
Local Abbreviation move := PullbackLiftTotalArrow.move_lift_leg.

Local Definition parameters variance side :=
  [star; star; star; mapT (v 0) (v 1); mapT (v 0) (v 1); mapT (v 1) (v 2); mapT (v 1) (v 2);
   arrv variance side (v 1) (v 2) (v 5) (v 6); eqm (v 0) (v 1) (v 3) (v 4)].
Local Definition precomposition_change_type variance side W P E f g a b w h :=
  let old q := thenm W P E g q in
  let new q := thenm W P E f q in
  eqT (arrv variance side W E (new a) (new b))
    (pre_lift_cell variance side W P E f a b w)
    (move variance side W E (old a) (old b) (new a) (new b)
      (post W P E a f g h) (post W P E b f g h) (pre_lift_cell variance side W P E g a b w)).
Local Definition template_type variance side :=
  precomposition_change_type variance side (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0).
Local Definition template variance side :=
  gencoh (parameters variance side)
    (precomposition_change_type variance side (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8))
    [v 8; v 7; v 6; v 5; v 4; v 3; v 2; v 1; v 0].
Local Lemma template_typed variance side :
  derivable [] (j_tm (tel_ctx (parameters variance side)) (template variance side) (template_type variance side)).
Proof.
  assert (empty : derivable [] (j_ctx [])) by (eapply derive; [apply r_empty|constructor]).
  apply (run_sound [] 59 [] _ empty).
  destruct variance, side; vm_compute; reflexivity.
Qed.
Local Definition precomposition_change variance side W P E f g a b w h :=
  (template variance side)[! [h; w; b; a; g; f; E; P; W]].
Local Lemma type_instance variance side W P E f g a b w h :
  (template_type variance side)[^ [h; w; b; a; g; f; E; P; W]] =
    precomposition_change_type variance side W P E f g a b w h.
Proof.
  unfold template_type, precomposition_change_type, PullbackEndpointProjectionPasting.post_path. cbv zeta.
  rewrite subst_eqT, WeightedArrowComparison.arrv_substitution, move_arrow_substitution,
    !UnaryWhiskeringEquations.pre_lift_cell_substitution,
    !PullbackConeBaseNaturality.unary_post_path_substitution, !subst_thenm.
  reflexivity.
Qed.
Local Lemma precomposition_change_typed Sigma Gamma variance side W P E f g a b w h :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma P star) -> derivable Sigma (j_tm Gamma E star) ->
  derivable Sigma (j_tm Gamma f (mapT W P)) -> derivable Sigma (j_tm Gamma g (mapT W P)) ->
  derivable Sigma (j_tm Gamma a (mapT P E)) -> derivable Sigma (j_tm Gamma b (mapT P E)) ->
  derivable Sigma (j_tm Gamma w (arrv variance side P E a b)) -> derivable Sigma (j_tm Gamma h (eqm W P f g)) ->
  derivable Sigma (j_tm Gamma (precomposition_change variance side W P E f g a b w h)
    (precomposition_change_type variance side W P E f g a b w h)).
Proof.
  intros registry W_type P_type E_type f_type g_type a_type b_type w_type h_type.
  pose proof (derivable_registry_extension [] Sigma _ (template_typed variance side)) as generic.
  set (args := [h; w; b; a; g; f; E; P; W]).
  assert (input : derivable Sigma (j_sub Gamma args (tel_ctx (parameters variance side)))).
  { apply substitution_iff. split; [exact (term_context _ _ _ _ generic)|].
    destruct variance, side; repeat (apply arguments_ext_iff; split; [|assumption]);
      apply arguments_empty_iff; exact (term_context _ _ _ _ W_type). }
  pose proof (substitute_complete_term Sigma registry _ _ _ _ _ input generic) as checked.
  unfold args in checked. now rewrite type_instance in checked.
Qed.

Section OldArrow.
Context (variance : sign) (side : side) (S X t : tm) (G : list tm).
Local Abbreviation E := (part_of G 0).
Local Abbreviation p := (part_of G 1).
Local Abbreviation a := (part_of G 2).
Local Abbreviation T := (FamilyChiTriangleCoordinates.T variance side X G).
Local Abbreviation L := (FamilyChiTriangleCoordinates.L variance side X G).
Local Abbreviation J := (FamilyChiTriangleCoordinates.J variance side S X t G).
Local Abbreviation U := (gen L 0).
Local Abbreviation W := (gen J 0).
Local Abbreviation A := (FamilyChiTriangleCoordinates.A variance side S X t G).
Local Abbreviation Q := (FamilyChiTriangleCoordinates.Q variance side S X t G).
Local Abbreviation left := (FamilyChiTriangleCoordinates.restrict_left variance side S X t G).
Local Abbreviation forward := (family_chi_restriction_cone variance side S X t G).
Local Definition composite := thenm W A U forward (gen Q 2).
Local Definition comparison := family_chi_restriction_second_projection variance side S X t G.
Local Definition old_source := thenm U T E (gen L 1) a.
Local Definition old_target := gen L 2.
Local Definition old_arrow := gen L 3.
Local Definition projected q := thenm W U E composite q.
Local Definition restricted q := thenm W U E left q.
Local Definition projected_path q := post W U E q composite left comparison.
Local Definition projection_move :=
  move variance side W E (restricted old_source) (restricted old_target) (projected old_source) (projected old_target)
    (projected_path old_source) (projected_path old_target).
Local Definition precompose f := pre_lift_cell variance side W U E f old_source old_target old_arrow.
Local Definition lifted_arrow :=
  left_lift_arrow_moved variance side E T a W (FamilyChiTriangleCoordinates.left_t variance side S X t G)
    (gen J 2) (FamilyChiTriangleCoordinates.left_w variance side S X t G).

Definition family_chi_first_triangle_projected_old_arrow := projection_move lifted_arrow.

Definition family_chi_first_triangle_projected_old_arrow_readout :=
  directed_arrow_equality_chain variance side W E (projected old_source) (projected old_target) (precompose composite)
    (projection_move (precompose left)) family_chi_first_triangle_projected_old_arrow
    (precomposition_change variance side W U E composite left old_source old_target old_arrow comparison)
    (lift_transport_arrow_equation variance side W E (restricted old_source) (restricted old_target)
      (projected old_source) (projected old_target) (projected_path old_source) (projected_path old_target)
      (precompose left) lifted_arrow (family_chi_left_restriction_arrow_readout variance side S X t G)).

Local Opaque thenm.

Theorem family_chi_first_triangle_projected_old_arrow_readout_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma S star) ->
  derivable Sigma (j_tm Gamma t (mapT S X)) ->
  Forall (derivable Sigma) (families_ok Gamma [Fibration X variance side G]) ->
  derivable Sigma (j_tm Gamma family_chi_first_triangle_projected_old_arrow_readout
    (eqT (arrv variance side W E (projected old_source) (projected old_target)) (precompose composite)
      family_chi_first_triangle_projected_old_arrow)).
Proof.
  intros registry X_type S_type t_type family.
  pose proof (fun i => fibration_part_typed Sigma Gamma X variance side G i family) as parts.
  pose proof (parts 0 ltac:(cbv; lia)) as E_type.
  pose proof (parts 1 ltac:(cbv; lia)) as p_type.
  pose proof (parts 2 ltac:(cbv; lia)) as a_type.
  destruct (fibration_comma_typed Sigma Gamma variance side E X p registry E_type X_type p_type) as (T_type & _).
  destruct (lax_comma_generators_typed Sigma Gamma variance side T E a registry T_type E_type a_type)
    as (U_type & t_L_type & target_type & arrow_type).
  pose proof (thenm_typed Sigma Gamma U T E (gen L 1) a U_type T_type E_type t_L_type a_type) as source_type.
  destruct (family_chi_restriction_cone_typed variance side S X t G Sigma Gamma registry X_type S_type t_type family)
    as (_ & _ & projection_type).
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry projection_type)) as projection_formed.
  destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ projection_formed) as (map_formed & composite_type & left_type & _).
  destruct (Logic.proj1 (maps_formation_iff Sigma Gamma [W] U) map_formed) as (_ & _ & sources).
  pose proof (Forall_inv sources) as W_type.
  pose proof (precomposition_change_typed Sigma Gamma variance side W U E composite left old_source old_target
    old_arrow comparison registry W_type U_type E_type composite_type left_type source_type target_type arrow_type projection_type)
    as read_projection.
  destruct (family_chi_first_triangle_coordinates_typed variance side S X t G Sigma Gamma
    registry X_type S_type t_type family) as (_ & _ & _ & _ & read_left).
  pose proof (fun q q_type => thenm_typed Sigma Gamma W U E composite q W_type U_type E_type composite_type q_type) as project_type.
  pose proof (fun q q_type => thenm_typed Sigma Gamma W U E left q W_type U_type E_type left_type q_type) as restrict_type.
  pose proof (fun q q_type => SphereBridgeTyping.sphere_post_equation_typed Sigma Gamma W U E composite left comparison q
    registry W_type U_type E_type composite_type left_type projection_type q_type) as path_type.
  pose proof (lift_transport_arrow_equation_typed Sigma Gamma variance side W E (restricted old_source) (restricted old_target)
    (projected old_source) (projected old_target) (projected_path old_source) (projected_path old_target)
    (precompose left) lifted_arrow _ registry W_type E_type (restrict_type _ source_type) (restrict_type _ target_type)
    (project_type _ source_type) (project_type _ target_type) (path_type _ source_type) (path_type _ target_type) read_left)
    as transported_left.
  destruct (LaxCommaProjectionTransport.directed_equality_endpoints Sigma Gamma variance side W E
    (projected old_source) (projected old_target) _ _ _ registry read_projection) as (first & middle).
  destruct (LaxCommaProjectionTransport.directed_equality_endpoints Sigma Gamma variance side W E
    (projected old_source) (projected old_target) _ _ _ registry transported_left) as (_ & last).
  exact (directed_arrow_equality_chain_typed Sigma Gamma variance side W E (projected old_source) (projected old_target)
    _ _ _ _ _ registry W_type E_type (project_type _ source_type) (project_type _ target_type)
    first middle last read_projection transported_left).
Qed.
End OldArrow.
