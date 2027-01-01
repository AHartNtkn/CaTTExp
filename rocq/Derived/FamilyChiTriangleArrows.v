From CaTTExp.Kernel Require Judgments.
From CaTTExp.Facts Require CoherenceSound.
From CaTTExp.Facts Require ConeSubstitution.
From CaTTExp.Facts Require ContractionReflexivityTyping.
From CaTTExp.Facts Require FibrationUnaryWhiskering.
From CaTTExp.Facts Require GenericTemplateInstantiation.
From CaTTExp.Facts Require PasteSubstitution.
From CaTTExp.Facts Require Presupposition.
From CaTTExp.Facts Require PullbackLiftTotalArrow.
From CaTTExp.Facts Require RunSound.
From CaTTExp.Facts Require SubstitutionJudgment.
From CaTTExp.Facts Require TermFormation.
From CaTTExp.Facts Require UnaryArrowTransport.
From CaTTExp.Facts Require UnaryWhiskeringEquations.
From CaTTExp.Facts Require LaxCommaProjectionTransport.
From CaTTExp.Facts Require LiftArrowTransformEquations.
From CaTTExp.Facts Require ProductProjectionTyping.
From CaTTExp.Facts Require SelfPullSupportingCoherences.
From CaTTExp.Derived Require ChiRestrictionEquation.
From CaTTExp.Derived Require ChiRestrictionLastInstance.
From Stdlib Require Lia.
From CaTTExp.Facts Require FamilyPullbackCommaTyping.
From CaTTExp.Facts Require FamilyPullbackLifts.
From CaTTExp.Facts Require FibrationCommaFormation.
From CaTTExp.Facts Require FibrationPremiseTyping.
From CaTTExp.Facts Require DirectedArrowEquality.
From CaTTExp.Facts Require DirectedEndpointTransportLaws.
From CaTTExp.Facts Require JudgmentPresentations.
From CaTTExp.Facts Require LiftCarrierFormation.
From CaTTExp.Facts Require SelfPullCellCoherences.
From CaTTExp.Facts Require ResidualFormation.
From CaTTExp.Facts Require ResultTypeFormation.
From CaTTExp.Derived Require ChiForwardNaturality.
From CaTTExp.Derived Require ChiLeftArrowReadout.
From CaTTExp.Derived Require FamilyChiTriangleCoordinates.
From CaTTExp.Derived Require FibrationCommaTyping.
From CaTTExp.Derived Require FamilyChiRestrictionCones.
From CaTTExp.Facts Require CompleteSubstitution.
From CaTTExp.Facts Require PullbackConeBaseNaturality.
From CaTTExp.Facts Require PullbackEndpointProjectionPasting.
From CaTTExp.Facts Require SphereBridgeTyping.
From CaTTExp.Derived Require ChiRestrictionTermSubstitution.
From CaTTExp.Derived Require WeightedArrowComparison.
From CaTTExp.Facts Require SelfPullDataSubstitution.
From CaTTExp.Facts Require UnaryMapEquations.

Module MovedArrowPrecomposition.
(* Precomposition commutes with changing the endpoints of a directed unary cell. *)
Import Judgments.
Import CoherenceSound ConeSubstitution ContractionReflexivityTyping FibrationUnaryWhiskering GenericTemplateInstantiation PasteSubstitution Presupposition PullbackLiftTotalArrow RunSound SubstitutionJudgment TermFormation UnaryArrowTransport UnaryWhiskeringEquations.
Import ListNotations.
Local Abbreviation v := var.

Local Definition parameters variance side :=
  [star; star; star; mapT (v 0) (v 1);
   mapT (v 1) (v 2); mapT (v 1) (v 2); mapT (v 1) (v 2); mapT (v 1) (v 2);
   eqm (v 1) (v 2) (v 6) (v 4); eqm (v 1) (v 2) (v 7) (v 5);
   arrv variance side (v 1) (v 2) (v 4) (v 5)].

Definition moved_arrow_precomposition_type variance side W U E f a b A B l r z :=
  let on t := thenm W U E f t in
  let pre := pre_lift_cell variance side W U E f in
  let move := PullbackLiftTotalArrow.move_lift_leg variance side in
  eqT (arrv variance side W E (on A) (on B))
    (pre A B (move U E a b A B l r z))
    (move W E (on a) (on b) (on A) (on B) (wh W U E f A a l) (wh W U E f B b r) (pre a b z)).

Definition moved_arrow_precomposition variance side W U E f a b A B l r z :=
  gencoh (parameters variance side)
    (moved_arrow_precomposition_type variance side (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) (v 9) (v 10))
    [W; U; E; f; a; b; A; B; l; r; z].

Local Lemma empty_context : derivable [] (j_ctx []).
Proof. eapply derive; [apply r_empty|constructor]. Qed.

Local Lemma precomposition_type_substitution sigma variance side W U E f a b A B l r z :
  sub_ty sigma (moved_arrow_precomposition_type variance side W U E f a b A B l r z) =
  moved_arrow_precomposition_type variance side (sub sigma W) (sub sigma U) (sub sigma E)
    (sub sigma f) (sub sigma a) (sub sigma b) (sub sigma A) (sub sigma B)
    (sub sigma l) (sub sigma r) (sub sigma z).
Proof.
  unfold moved_arrow_precomposition_type. cbv zeta.
  rewrite subst_eqT, FibrationUnaryWhiskering.whisker_type_substitution,
    !UnaryWhiskeringEquations.pre_lift_cell_substitution.
  destruct variance; cbn [PullbackLiftTotalArrow.move_lift_leg];
    rewrite !move_unary_arrow_substitution, !UnaryWhiskeringEquations.pre_lift_cell_substitution,
      !subst_wh, !subst_thenm; reflexivity.
Qed.

Theorem moved_arrow_precomposition_typed Sigma Gamma variance side W U E f a b A B l r z :
  derivable Sigma (j_tm Gamma W star) ->
  derivable Sigma (j_tm Gamma U star) ->
  derivable Sigma (j_tm Gamma E star) ->
  derivable Sigma (j_tm Gamma f (mapT W U)) ->
  derivable Sigma (j_tm Gamma a (mapT U E)) ->
  derivable Sigma (j_tm Gamma b (mapT U E)) ->
  derivable Sigma (j_tm Gamma A (mapT U E)) ->
  derivable Sigma (j_tm Gamma B (mapT U E)) ->
  derivable Sigma (j_tm Gamma l (eqm U E A a)) ->
  derivable Sigma (j_tm Gamma r (eqm U E B b)) ->
  derivable Sigma (j_tm Gamma z (arrv variance side U E a b)) ->
  derivable Sigma (j_tm Gamma (moved_arrow_precomposition variance side W U E f a b A B l r z)
    (moved_arrow_precomposition_type variance side W U E f a b A B l r z)).
Proof.
  intros W_type U_type E_type f_type a_type b_type A_type B_type l_type r_type z_type.
  set (D := tel_ctx (parameters variance side)).
  set (args := [W; U; E; f; a; b; A; B; l; r; z]).
  set (C := lower_ty (length args) (moved_arrow_precomposition_type variance side
    (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) (v 9) (v 10))).
  assert (formed : derivable Sigma (j_ty D C)).
  { change Sigma with ([] ++ Sigma). apply derivable_registry_extension.
    apply (run_sound [] 40 [] _ empty_context). destruct variance, side; vm_compute; reflexivity. }
  assert (shape : C[^ rev args] = moved_arrow_precomposition_type variance side W U E f a b A B l r z).
  { unfold C. rewrite template_lower_instance, precomposition_type_substitution. reflexivity. }
  rewrite <- shape.
  change (derivable Sigma (j_tm Gamma (coh D C (rev args)) (C[^ rev args]))).
  apply reflexivity_apply_coherence; [exact formed| |].
  - apply (coherent_b_sound 25). destruct variance, side; vm_compute; reflexivity.
  - apply substitution_iff. split; [exact (type_context _ _ _ formed)|].
    destruct variance, side; repeat (apply arguments_ext_iff; split; [|assumption]);
      apply arguments_empty_iff; exact (term_context _ _ _ _ W_type).
Qed.
End MovedArrowPrecomposition.

Module ChiTriangleArrowPasting.
(* Read an arrow after two consecutive maps using the arrow of the second map. *)
Import Judgments.
Import FibrationUnaryWhiskering LaxCommaProjectionTransport LiftArrowTransformEquations ProductProjectionTyping PullbackLiftTotalArrow SelfPullSupportingCoherences UnaryWhiskeringEquations.
Import ChiRestrictionEquation ChiRestrictionLastInstance.

Section Pasting.
Context (variance : sign) (side : side) (W U V E f g a b arrow replacement readout : tm).
Local Definition composite := thenm W U V f g.
Local Definition at_u q := thenm U V E g q.
Local Definition nested q := thenm W U E f (at_u q).
Local Definition flat q := thenm W V E composite q.
Local Definition along q := assoc3 W U V E f g q.
Local Definition on_g := pre_lift_cell variance side U V E g a b arrow.
Local Definition double_prefix m := pre_lift_cell variance side W U E f (at_u a) (at_u b) m.
Local Definition reassociate m := PullbackLiftTotalArrow.move_lift_leg variance side W E
  (nested a) (nested b) (flat a) (flat b) (along a) (along b) (double_prefix m).
Local Definition on_composite := pre_lift_cell variance side W V E composite a b arrow.
Local Definition assoc_comparison := ChiRestrictionEquation.chi_precompose_comparison variance side W U V E f g a b arrow.
Local Definition whisker_readout := pre_lift_arrow_equation variance side W U E f (at_u a) (at_u b) on_g replacement readout.
Local Definition reassociate_readout := lift_transport_arrow_equation variance side W E (nested a) (nested b)
  (flat a) (flat b) (along a) (along b) (double_prefix on_g) (double_prefix replacement) whisker_readout.

Definition chi_triangle_reassociated_arrow := reassociate replacement.

Definition chi_triangle_arrow_pasting_type :=
  eqT (arrv variance side W E (flat a) (flat b)) on_composite chi_triangle_reassociated_arrow.

Definition chi_triangle_arrow_pasting :=
  LaxCommaProjectionTransport.chain variance side W E (flat a) (flat b)
    (reassociate on_g) on_composite chi_triangle_reassociated_arrow assoc_comparison reassociate_readout.

Local Lemma assoc_comparison_shape :
  ChiRestrictionEquation.precompose_type variance side W U V E f g a b arrow =
  eqT (arrv variance side W E (flat a) (flat b)) (reassociate on_g) on_composite.
Proof.
  cbv [ChiRestrictionEquation.precompose_type ChiRestrictionEquation.moved_prefix_equality
    ChiRestrictionEquation.pre_cell ChiRestrictionEquation.move reassociate on_g on_composite double_prefix
    nested flat at_u along composite].
  reflexivity.
Qed.

Local Opaque thenm pre_lift_cell PullbackLiftTotalArrow.move_lift_leg.

Theorem chi_triangle_arrow_pasting_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma U star) ->
  derivable Sigma (j_tm Gamma V star) -> derivable Sigma (j_tm Gamma E star) ->
  derivable Sigma (j_tm Gamma f (mapT W U)) -> derivable Sigma (j_tm Gamma g (mapT U V)) ->
  derivable Sigma (j_tm Gamma a (mapT V E)) -> derivable Sigma (j_tm Gamma b (mapT V E)) ->
  derivable Sigma (j_tm Gamma arrow (arrv variance side V E a b)) ->
  derivable Sigma (j_tm Gamma readout (eqT (arrv variance side U E (at_u a) (at_u b)) on_g replacement)) ->
  derivable Sigma (j_tm Gamma chi_triangle_arrow_pasting chi_triangle_arrow_pasting_type).
Proof.
  intros registry W_type U_type V_type E_type f_type g_type a_type b_type arrow_type readout_type.
  pose proof (thenm_typed Sigma Gamma W U V f g W_type U_type V_type f_type g_type) as composite_type.
  pose proof (thenm_typed Sigma Gamma U V E g a U_type V_type E_type g_type a_type) as at_u_a.
  pose proof (thenm_typed Sigma Gamma U V E g b U_type V_type E_type g_type b_type) as at_u_b.
  pose proof (thenm_typed Sigma Gamma W U E f (at_u a) W_type U_type E_type f_type at_u_a) as nested_a.
  pose proof (thenm_typed Sigma Gamma W U E f (at_u b) W_type U_type E_type f_type at_u_b) as nested_b.
  pose proof (thenm_typed Sigma Gamma W V E composite a W_type V_type E_type composite_type a_type) as flat_a.
  pose proof (thenm_typed Sigma Gamma W V E composite b W_type V_type E_type composite_type b_type) as flat_b.
  pose proof (assoc3_typed Sigma Gamma W U V E f g a W_type U_type V_type E_type f_type g_type a_type) as along_a.
  pose proof (assoc3_typed Sigma Gamma W U V E f g b W_type U_type V_type E_type f_type g_type b_type) as along_b.
  destruct (LaxCommaProjectionTransport.directed_equality_endpoints Sigma Gamma variance side U E
    (at_u a) (at_u b) on_g replacement readout registry readout_type) as (on_g_type & replacement_type).
  pose proof (pre_lift_arrow_equation_typed Sigma Gamma variance side W U E f (at_u a) (at_u b)
    on_g replacement readout W_type U_type E_type f_type at_u_a at_u_b on_g_type replacement_type readout_type)
    as whiskered.
  pose proof (lift_transport_arrow_equation_typed Sigma Gamma variance side W E (nested a) (nested b)
    (flat a) (flat b) (along a) (along b) (double_prefix on_g) (double_prefix replacement) whisker_readout
    registry W_type E_type nested_a nested_b flat_a flat_b along_a along_b whiskered) as reassociated.
  pose proof (ChiRestrictionLastInstance.prefix_comparison_typed Sigma Gamma variance side W U V E f g a b arrow
    registry W_type U_type V_type E_type f_type g_type a_type b_type arrow_type) as assoc_typed.
  rewrite assoc_comparison_shape in assoc_typed.
  destruct (LaxCommaProjectionTransport.directed_equality_endpoints Sigma Gamma variance side W E
    (flat a) (flat b) (reassociate on_g) on_composite assoc_comparison registry assoc_typed) as (center & left).
  destruct (LaxCommaProjectionTransport.directed_equality_endpoints Sigma Gamma variance side W E
    (flat a) (flat b) (reassociate on_g) chi_triangle_reassociated_arrow reassociate_readout registry reassociated)
    as (_ & right).
  exact (LaxCommaProjectionTransport.chain_typed Sigma Gamma variance side W E (flat a) (flat b)
    (reassociate on_g) on_composite chi_triangle_reassociated_arrow assoc_comparison reassociate_readout
    W_type E_type flat_a flat_b center left right assoc_typed reassociated).
Qed.
End Pasting.
End ChiTriangleArrowPasting.

Module FamilyChiTriangleArrow.
(* The directed entry of the first composite, read through the reverse cone. *)
Import Lia.
Import Judgments.
Import FamilyPullbackCommaTyping FamilyPullbackLifts FibrationCommaFormation FibrationPremiseTyping DirectedArrowEquality DirectedEndpointTransportLaws FibrationUnaryWhiskering JudgmentPresentations LiftArrowTransformEquations LiftCarrierFormation LaxCommaProjectionTransport ProductProjectionTyping PullbackLiftTotalArrow SelfPullCellCoherences ResidualFormation ResultTypeFormation SelfPullSupportingCoherences TermFormation UnaryArrowTransport ContractionReflexivityTyping.
Import ChiForwardNaturality ChiLeftArrowReadout FamilyChiTriangleCoordinates FibrationCommaTyping.
Import FamilyChiRestrictionCones.
Import ChiTriangleArrowPasting FamilyChiRestrictionCone FamilyChiRestrictionReverse MovedArrowPrecomposition.
Import ListNotations.

Section FirstTriangle.
Context (variance : sign) (side : side) (S X t : tm) (G : list tm).
Local Abbreviation E := (part_of G 0).
Local Abbreviation p := (part_of G 1).
Local Abbreviation a := (part_of G 2).
Local Abbreviation T := (FamilyChiTriangleCoordinates.T variance side X G).
Local Abbreviation V := (FamilyChiTriangleCoordinates.V variance side S X t G).
Local Abbreviation h := (FamilyChiTriangleCoordinates.h variance side S X t G).
Local Abbreviation J := (FamilyChiTriangleCoordinates.J variance side S X t G).
Local Abbreviation W := (gen J 0).
Local Abbreviation A := (FamilyChiTriangleCoordinates.A variance side S X t G).
Local Abbreviation forward := (family_chi_restriction_cone variance side S X t G).
Local Abbreviation backward := (family_chi_restriction_reverse variance side S X t G).
Local Abbreviation endpoint := (FamilyChiTriangleCoordinates.endpoint variance side S X t G).
Local Abbreviation c := (FamilyChiTriangleCoordinates.first_end variance side S X t G).
Local Abbreviation z := (gen J 2).
Local Abbreviation w := (gen J 3).
Local Abbreviation t_A := (FamilyChiTriangleCoordinates.reverse_t variance side S X t G).
Local Abbreviation z_A := (FamilyChiTriangleCoordinates.reverse_z variance side S X t G).
Local Abbreviation w_A := (FamilyChiTriangleCoordinates.reverse_w variance side S X t G).
Local Definition reverse_arrow := left_lift_arrow_moved variance side E V endpoint A t_A z_A w_A.
Definition old_source := thenm A V E t_A endpoint.
Definition carried q := thenm A W E backward q.
Definition nested q := thenm W A E forward q.
Definition roundtrip := thenm W A W forward backward.
Definition flat q := thenm W W E roundtrip q.
Definition reassociate q := assoc3 W A W E forward backward q.
Definition source_path := left_lift_arrow_source_path variance side E V endpoint A t_A z_A w_A.
Local Definition target_path := cone_beta J [w_A; z_A; t_A; A] 2.
Definition whiskered_source := wh W A E forward (carried c) old_source source_path.
Definition whiskered_target := wh W A E forward (carried z) z_A target_path.
Definition forward_arrow := pre_lift_cell variance side W A E forward old_source z_A w_A.
Local Definition nested_arrow :=
  pre_lift_cell variance side W A E forward (carried c) (carried z) reverse_arrow.
Local Definition whiskered_arrow :=
  PullbackLiftTotalArrow.move_lift_leg variance side W E (nested old_source) (nested z_A)
    (nested (carried c)) (nested (carried z)) whiskered_source whiskered_target forward_arrow.
Local Definition whiskering_comparison :=
  moved_arrow_precomposition variance side W A E forward old_source z_A (carried c) (carried z)
    source_path target_path w_A.

Definition family_chi_first_triangle_reassociated_arrow :=
  chi_triangle_reassociated_arrow variance side W A W E forward backward c z reverse_arrow.

Definition family_chi_first_triangle_arrow_pasting_type :=
  chi_triangle_arrow_pasting_type variance side W A W E forward backward c z w reverse_arrow.

Definition family_chi_first_triangle_arrow_pasting :=
  chi_triangle_arrow_pasting variance side W A W E forward backward c z w reverse_arrow
    (family_chi_reverse_arrow_readout variance side S X t G).

Definition family_chi_first_triangle_whiskered_arrow :=
  PullbackLiftTotalArrow.move_lift_leg variance side W E (nested (carried c)) (nested (carried z)) (flat c) (flat z)
    (reassociate c) (reassociate z) whiskered_arrow.

Definition family_chi_first_triangle_whiskering :=
  lift_transport_arrow_equation variance side W E (nested (carried c)) (nested (carried z)) (flat c) (flat z)
    (reassociate c) (reassociate z) nested_arrow whiskered_arrow whiskering_comparison.

Local Opaque thenm.

Lemma triangle_inputs_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma S star) ->
  derivable Sigma (j_tm Gamma t (mapT S X)) ->
  Forall (derivable Sigma) (families_ok Gamma [Fibration X variance side G]) ->
  derivable Sigma (j_tm Gamma E star) /\
  derivable Sigma (j_tm Gamma V star) /\
  derivable Sigma (j_tm Gamma W star) /\
  derivable Sigma (j_tm Gamma A star) /\
  derivable Sigma (j_tm Gamma endpoint (mapT V E)) /\
  derivable Sigma (j_tm Gamma c (mapT W E)) /\
  derivable Sigma (j_tm Gamma z (mapT W E)) /\
  derivable Sigma (j_tm Gamma w (arrv variance side W E c z)) /\
  derivable Sigma (j_tm Gamma forward (mapT W A)) /\
  derivable Sigma (j_tm Gamma backward (mapT A W)).
Proof.
  intros registry X_type S_type t_type family.
  pose proof (fun i => fibration_part_typed Sigma Gamma X variance side G i family) as parts.
  pose proof (parts 0 ltac:(cbv; lia)) as E_type.
  pose proof (parts 1 ltac:(cbv; lia)) as p_type.
  pose proof (parts 2 ltac:(cbv; lia)) as a_type.
  destruct (fibration_comma_typed Sigma Gamma variance side E X p registry E_type X_type p_type) as (T_type & _).
  destruct (family_pullback_comma_typed Sigma Gamma variance side E S X p t registry
    E_type S_type X_type p_type t_type) as (V_type & _ & _ & _ & h_type & _).
  pose proof (thenm_typed Sigma Gamma V T E h a V_type T_type E_type h_type a_type) as endpoint_type.
  destruct (lax_comma_generators_typed Sigma Gamma variance side V E endpoint registry V_type E_type endpoint_type)
    as (W_type & t_J_type & z_type & w_type).
  pose proof (thenm_typed Sigma Gamma W V E (gen J 1) endpoint W_type V_type E_type t_J_type endpoint_type) as c_type.
  destruct (family_chi_restriction_cone_typed variance side S X t G Sigma Gamma registry X_type S_type t_type family)
    as (forward_type & _).
  destruct (family_chi_restriction_reverse_typed variance side S X t G Sigma Gamma registry X_type S_type t_type family)
    as (_ & backward_type).
  destruct (Logic.proj1 (maps_formation_iff Sigma Gamma [A] W)
    (Logic.proj2 (term_presupposition _ _ _ _ registry backward_type))) as (_ & _ & A_source).
  pose proof (Forall_inv A_source) as A_type.
  repeat split; assumption.
Qed.

Theorem family_chi_first_triangle_arrow_pasting_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma S star) ->
  derivable Sigma (j_tm Gamma t (mapT S X)) ->
  Forall (derivable Sigma) (families_ok Gamma [Fibration X variance side G]) ->
  derivable Sigma (j_tm Gamma family_chi_first_triangle_arrow_pasting family_chi_first_triangle_arrow_pasting_type).
Proof.
  intros registry X_type S_type t_type family.
  destruct (triangle_inputs_typed Sigma Gamma registry X_type S_type t_type family)
    as (E_type & _ & W_type & A_type & _ & c_type & z_type & w_type & forward_type & backward_type).
  destruct (family_chi_first_triangle_coordinates_typed variance side S X t G Sigma Gamma registry X_type S_type t_type family)
    as (_ & _ & _ & reverse_readout & _).
  exact (chi_triangle_arrow_pasting_typed variance side W A W E forward backward c z w reverse_arrow
    (family_chi_reverse_arrow_readout variance side S X t G) Sigma Gamma registry W_type A_type W_type E_type
    forward_type backward_type c_type z_type w_type reverse_readout).
Qed.
Lemma first_triangle_whiskering_checks Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma S star) ->
  derivable Sigma (j_tm Gamma t (mapT S X)) ->
  Forall (derivable Sigma) (families_ok Gamma [Fibration X variance side G]) ->
  derivable Sigma (j_tm Gamma family_chi_first_triangle_whiskering (eqT (arrv variance side W E (flat c) (flat z))
    family_chi_first_triangle_reassociated_arrow family_chi_first_triangle_whiskered_arrow)) /\
  derivable Sigma (j_tm Gamma whiskered_source (eqm W E (nested (carried c)) (nested old_source))) /\
  derivable Sigma (j_tm Gamma whiskered_target (eqm W E (nested (carried z)) (nested z_A))).
Proof.
  intros registry X_type S_type t_type family.
  destruct (triangle_inputs_typed Sigma Gamma registry X_type S_type t_type family)
    as (E_type & V_type & W_type & A_type & endpoint_type & c_type & z_type & _ & forward_type & backward_type).
  pose proof backward_type as lift.
  change (derivable Sigma (j_tm Gamma (lft J [w_A; z_A; t_A; A] 0) (mapT A W))) in lift.
  apply term_derivation_iff in lift as (ps & row & premises).
  destruct (lift_rule_inputs _ _ _ _ _ _ _ row premises) as (_ & _ & _ & fields).
  destruct (read_left_cone Sigma Gamma variance side E V endpoint A t_A z_A w_A fields)
    as (_ & t_A_type & z_A_type & w_A_type).
  destruct (left_lift_arrow_paths_typed variance side E V endpoint A t_A z_A w_A
    Sigma Gamma registry V_type E_type endpoint_type A_type t_A_type z_A_type w_A_type) as (source_type & target_type).
  pose proof (thenm_typed Sigma Gamma A V E t_A endpoint A_type V_type E_type t_A_type endpoint_type) as old_type.
  pose proof (thenm_typed Sigma Gamma A W E backward c A_type W_type E_type backward_type c_type) as car_c.
  pose proof (thenm_typed Sigma Gamma A W E backward z A_type W_type E_type backward_type z_type) as car_z.
  pose proof (moved_arrow_precomposition_typed Sigma Gamma variance side W A E forward old_source z_A (carried c)
    (carried z) source_path target_path w_A W_type A_type E_type forward_type old_type z_A_type car_c car_z
    source_type target_type w_A_type) as whisker_typed.
  pose proof (thenm_typed Sigma Gamma W A E forward (carried c) W_type A_type E_type forward_type car_c) as nested_c.
  pose proof (thenm_typed Sigma Gamma W A E forward (carried z) W_type A_type E_type forward_type car_z) as nested_z.
  pose proof (thenm_typed Sigma Gamma W A W forward backward W_type A_type W_type forward_type backward_type) as roundtrip_type.
  pose proof (thenm_typed Sigma Gamma W W E roundtrip c W_type W_type E_type roundtrip_type c_type) as flat_c.
  pose proof (thenm_typed Sigma Gamma W W E roundtrip z W_type W_type E_type roundtrip_type z_type) as flat_z.
  pose proof (assoc3_typed Sigma Gamma W A W E forward backward c W_type A_type W_type E_type
    forward_type backward_type c_type) as re_c.
  pose proof (assoc3_typed Sigma Gamma W A W E forward backward z W_type A_type W_type E_type
    forward_type backward_type z_type) as re_z.
  split.
  - exact (lift_transport_arrow_equation_typed Sigma Gamma variance side W E (nested (carried c)) (nested (carried z))
      (flat c) (flat z) (reassociate c) (reassociate z) nested_arrow whiskered_arrow whiskering_comparison
      registry W_type E_type nested_c nested_z flat_c flat_z re_c re_z whisker_typed).
  - split.
    + exact (wh_typed Sigma Gamma W A E forward (carried c) old_source source_path
        registry W_type A_type E_type forward_type car_c old_type source_type).
    + exact (wh_typed Sigma Gamma W A E forward (carried z) z_A target_path
        registry W_type A_type E_type forward_type car_z z_A_type target_type).
Qed.

Theorem family_chi_first_triangle_whiskering_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma S star) ->
  derivable Sigma (j_tm Gamma t (mapT S X)) ->
  Forall (derivable Sigma) (families_ok Gamma [Fibration X variance side G]) ->
  derivable Sigma (j_tm Gamma family_chi_first_triangle_whiskering (eqT (arrv variance side W E (flat c) (flat z))
    family_chi_first_triangle_reassociated_arrow family_chi_first_triangle_whiskered_arrow)).
Proof.
  intros registry X_type S_type t_type family.
  exact (Logic.proj1 (first_triangle_whiskering_checks Sigma Gamma registry X_type S_type t_type family)).
Qed.

Local Definition carried_arrow := pre_lift_cell variance side W W E roundtrip c z w.

Definition family_chi_first_triangle_whiskered_readout :=
  directed_arrow_equality_chain variance side W E (flat c) (flat z) carried_arrow
    family_chi_first_triangle_reassociated_arrow family_chi_first_triangle_whiskered_arrow
    family_chi_first_triangle_arrow_pasting family_chi_first_triangle_whiskering.

Theorem family_chi_first_triangle_whiskered_readout_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma S star) ->
  derivable Sigma (j_tm Gamma t (mapT S X)) ->
  Forall (derivable Sigma) (families_ok Gamma [Fibration X variance side G]) ->
  derivable Sigma (j_tm Gamma family_chi_first_triangle_whiskered_readout
    (eqT (arrv variance side W E (flat c) (flat z)) carried_arrow family_chi_first_triangle_whiskered_arrow)).
Proof.
  intros registry X_type S_type t_type family.
  destruct (triangle_inputs_typed Sigma Gamma registry X_type S_type t_type family)
    as (E_type & _ & W_type & A_type & _ & c_type & z_type & _ & forward_type & backward_type).
  pose proof (thenm_typed Sigma Gamma W A W forward backward W_type A_type W_type forward_type backward_type) as roundtrip_type.
  pose proof (thenm_typed Sigma Gamma W W E roundtrip c W_type W_type E_type roundtrip_type c_type) as flat_c.
  pose proof (thenm_typed Sigma Gamma W W E roundtrip z W_type W_type E_type roundtrip_type z_type) as flat_z.
  pose proof (family_chi_first_triangle_arrow_pasting_typed Sigma Gamma registry X_type S_type t_type family) as first.
  pose proof (family_chi_first_triangle_whiskering_typed Sigma Gamma registry X_type S_type t_type family) as second.
  destruct (LaxCommaProjectionTransport.directed_equality_endpoints Sigma Gamma variance side W E (flat c) (flat z)
    carried_arrow family_chi_first_triangle_reassociated_arrow family_chi_first_triangle_arrow_pasting registry first)
    as (left_type & middle_type).
  destruct (LaxCommaProjectionTransport.directed_equality_endpoints Sigma Gamma variance side W E (flat c) (flat z)
    family_chi_first_triangle_reassociated_arrow family_chi_first_triangle_whiskered_arrow
    family_chi_first_triangle_whiskering registry second) as (_ & right_type).
  exact (directed_arrow_equality_chain_typed Sigma Gamma variance side W E (flat c) (flat z) carried_arrow
    family_chi_first_triangle_reassociated_arrow family_chi_first_triangle_whiskered_arrow
    family_chi_first_triangle_arrow_pasting family_chi_first_triangle_whiskering registry W_type E_type
    flat_c flat_z left_type middle_type right_type first second).
Qed.
Local Abbreviation canonical_source := (FamilyChiTriangleCoordinates.start_path variance side S X t G).
Local Abbreviation canonical_target := (FamilyChiTriangleCoordinates.finish_path variance side S X t G).
Local Abbreviation normalized_source := (family_chi_first_triangle_normalized_source_path variance side S X t G).

Definition family_chi_first_triangle_normalized_arrow :=
  PullbackLiftTotalArrow.move_lift_leg variance side W E (flat c) (flat z) c z
    normalized_source canonical_target family_chi_first_triangle_whiskered_arrow.

Definition family_chi_first_triangle_arrow_normalization :=
  directed_endpoint_transport_congruence variance side W E (flat c) (flat z) c z
    canonical_source canonical_target normalized_source canonical_target carried_arrow
    family_chi_first_triangle_whiskered_arrow
    (family_chi_first_triangle_source_posting variance side S X t G)
    (reflT (eqm W E z (flat z)) canonical_target) family_chi_first_triangle_whiskered_readout.

Theorem family_chi_first_triangle_arrow_normalization_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma S star) ->
  derivable Sigma (j_tm Gamma t (mapT S X)) ->
  Forall (derivable Sigma) (families_ok Gamma [Fibration X variance side G]) ->
  derivable Sigma (j_tm Gamma family_chi_first_triangle_arrow_normalization
    (eqT (arrv variance side W E c z) (family_chi_first_triangle_transported_arrow variance side S X t G)
      family_chi_first_triangle_normalized_arrow)).
Proof.
  intros registry X_type S_type t_type family.
  destruct (triangle_inputs_typed Sigma Gamma registry X_type S_type t_type family)
    as (E_type & _ & W_type & A_type & _ & c_type & z_type & _ & forward_type & backward_type).
  pose proof (thenm_typed Sigma Gamma W A W forward backward W_type A_type W_type forward_type backward_type) as roundtrip_type.
  pose proof (thenm_typed Sigma Gamma W W E roundtrip c W_type W_type E_type roundtrip_type c_type) as flat_c.
  pose proof (thenm_typed Sigma Gamma W W E roundtrip z W_type W_type E_type roundtrip_type z_type) as flat_z.
  pose proof (family_chi_first_triangle_whiskered_readout_typed Sigma Gamma registry X_type S_type t_type family) as whiskered.
  destruct (LaxCommaProjectionTransport.directed_equality_endpoints Sigma Gamma variance side W E (flat c) (flat z)
    carried_arrow family_chi_first_triangle_whiskered_arrow family_chi_first_triangle_whiskered_readout registry whiskered)
    as (carried_type & whiskered_type).
  pose proof (family_chi_first_triangle_source_posting_typed variance side S X t G Sigma Gamma
    registry X_type S_type t_type family) as posting.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry posting)) as source_formed.
  destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ source_formed) as (_ & source_type & normalized_type & _).
  destruct (family_chi_first_triangle_coordinates_typed variance side S X t G Sigma Gamma
    registry X_type S_type t_type family) as (_ & total & _).
  pose proof (reverse_map_equality_typed Sigma Gamma W E (flat z) z _ W_type E_type flat_z z_type total) as target_type.
  pose proof (LiftArrowTransformEquations.map_path_refl_typed Sigma Gamma W E z (flat z) canonical_target registry target_type) as target_refl.
  exact (directed_endpoint_transport_congruence_typed Sigma Gamma variance side W E (flat c) (flat z) c z
    canonical_source canonical_target normalized_source canonical_target carried_arrow
    family_chi_first_triangle_whiskered_arrow _ _ _ W_type E_type flat_c flat_z c_type z_type
    source_type target_type normalized_type target_type carried_type whiskered_type posting target_refl whiskered).
Qed.
End FirstTriangle.
End FamilyChiTriangleArrow.

Module ChiTriangleOldArrow.
(* Read the old lift's directed entry through the forward cone projection. *)
Import Lia.
Import Judgments.
Import CompleteSubstitution ConeSubstitution ContractionReflexivityTyping DirectedArrowEquality FibrationCommaFormation FibrationPremiseTyping FibrationUnaryWhiskering LaxCommaProjectionTransport LiftArrowTransformEquations PasteSubstitution Presupposition ProductProjectionTyping PullbackConeBaseNaturality PullbackEndpointProjectionPasting PullbackLiftTotalArrow ResidualFormation ResultTypeFormation RunSound SphereBridgeTyping SelfPullSupportingCoherences SubstitutionJudgment TermFormation UnaryWhiskeringEquations.
Import ChiLeftArrowReadout ChiRestrictionTermSubstitution WeightedArrowComparison FamilyChiTriangleCoordinates FibrationCommaTyping.
Import FamilyChiRestrictionCones.
Import FamilyChiRestrictionCone.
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
Definition old_source := thenm U T E (gen L 1) a.
Definition old_target := gen L 2.
Definition old_arrow := gen L 3.
Definition projected q := thenm W U E composite q.
Definition restricted q := thenm W U E left q.
Definition projected_path q := post W U E q composite left comparison.
Definition projection_move :=
  move variance side W E (restricted old_source) (restricted old_target) (projected old_source) (projected old_target)
    (projected_path old_source) (projected_path old_target).
Local Definition precompose f := pre_lift_cell variance side W U E f old_source old_target old_arrow.
Definition lifted_arrow :=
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
End ChiTriangleOldArrow.

Module FamilyChiTriangleForwardArrow.
(* Read the whiskered reverse input through the original directed generator. *)
Import Judgments.
Import CompleteSubstitution ConeSubstitution ContractionReflexivityTyping DirectedArrowEquality FibrationUnaryWhiskering LaxCommaProjectionTransport LiftArrowTransformEquations PasteSubstitution Presupposition ProductProjectionTyping PullbackLiftTotalArrow ResultTypeFormation RunSound SelfPullCellCoherences SelfPullDataSubstitution SelfPullSupportingCoherences SubstitutionJudgment TermFormation UnaryArrowTransport UnaryMapEquations UnaryWhiskeringEquations.
Import ChiRestrictionTermSubstitution FamilyChiTriangleCoordinates WeightedArrowComparison.
Import FamilyChiRestrictionCones.
Import ChiTriangleOldArrow FamilyChiRestrictionReverse FamilyChiTriangleArrow MovedArrowPrecomposition.
Import ListNotations.
Local Abbreviation v := var.
Local Abbreviation move := PullbackLiftTotalArrow.move_lift_leg.

Section ForwardInput.
Context (variance : sign) (side : side) (W A U E f d a b w c path returned readout : tm).
Definition on_d q := thenm A U E d q.
Definition on_f q := thenm W A E f q.
Definition double q := on_f (on_d q).
Definition composite := thenm W A U f d.
Definition projected q := thenm W U E composite q.
Definition back q := reverse_map_equality W E (projected q) (double q) (assoc3 W A U E f d q).
Local Definition arr_on_d := pre_lift_cell variance side A U E d a b w.
Local Definition arr_on_projection := pre_lift_cell variance side W U E composite a b w.
Local Definition double_arrow := pre_lift_cell variance side W A E f (on_d a) (on_d b) arr_on_d.
Definition untouched := reflT (mapT A E) (on_d b).
Local Definition moved_after_d :=
  move variance side A E (on_d a) (on_d b) c (on_d b) path untouched arr_on_d.
Local Definition input_arrow := pre_lift_cell variance side W A E f c (on_d b) moved_after_d.
Definition reassociation :=
  move variance side W E (projected a) (projected b) (double a) (double b) (back a) (back b).
Definition source_move :=
  move variance side W E (double a) (double b) (on_f c) (double b)
    (wh W A E f c (on_d a) path) (wh W A E f (on_d b) (on_d b) untouched).
Definition read_as_return := source_move (reassociation returned).
Local Definition read_as_return_type :=
  eqT (arrv variance side W E (on_f c) (double b)) input_arrow read_as_return.
End ForwardInput.

Local Definition reassociation_parameters variance side :=
  [star; star; star; star; mapT (v 0) (v 1); mapT (v 1) (v 2); mapT (v 2) (v 3); mapT (v 2) (v 3);
   arrv variance side (v 2) (v 3) (v 6) (v 7)].
Local Definition reassociation_type variance side W A U E f d a b w :=
  eqT (arrv variance side W E (double W A U E f d a) (double W A U E f d b))
    (double_arrow variance side W A U E f d a b w)
    (reassociation variance side W A U E f d a b (arr_on_projection variance side W A U E f d a b w)).
Local Definition reverse_associativity variance side W A U E f d a b w :=
  gencoh (reassociation_parameters variance side)
    (reassociation_type variance side (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8))
    [W; A; U; E; f; d; a; b; w].

Section Assemble.
Context (variance : sign) (side : side) (W A U E f d a b w c path returned readout : tm).
Local Abbreviation double_c := (double W A U E f d a).
Local Abbreviation double_z := (double W A U E f d b).
Local Abbreviation d_c := (on_d A U E d a).
Local Abbreviation d_z := (on_d A U E d b).
Local Abbreviation nested := (double_arrow variance side W A U E f d a b w).
Local Abbreviation flat := (arr_on_projection variance side W A U E f d a b w).
Local Abbreviation associate := (reassociation variance side W A U E f d a b).
Local Abbreviation move_to_input := (source_move variance side W A U E f d a b c path).
Local Definition move_readout :=
  lift_transport_arrow_equation variance side W E (projected W A U E f d a) (projected W A U E f d b) double_c double_z
    (back W A U E f d a) (back W A U E f d b) flat returned readout.
Local Definition nested_readout :=
  directed_arrow_equality_chain variance side W E double_c double_z nested (associate flat) (associate returned)
    (reverse_associativity variance side W A U E f d a b w) move_readout.
Local Definition moved_readout :=
  lift_transport_arrow_equation variance side W E double_c double_z (on_f W A E f c) double_z
    (wh W A E f c d_c path) (wh W A E f d_z d_z (untouched A U E d b))
    nested (associate returned) nested_readout.
Local Definition assembled :=
  directed_arrow_equality_chain variance side W E (on_f W A E f c) double_z
    (input_arrow variance side W A U E f d a b w c path) (move_to_input nested) (move_to_input (associate returned))
    (moved_arrow_precomposition variance side W A E f d_c d_z c d_z path (untouched A U E d b)
      (arr_on_d variance side A U E d a b w))
    moved_readout.
End Assemble.

Local Definition template_type variance side :=
  reassociation_type variance side (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0).
Local Definition template variance side :=
  reverse_associativity variance side (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0).
Local Lemma template_typed variance side :
  derivable [] (j_tm (tel_ctx (reassociation_parameters variance side)) (template variance side) (template_type variance side)).
Proof.
  assert (empty : derivable [] (j_ctx [])) by (eapply derive; [apply r_empty|constructor]).
  apply (run_sound [] 65 [] _ empty).
  destruct variance, side; vm_compute; reflexivity.
Qed.

Local Lemma type_instance variance side W A U E f d a b w :
  (template_type variance side)[^ [w; b; a; d; f; E; U; A; W]] =
  reassociation_type variance side W A U E f d a b w.
Proof.
  unfold template_type, reassociation_type, reassociation, double_arrow, on_d, arr_on_projection, double, on_f,
    back, projected, composite.
  cbv zeta.
  rewrite subst_eqT, WeightedArrowComparison.arrv_substitution, move_arrow_substitution.
  rewrite !UnaryWhiskeringEquations.pre_lift_cell_substitution, !reverse_map_equality_substitution,
    !subst_assoc3, !subst_thenm.
  reflexivity.
Qed.

Local Lemma reverse_associativity_typed Sigma Gamma variance side W A U E f d a b w :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma A star) ->
  derivable Sigma (j_tm Gamma U star) -> derivable Sigma (j_tm Gamma E star) ->
  derivable Sigma (j_tm Gamma f (mapT W A)) -> derivable Sigma (j_tm Gamma d (mapT A U)) ->
  derivable Sigma (j_tm Gamma a (mapT U E)) -> derivable Sigma (j_tm Gamma b (mapT U E)) ->
  derivable Sigma (j_tm Gamma w (arrv variance side U E a b)) ->
  derivable Sigma (j_tm Gamma (reverse_associativity variance side W A U E f d a b w)
    (reassociation_type variance side W A U E f d a b w)).
Proof.
  intros registry W_type A_type U_type E_type f_type d_type a_type b_type w_type.
  pose proof (derivable_registry_extension [] Sigma _ (template_typed variance side)) as generic.
  set (args := [w; b; a; d; f; E; U; A; W]).
  assert (input : derivable Sigma (j_sub Gamma args (tel_ctx (reassociation_parameters variance side)))).
  { apply substitution_iff. split; [exact (term_context _ _ _ _ generic)|].
    destruct variance, side; repeat (apply arguments_ext_iff; split; [|assumption]);
      apply arguments_empty_iff; exact (term_context _ _ _ _ W_type). }
  pose proof (substitute_complete_term Sigma registry _ _ _ _ _ input generic) as checked.
  unfold args in checked. now rewrite type_instance in checked.
Qed.

Local Opaque thenm.

Local Lemma forward_input_readout_typed Sigma Gamma variance side W A U E f d a b w c path returned readout :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma A star) ->
  derivable Sigma (j_tm Gamma U star) -> derivable Sigma (j_tm Gamma E star) ->
  derivable Sigma (j_tm Gamma f (mapT W A)) -> derivable Sigma (j_tm Gamma d (mapT A U)) ->
  derivable Sigma (j_tm Gamma a (mapT U E)) -> derivable Sigma (j_tm Gamma b (mapT U E)) ->
  derivable Sigma (j_tm Gamma w (arrv variance side U E a b)) ->
  derivable Sigma (j_tm Gamma c (mapT A E)) ->
  derivable Sigma (j_tm Gamma path (eqm A E c (on_d A U E d a))) ->
  derivable Sigma (j_tm Gamma readout
    (eqT (arrv variance side W E (projected W A U E f d a) (projected W A U E f d b))
      (arr_on_projection variance side W A U E f d a b w) returned)) ->
  derivable Sigma (j_tm Gamma (assembled variance side W A U E f d a b w c path returned readout)
    (read_as_return_type variance side W A U E f d a b w c path returned)).
Proof.
  intros registry W_type A_type U_type E_type f_type d_type a_type b_type w_type c_type path_type readout_type.
  pose proof (fun q q_type => thenm_typed Sigma Gamma A U E d q A_type U_type E_type d_type q_type) as on_d_typed.
  pose proof (fun q q_type => thenm_typed Sigma Gamma W A E f q W_type A_type E_type f_type q_type) as on_f_typed.
  pose proof (thenm_typed Sigma Gamma W A U f d W_type A_type U_type f_type d_type) as composite_type.
  pose proof (fun q q_type => thenm_typed Sigma Gamma W U E (composite W A U f d) q
    W_type U_type E_type composite_type q_type) as projected_typed.
  pose proof (fun q q_type => reverse_map_equality_typed Sigma Gamma W E (projected W A U E f d q) (double W A U E f d q)
    (assoc3 W A U E f d q) W_type E_type (projected_typed q q_type) (on_f_typed _ (on_d_typed q q_type))
    (assoc3_typed Sigma Gamma W A U E f d q W_type A_type U_type E_type f_type d_type q_type)) as back_typed.
  pose proof (reverse_associativity_typed Sigma Gamma variance side W A U E f d a b w registry
    W_type A_type U_type E_type f_type d_type a_type b_type w_type) as change_map.
  pose proof (lift_transport_arrow_equation_typed Sigma Gamma variance side W E
    (projected W A U E f d a) (projected W A U E f d b) (double W A U E f d a) (double W A U E f d b)
    (back W A U E f d a) (back W A U E f d b) _ _ readout registry W_type E_type (projected_typed a a_type)
    (projected_typed b b_type) (on_f_typed _ (on_d_typed a a_type)) (on_f_typed _ (on_d_typed b b_type))
    (back_typed a a_type) (back_typed b b_type) readout_type) as move_old.
  destruct (LaxCommaProjectionTransport.directed_equality_endpoints Sigma Gamma variance side W E
    (double W A U E f d a) (double W A U E f d b) _ _ _ registry change_map) as (nested_checked & middle_checked).
  destruct (LaxCommaProjectionTransport.directed_equality_endpoints Sigma Gamma variance side W E
    (double W A U E f d a) (double W A U E f d b) _ _ _ registry move_old) as (_ & old_checked).
  pose proof (directed_arrow_equality_chain_typed Sigma Gamma variance side W E
    (double W A U E f d a) (double W A U E f d b) _ _ _ _ _ registry W_type E_type
    (on_f_typed _ (on_d_typed a a_type)) (on_f_typed _ (on_d_typed b b_type))
    nested_checked middle_checked old_checked change_map move_old) as read_nested.
  pose proof (pre_lift_cell_typed Sigma Gamma variance side A U E d a b w registry
    A_type U_type E_type d_type a_type b_type w_type) as old_arrow_checked.
  pose proof (unary_map_refl_typed Sigma Gamma A E (on_d A U E d b) A_type E_type (on_d_typed b b_type)) as target_refl.
  pose proof (moved_arrow_precomposition_typed Sigma Gamma variance side W A E f (on_d A U E d a) (on_d A U E d b) c
    (on_d A U E d b) path (untouched A U E d b) (arr_on_d variance side A U E d a b w) W_type A_type E_type f_type
    (on_d_typed a a_type) (on_d_typed b b_type) c_type (on_d_typed b b_type) path_type target_refl old_arrow_checked)
    as whiskered.
  pose proof (wh_typed Sigma Gamma W A E f c (on_d A U E d a) path
    registry W_type A_type E_type f_type c_type (on_d_typed a a_type) path_type) as source_move_checked.
  pose proof (wh_typed Sigma Gamma W A E f (on_d A U E d b) (on_d A U E d b) (untouched A U E d b)
    registry W_type A_type E_type f_type (on_d_typed b b_type) (on_d_typed b b_type) target_refl) as target_move_checked.
  pose proof (lift_transport_arrow_equation_typed Sigma Gamma variance side W E
    (double W A U E f d a) (double W A U E f d b) (on_f W A E f c) (double W A U E f d b)
    _ _ _ _ _ registry W_type E_type (on_f_typed _ (on_d_typed a a_type)) (on_f_typed _ (on_d_typed b b_type))
    (on_f_typed c c_type) (on_f_typed _ (on_d_typed b b_type)) source_move_checked target_move_checked read_nested) as transported.
  destruct (LaxCommaProjectionTransport.directed_equality_endpoints Sigma Gamma variance side W E
    (on_f W A E f c) (double W A U E f d b) _ _ _ registry whiskered) as (input_checked & moved_checked).
  destruct (LaxCommaProjectionTransport.directed_equality_endpoints Sigma Gamma variance side W E
    (on_f W A E f c) (double W A U E f d b) _ _ _ registry transported) as (_ & return_checked).
  exact (directed_arrow_equality_chain_typed Sigma Gamma variance side W E
    (on_f W A E f c) (double W A U E f d b) _ _ _ _ _ registry W_type E_type
    (on_f_typed c c_type) (on_f_typed _ (on_d_typed b b_type)) input_checked moved_checked return_checked whiskered transported).
Qed.

Section Family.
Context (variance : sign) (side : side) (S X t : tm) (G : list tm).
Local Abbreviation E := (part_of G 0).
Local Abbreviation W := (FamilyChiTriangleCoordinates.W variance side S X t G).
Local Abbreviation A := (FamilyChiTriangleCoordinates.A variance side S X t G).
Local Abbreviation U := (gen (FamilyChiTriangleCoordinates.L variance side X G) 0).
Local Abbreviation forward := (FamilyChiTriangleCoordinates.forward variance side S X t G).
Local Abbreviation d := (FamilyChiRestrictionReverse.d variance side S X t G).
Local Abbreviation a := (ChiTriangleOldArrow.old_source variance side X G).
Local Abbreviation b := (ChiTriangleOldArrow.old_target variance side X G).
Local Abbreviation w := (ChiTriangleOldArrow.old_arrow variance side X G).
Local Abbreviation c := (FamilyChiRestrictionReverse.restricted_start variance side S X t G).
Local Abbreviation path := (FamilyChiRestrictionReverse.source_path variance side S X t G).
Local Abbreviation returned := (family_chi_first_triangle_projected_old_arrow variance side S X t G).
Local Abbreviation readout := (family_chi_first_triangle_projected_old_arrow_readout variance side S X t G).

Definition family_chi_first_triangle_returned_forward_arrow :=
  read_as_return variance side W A U E forward d a b c path returned.
Definition family_chi_first_triangle_forward_arrow_readout :=
  assembled variance side W A U E forward d a b w c path returned readout.

Local Opaque thenm.

Theorem family_chi_first_triangle_forward_arrow_readout_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma S star) ->
  derivable Sigma (j_tm Gamma t (mapT S X)) ->
  Forall (derivable Sigma) (families_ok Gamma [Fibration X variance side G]) ->
  derivable Sigma (j_tm Gamma family_chi_first_triangle_forward_arrow_readout
    (eqT (arrv variance side W E (on_f W A E forward c) (double W A U E forward d b))
      (FamilyChiTriangleArrow.forward_arrow variance side S X t G) family_chi_first_triangle_returned_forward_arrow)).
Proof.
  intros registry X_type S_type t_type family.
  destruct (FamilyChiTriangleArrow.triangle_inputs_typed variance side S X t G Sigma Gamma registry X_type S_type t_type family)
    as (E_type & _ & W_type & A_type & _ & _ & _ & _ & forward_type & _).
  destruct (family_chi_restriction_reverse_input_typed variance side S X t G Sigma Gamma registry X_type S_type t_type family)
    as [U_type d_type a_type b_type w_type path_type].
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry path_type)) as path_formed.
  destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ path_formed) as (_ & c_type & _ & _).
  pose proof (family_chi_first_triangle_projected_old_arrow_readout_typed variance side S X t G Sigma Gamma
    registry X_type S_type t_type family) as projected_readout.
  pose proof (forward_input_readout_typed Sigma Gamma variance side W A U E forward d a b w c path returned readout registry
    W_type A_type U_type E_type forward_type d_type a_type b_type w_type c_type path_type projected_readout) as assembled_typed.
  assert (input_shape :
    input_arrow variance side W A U E forward d a b w c path = FamilyChiTriangleArrow.forward_arrow variance side S X t G).
  { unfold input_arrow, moved_after_d, on_d, arr_on_d, untouched, FamilyChiTriangleArrow.forward_arrow,
      FamilyChiTriangleArrow.old_source, FamilyChiTriangleCoordinates.reverse_w, FamilyChiTriangleCoordinates.reverse_t,
      FamilyChiTriangleCoordinates.reverse_z, FamilyChiRestrictionReverse.restricted_arrow,
      FamilyChiRestrictionReverse.restricted_start, FamilyChiRestrictionReverse.original_arrow,
      FamilyChiRestrictionReverse.nested_start, FamilyChiRestrictionReverse.z, ChiTriangleOldArrow.old_source,
      ChiTriangleOldArrow.old_target, ChiTriangleOldArrow.old_arrow.
    reflexivity. }
  rewrite <- input_shape.
  exact assembled_typed.
Qed.
End Family.

Section CompositeEntry.
Context (variance : sign) (side : side) (S X t : tm) (G : list tm).
Local Abbreviation E := (part_of G 0).
Local Abbreviation W := (FamilyChiTriangleCoordinates.W variance side S X t G).
Local Abbreviation A := (FamilyChiTriangleCoordinates.A variance side S X t G).
Local Abbreviation J := (FamilyChiTriangleCoordinates.J variance side S X t G).
Local Abbreviation c := (FamilyChiTriangleCoordinates.first_end variance side S X t G).
Local Abbreviation z := (gen J 2).
Local Abbreviation forward := (FamilyChiTriangleCoordinates.forward variance side S X t G).
Local Abbreviation backward := (FamilyChiTriangleCoordinates.backward variance side S X t G).
Local Abbreviation nested := (FamilyChiTriangleArrow.nested variance side S X t G).
Local Abbreviation carried := (FamilyChiTriangleArrow.carried variance side S X t G).
Local Abbreviation flat := (FamilyChiTriangleArrow.flat variance side S X t G).
Local Abbreviation roundtrip := (FamilyChiTriangleArrow.roundtrip variance side S X t G).
Local Abbreviation original_source := (FamilyChiTriangleArrow.old_source variance side S X t G).
Local Abbreviation original_target := (FamilyChiTriangleCoordinates.reverse_z variance side S X t G).
Local Abbreviation source_path := (FamilyChiTriangleArrow.whiskered_source variance side S X t G).
Local Abbreviation target_path := (FamilyChiTriangleArrow.whiskered_target variance side S X t G).
Local Abbreviation reassociate := (FamilyChiTriangleArrow.reassociate variance side S X t G).
Local Abbreviation start := (family_chi_first_triangle_normalized_source_path variance side S X t G).
Local Abbreviation finish := (FamilyChiTriangleCoordinates.finish_path variance side S X t G).
Local Abbreviation forward_arrow := (FamilyChiTriangleArrow.forward_arrow variance side S X t G).
Local Abbreviation returned := (family_chi_first_triangle_returned_forward_arrow variance side S X t G).
Local Abbreviation transported_original := (family_chi_first_triangle_transported_arrow variance side S X t G).
Local Abbreviation normalized_original := (family_chi_first_triangle_normalized_arrow variance side S X t G).
Definition whisker_move :=
  move variance side W E (nested original_source) (nested original_target) (nested (carried c)) (nested (carried z))
    source_path target_path.
Definition assoc_move :=
  move variance side W E (nested (carried c)) (nested (carried z)) (flat c) (flat z)
    (reassociate c) (reassociate z).
Definition end_move := move variance side W E (flat c) (flat z) c z start finish.
Definition family_chi_first_triangle_expanded_arrow := end_move (assoc_move (whisker_move returned)).

Local Definition move_whisker_readout :=
  lift_transport_arrow_equation variance side W E (nested original_source) (nested original_target)
    (nested (carried c)) (nested (carried z)) source_path target_path forward_arrow returned
    (family_chi_first_triangle_forward_arrow_readout variance side S X t G).
Local Definition move_assoc_readout :=
  lift_transport_arrow_equation variance side W E (nested (carried c)) (nested (carried z)) (flat c) (flat z)
    (reassociate c) (reassociate z) (whisker_move forward_arrow) (whisker_move returned) move_whisker_readout.
Local Definition move_final_readout :=
  lift_transport_arrow_equation variance side W E (flat c) (flat z) c z start finish
    (assoc_move (whisker_move forward_arrow)) (assoc_move (whisker_move returned)) move_assoc_readout.

Definition family_chi_first_triangle_expanded_arrow_readout :=
  directed_arrow_equality_chain variance side W E c z transported_original normalized_original
    family_chi_first_triangle_expanded_arrow (family_chi_first_triangle_arrow_normalization variance side S X t G) move_final_readout.

Theorem family_chi_first_triangle_expanded_arrow_readout_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma S star) ->
  derivable Sigma (j_tm Gamma t (mapT S X)) ->
  Forall (derivable Sigma) (families_ok Gamma [Fibration X variance side G]) ->
  derivable Sigma (j_tm Gamma family_chi_first_triangle_expanded_arrow_readout
    (eqT (arrv variance side W E c z) transported_original family_chi_first_triangle_expanded_arrow)).
Proof.
  intros registry X_type S_type t_type family.
  destruct (FamilyChiTriangleArrow.triangle_inputs_typed variance side S X t G Sigma Gamma registry X_type S_type t_type family)
    as (E_type & _ & W_type & A_type & _ & c_type & z_type & _ & forward_type & backward_type).
  destruct (FamilyChiTriangleArrow.first_triangle_whiskering_checks variance side S X t G Sigma Gamma
    registry X_type S_type t_type family) as (_ & source_type & target_type).
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry source_type)) as source_formed.
  destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ source_formed) as (_ & nested_c & input_c & _).
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry target_type)) as target_formed.
  destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ target_formed) as (_ & nested_z & input_z & _).
  pose proof (family_chi_first_triangle_forward_arrow_readout_typed variance side S X t G Sigma Gamma
    registry X_type S_type t_type family) as input_readout.
  pose proof (lift_transport_arrow_equation_typed Sigma Gamma variance side W E (nested original_source) (nested original_target)
    (nested (carried c)) (nested (carried z)) source_path target_path _ _ _ registry W_type E_type
    input_c input_z nested_c nested_z source_type target_type input_readout) as whiskered_readout.
  pose proof (thenm_typed Sigma Gamma W A W forward backward W_type A_type W_type forward_type backward_type) as roundtrip_type.
  pose proof (thenm_typed Sigma Gamma W W E roundtrip c W_type W_type E_type roundtrip_type c_type) as flat_c.
  pose proof (thenm_typed Sigma Gamma W W E roundtrip z W_type W_type E_type roundtrip_type z_type) as flat_z.
  pose proof (assoc3_typed Sigma Gamma W A W E forward backward c W_type A_type W_type E_type
    forward_type backward_type c_type) as source_assoc.
  pose proof (assoc3_typed Sigma Gamma W A W E forward backward z W_type A_type W_type E_type
    forward_type backward_type z_type) as target_assoc.
  pose proof (lift_transport_arrow_equation_typed Sigma Gamma variance side W E (nested (carried c)) (nested (carried z))
    (flat c) (flat z) (reassociate c) (reassociate z) _ _ _ registry W_type E_type
    nested_c nested_z flat_c flat_z source_assoc target_assoc whiskered_readout) as associated_readout.
  pose proof (family_chi_first_triangle_source_posting_typed variance side S X t G Sigma Gamma
    registry X_type S_type t_type family) as posting.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry posting)) as posting_formed.
  destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ posting_formed) as (_ & _ & start_type & _).
  destruct (family_chi_first_triangle_coordinates_typed variance side S X t G Sigma Gamma
    registry X_type S_type t_type family) as (_ & total & _).
  pose proof (reverse_map_equality_typed Sigma Gamma W E (flat z) z _ W_type E_type flat_z z_type total) as finish_type.
  pose proof (lift_transport_arrow_equation_typed Sigma Gamma variance side W E (flat c) (flat z) c z start finish _ _ _
    registry W_type E_type flat_c flat_z c_type z_type start_type finish_type associated_readout) as final_readout.
  pose proof (family_chi_first_triangle_arrow_normalization_typed variance side S X t G Sigma Gamma
    registry X_type S_type t_type family) as normalization.
  destruct (LaxCommaProjectionTransport.directed_equality_endpoints Sigma Gamma variance side W E c z
    _ _ _ registry normalization) as (transported_type & normalized_type).
  destruct (LaxCommaProjectionTransport.directed_equality_endpoints Sigma Gamma variance side W E c z
    _ _ _ registry final_readout) as (_ & expanded_type).
  exact (directed_arrow_equality_chain_typed Sigma Gamma variance side W E c z _ _ _ _ _ registry
    W_type E_type c_type z_type transported_type normalized_type expanded_type normalization final_readout).
Qed.
End CompositeEntry.
End FamilyChiTriangleForwardArrow.
