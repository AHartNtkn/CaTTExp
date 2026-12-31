(* Read the whiskered reverse input through the original directed generator. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CompleteSubstitution ConeSubstitution ContractionReflexivityTyping
  DirectedArrowEquality FibrationUnaryWhiskering LaxCommaProjectionTransport LiftArrowTransformEquations PasteSubstitution Presupposition ProductProjectionTyping
  PullbackLiftTotalArrow ResultTypeFormation RunSound SelfPullCellCoherences SelfPullDataSubstitution SelfPullSupportingCoherences SubstitutionJudgment
  TermFormation UnaryArrowTransport UnaryMapEquations
  UnaryWhiskeringEquations.
From CaTTExp.Derived Require Import ChiRestrictionTermSubstitution ChiTriangleOldArrow FamilyChiRestrictionReverse FamilyChiTriangleCoordinates
  FamilyChiTriangleArrow MovedArrowPrecomposition WeightedArrowComparison.
Import ListNotations.
Local Abbreviation v := var.
Local Abbreviation move := PullbackLiftTotalArrow.move_lift_leg.

Section ForwardInput.
Context (variance : sign) (side : side) (W A U E f d a b w c path returned readout : tm).
Local Definition on_d q := thenm A U E d q.
Local Definition on_f q := thenm W A E f q.
Local Definition double q := on_f (on_d q).
Local Definition composite := thenm W A U f d.
Local Definition projected q := thenm W U E composite q.
Local Definition back q := reverse_map_equality W E (projected q) (double q) (assoc3 W A U E f d q).
Local Definition arr_on_d := pre_lift_cell variance side A U E d a b w.
Local Definition arr_on_projection := pre_lift_cell variance side W U E composite a b w.
Local Definition double_arrow := pre_lift_cell variance side W A E f (on_d a) (on_d b) arr_on_d.
Local Definition untouched := reflT (mapT A E) (on_d b).
Local Definition moved_after_d :=
  move variance side A E (on_d a) (on_d b) c (on_d b) path untouched arr_on_d.
Local Definition input_arrow := pre_lift_cell variance side W A E f c (on_d b) moved_after_d.
Local Definition reassociation :=
  move variance side W E (projected a) (projected b) (double a) (double b) (back a) (back b).
Local Definition source_move :=
  move variance side W E (double a) (double b) (on_f c) (double b)
    (wh W A E f c (on_d a) path) (wh W A E f (on_d b) (on_d b) untouched).
Local Definition read_as_return := source_move (reassociation returned).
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
Local Definition whisker_move :=
  move variance side W E (nested original_source) (nested original_target) (nested (carried c)) (nested (carried z))
    source_path target_path.
Local Definition assoc_move :=
  move variance side W E (nested (carried c)) (nested (carried z)) (flat c) (flat z)
    (reassociate c) (reassociate z).
Local Definition end_move := move variance side W E (flat c) (flat z) c z start finish.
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
