From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CoherenceSound ContractionReflexivityTyping ConeSubstitution
  FibrationUnaryWhiskering GenericTemplateInstantiation PasteSubstitution LiftArrowTransformEquations
  Presupposition PullbackLiftTotalArrow RunSound SubstitutionJudgment TermFormation DirectedArrowEquality
  UnaryMapEquations GlueTyping ResultTypeFormation PullbackSquarePastingLaws TypedRenaming
  EqualityTelescopeFormation DirectedEndpointTransportLaws.
From CaTTExp.Derived Require Import ChiRestrictionTermSubstitution ChiRightTotalRebaseUnit
  ChiRightPrefixTransportTyping ChiRestrictionEquation ChiRightConeRebase.

Section ChiUnitTransportEquationProofs.
(* Transport an equation along two endpoint loops equal to reflexivity. *)
Import ListNotations.
Local Abbreviation v := var.
Local Abbreviation move := PullbackLiftTotalArrow.move_lift_leg.

Section Unit.
Context (variance : sign) (side : side) (W X a b l r z : tm).
Definition move_unit_type := eqT (arrv variance side W X a b) z (move variance side W X a b a b l r z).
End Unit.

Local Definition unit_parameters variance side :=
  [star;star;mapT (v 0) (v 1);mapT (v 0) (v 1);eqm (v 0) (v 1) (v 2) (v 2);eqm (v 0) (v 1) (v 3) (v 3);
    arrv variance side (v 0) (v 1) (v 2) (v 3);
    eqq (v 0) (v 1) (v 2) (v 2) (v 4) (reflT (mapT (v 0) (v 1)) (v 2));
    eqq (v 0) (v 1) (v 3) (v 3) (v 5) (reflT (mapT (v 0) (v 1)) (v 3))].
Local Definition unit_template variance side := lower_ty 9
  (move_unit_type variance side (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6)).
Definition move_unit variance side W X a b l r z L R :=
  coh (tel_ctx (unit_parameters variance side)) (unit_template variance side) [R;L;z;r;l;b;a;X;W].
Local Lemma unit_coherent variance side : side_holds (s_coherent (tel_ctx (unit_parameters variance side)) (unit_template variance side)).
Proof. apply (coherent_b_sound 75). destruct variance, side; vm_compute; reflexivity. Qed.
Local Lemma unit_formed variance side : derivable [] (j_ty (tel_ctx (unit_parameters variance side)) (unit_template variance side)).
Proof.
  apply (run_sound [] 60 []).
  - eapply derive; [apply r_empty|constructor].
  - destruct variance, side; vm_compute; reflexivity.
Qed.

Section Equation.
Context (variance : sign) (side : side) (W X a b l r x y e L R : tm).
Local Abbreviation m z := (move variance side W X a b a b l r z).
Local Definition transported := lift_transport_arrow_equation variance side W X a b a b l r x y e.
Local Definition pasted := glue (view (arrv variance side W X a b)) [x;m x;y;m y]
  [(0,1,move_unit variance side W X a b l r x L R);(0,2,e);(2,3,move_unit variance side W X a b l r y L R)] 1 3.
Definition transport_unit_equation_type :=
  eqT (eqT (arrv variance side W X a b) (m x) (m y)) transported pasted.
End Equation.

Local Definition parameters variance side :=
  [star;star;mapT (v 0) (v 1);mapT (v 0) (v 1);eqm (v 0) (v 1) (v 2) (v 2);eqm (v 0) (v 1) (v 3) (v 3);
    arrv variance side (v 0) (v 1) (v 2) (v 3);arrv variance side (v 0) (v 1) (v 2) (v 3);
    eqT (arrv variance side (v 0) (v 1) (v 2) (v 3)) (v 6) (v 7);
    eqq (v 0) (v 1) (v 2) (v 2) (v 4) (reflT (mapT (v 0) (v 1)) (v 2));
    eqq (v 0) (v 1) (v 3) (v 3) (v 5) (reflT (mapT (v 0) (v 1)) (v 3))].
Local Definition template variance side := lower_ty 11
  (transport_unit_equation_type variance side (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) (v 9) (v 10)).
Local Lemma comparison_coherent variance side : side_holds (s_coherent (tel_ctx (parameters variance side)) (template variance side)).
Proof. apply (coherent_b_sound 100). destruct variance, side; vm_compute; reflexivity. Qed.
Local Lemma comparison_formed variance side :
  derivable [] (j_ty (tel_ctx (parameters variance side)) (template variance side)).
Proof.
  apply (run_sound [] 140 []).
  - eapply derive; [apply r_empty|constructor].
  - destruct variance, side; vm_compute; reflexivity.
Qed.

Definition transport_unit_equation variance side W X a b l r x y e L R :=
  coh (tel_ctx (parameters variance side)) (template variance side) [R;L;e;y;x;r;l;b;a;X;W].

Local Lemma unit_substitution f variance side W X a b l r z L R :
  sub f (move_unit variance side W X a b l r z L R) =
  move_unit variance side (sub f W) (sub f X) (sub f a) (sub f b) (sub f l) (sub f r) (sub f z)
    (sub f L) (sub f R).
Proof. reflexivity. Qed.

Local Lemma comparison_substitution f variance side W X a b l r x y e L R :
  sub_ty f (transport_unit_equation_type variance side W X a b l r x y e L R) =
  transport_unit_equation_type variance side (sub f W) (sub f X) (sub f a) (sub f b) (sub f l) (sub f r)
    (sub f x) (sub f y) (sub f e) (sub f L) (sub f R).
Proof.
  unfold transport_unit_equation_type, transported, pasted.
  rewrite !subst_eqT, !equation_transport_substitution, !move_arrow_substitution,
    !subst_glue, <- !view_substitution.
  cbn [sub_args map].
  now rewrite !move_arrow_substitution, !FibrationUnaryWhiskering.whisker_type_substitution, !unit_substitution.
Qed.

Theorem transport_unit_equation_typed Sigma Gamma variance side W X a b l r x y e L R :
  let A := arrv variance side W X a b in
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma a (mapT W X)) -> derivable Sigma (j_tm Gamma b (mapT W X)) ->
  derivable Sigma (j_tm Gamma l (eqm W X a a)) -> derivable Sigma (j_tm Gamma r (eqm W X b b)) ->
  derivable Sigma (j_tm Gamma x A) -> derivable Sigma (j_tm Gamma y A) ->
  derivable Sigma (j_tm Gamma e (eqT A x y)) ->
  derivable Sigma (j_tm Gamma L (eqq W X a a l (reflT (mapT W X) a))) ->
  derivable Sigma (j_tm Gamma R (eqq W X b b r (reflT (mapT W X) b))) ->
  derivable Sigma (j_tm Gamma (transport_unit_equation variance side W X a b l r x y e L R)
    (transport_unit_equation_type variance side W X a b l r x y e L R)).
Proof.
  intros A W_type X_type a_type b_type l_type r_type x_type y_type e_type L_type R_type.
  set (values := [W;X;a;b;l;r;x;y;e;L;R]).
  set (args := rev values).
  replace (transport_unit_equation_type variance side W X a b l r x y e L R)
    with ((template variance side)[^args]).
  2: { unfold template, args. change 11 with (length values).
       rewrite template_lower_instance, comparison_substitution. reflexivity. }
  pose proof (derivable_registry_extension [] Sigma _ (comparison_formed variance side)) as formed.
  unfold transport_unit_equation. fold args.
  apply reflexivity_apply_coherence; [exact formed|apply comparison_coherent|].
  apply substitution_iff. split; [exact (type_context _ _ _ formed)|].
  unfold args, values, parameters.
  destruct variance, side; repeat (apply arguments_ext_iff; split; [|assumption]);
    apply arguments_empty_iff; exact (term_context _ _ _ _ W_type).
Qed.
End ChiUnitTransportEquationProofs.

Section ChiTotalUnitPrimitiveProofs.
(* Typed arrow units for endpoint paths compared with reflexivity. *)
Import ListNotations.

Lemma move_unit_typed Sigma Gamma variance side W X a b l r z L R :
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma a (mapT W X)) -> derivable Sigma (j_tm Gamma b (mapT W X)) ->
  derivable Sigma (j_tm Gamma l (eqm W X a a)) -> derivable Sigma (j_tm Gamma r (eqm W X b b)) ->
  derivable Sigma (j_tm Gamma z (arrv variance side W X a b)) ->
  derivable Sigma (j_tm Gamma L (eqq W X a a l (reflT (mapT W X) a))) ->
  derivable Sigma (j_tm Gamma R (eqq W X b b r (reflT (mapT W X) b))) ->
  derivable Sigma (j_tm Gamma (move_unit variance side W X a b l r z L R)
    (move_unit_type variance side W X a b l r z)).
Proof.
  intros W_type X_type a_type b_type l_type r_type z_type L_type R_type.
  set (args := [R;L;z;r;l;b;a;X;W]).
  assert (instance : (unit_template variance side)[^args] =
    move_unit_type variance side W X a b l r z).
  { destruct variance, side; reflexivity. }
  rewrite <- instance. unfold move_unit. fold args.
  pose proof (derivable_registry_extension [] Sigma _ (unit_formed variance side)) as formed.
  apply reflexivity_apply_coherence; [exact formed|apply unit_coherent|].
  apply substitution_iff. split; [exact (type_context _ _ _ formed)|].
  unfold args, unit_parameters.
  destruct variance, side; repeat (apply arguments_ext_iff; split; [|assumption]);
    apply arguments_empty_iff; exact (term_context _ _ _ _ W_type).
Qed.

Definition second_path_unit variance side W X a b z r R :=
  coh (tel_ctx (ChiRightTotalRebaseUnit.second_parameters variance side))
    (ChiRightTotalRebaseUnit.second_template variance side) [R;r;z;b;a;X;W].
Lemma second_path_unit_typed Sigma Gamma variance side W X a b z r R :
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma a (mapT W X)) -> derivable Sigma (j_tm Gamma b (mapT W X)) ->
  derivable Sigma (j_tm Gamma z (arrv variance side W X a b)) ->
  derivable Sigma (j_tm Gamma r (eqm W X b b)) ->
  derivable Sigma (j_tm Gamma R (eqq W X b b r (reflT (mapT W X) b))) ->
  derivable Sigma (j_tm Gamma (second_path_unit variance side W X a b z r R)
    (ChiRightTotalRebaseUnit.second_path_unit_type variance side W X a b z r)).
Proof.
  intros W_type X_type a_type b_type z_type r_type R_type.
  set (args := [R;r;z;b;a;X;W]).
  assert (instance : (ChiRightTotalRebaseUnit.second_template variance side)[^args] =
    ChiRightTotalRebaseUnit.second_path_unit_type variance side W X a b z r).
  { destruct variance, side; reflexivity. }
  rewrite <- instance. unfold second_path_unit. fold args.
  pose proof (derivable_registry_extension [] Sigma _ (ChiRightTotalRebaseUnit.second_formed variance side)) as formed.
  apply reflexivity_apply_coherence; [exact formed|apply ChiRightTotalRebaseUnit.second_coherent|].
  apply substitution_iff. split; [exact (type_context _ _ _ formed)|].
  unfold args, ChiRightTotalRebaseUnit.second_parameters.
  destruct variance, side; repeat (apply arguments_ext_iff; split; [|assumption]);
    apply arguments_empty_iff; exact (term_context _ _ _ _ W_type).
Qed.
End ChiTotalUnitPrimitiveProofs.

Section ChiTotalRightUnitPasteProofs.
(* Normalize the composite endpoint of total transport at reflexivity. *)
Import ListNotations.
Local Abbreviation v := var.

Section Right.
Context (variance : sign) (side : side) (W X a b z l q r L Q R prefix k actual_back : tm).
Local Abbreviation M := (arrv variance side W X a z).
Local Abbreviation move := (PullbackLiftTotalArrow.move_lift_leg variance side W X).
Local Abbreviation unit := (move_unit variance side W X).
Local Abbreviation k' := (move b z b z q r k).
Local Abbreviation rq := (reflT (mapT W X) b).
Local Abbreviation K := (move b z b z rq r k).
Local Abbreviation prefix' := (move a b a b l q prefix).
Local Abbreviation comp := (ChiRightConeRebase.prefix_compose variance side W X a b z).
Local Abbreviation raw := (comp prefix k).
Local Abbreviation moved := (move a z a z l r raw).
Local Abbreviation separate := (comp prefix' k').
Local Abbreviation unfolded := (comp prefix k').
Local Abbreviation final := (comp prefix K).
Local Abbreviation e0 := (unit a z l r raw L R).
Local Abbreviation e1 := (ChiRestrictionEquation.chi_transport_composite variance side W X a b z a b z l q r prefix k).
Local Definition pre_back := (directed_arrow_equality_reverse variance side W X a b prefix prefix' (unit a b l q prefix L Q)).
Local Abbreviation e2 := (ChiRestrictionEquation.chi_compose_comparison variance side W X a b z prefix' prefix k' actual_back).
Local Abbreviation k_eq :=
  (directed_endpoint_transport_congruence variance side W X b z b z q r rq r k k
    Q (reflT (eqm W X z z) r) (reflT (arrv variance side W X b z) k)).
Local Abbreviation e3 := (ChiRightConeRebase.change_outgoing variance side W X a b z prefix k' K k_eq).
Local Abbreviation expected :=
  (ChiRightConeRebase.change_outgoing variance side W X a b z prefix k K
    (coh (tel_ctx (ChiRightTotalRebaseUnit.second_parameters variance side))
      (ChiRightTotalRebaseUnit.second_template variance side) [R;r;k;z;b;X;W])).
Definition total_right_unit_paste_type :=
  eqT (eqT M raw final)
    (glue (view M) [raw;moved;separate;unfolded;final] [(0,1,e0);(1,2,e1);(2,3,e2);(3,4,e3)] 0 4)
    expected.
End Right.

Local Definition chitotalrightunitpaste_parameters variance side :=
  let q i := eqm (v 0) (v 1) (v i) (v i) in
  let refl i := reflT (mapT (v 0) (v 1)) (v i) in
  [star;star;mapT (v 0) (v 1);mapT (v 0) (v 1);mapT (v 0) (v 1);
   q 2;q 3;q 4;eqq (v 0) (v 1) (v 2) (v 2) (v 5) (refl 2);
   eqq (v 0) (v 1) (v 3) (v 3) (v 6) (refl 3);
   eqq (v 0) (v 1) (v 4) (v 4) (v 7) (refl 4);
   arrv variance side (v 0) (v 1) (v 2) (v 3);
   arrv variance side (v 0) (v 1) (v 3) (v 4);
   eqT (arrv variance side (v 0) (v 1) (v 2) (v 3))
     (PullbackLiftTotalArrow.move_lift_leg variance side (v 0) (v 1) (v 2) (v 3) (v 2) (v 3) (v 5) (v 6) (v 11)) (v 11);
   eqT (eqT (arrv variance side (v 0) (v 1) (v 2) (v 3))
     (PullbackLiftTotalArrow.move_lift_leg variance side (v 0) (v 1) (v 2) (v 3) (v 2) (v 3) (v 5) (v 6) (v 11)) (v 11))
     (v 13) (pre_back variance side (v 0) (v 1) (v 2) (v 3) (v 5) (v 6) (v 8) (v 9) (v 11))].
Local Definition chitotalrightunitpaste_template variance side := lower_ty 15
  (total_right_unit_paste_type variance side (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7)
    (v 8) (v 9) (v 10) (v 11) (v 12) (v 13)).
Local Lemma paste_coherent variance side :
  side_holds (s_coherent (tel_ctx (chitotalrightunitpaste_parameters variance side)) (chitotalrightunitpaste_template variance side)).
Proof. apply (coherent_b_sound 120). destruct variance, side; vm_compute; reflexivity. Qed.

Definition total_right_unit_paste variance side W X a b z l q r L Q R prefix k actual_back compared :=
  coh (tel_ctx (chitotalrightunitpaste_parameters variance side)) (chitotalrightunitpaste_template variance side) [compared;actual_back;k;prefix;R;Q;L;r;q;l;z;b;a;X;W].
Local Lemma four_chain_typed Sigma Gamma variance side W X a b x0 x1 x2 x3 x4 e0 e1 e2 e3 :
  let A := arrv variance side W X a b in
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma a (mapT W X)) -> derivable Sigma (j_tm Gamma b (mapT W X)) ->
  derivable Sigma (j_tm Gamma x0 A) -> derivable Sigma (j_tm Gamma x1 A) ->
  derivable Sigma (j_tm Gamma x2 A) -> derivable Sigma (j_tm Gamma x3 A) ->
  derivable Sigma (j_tm Gamma x4 A) ->
  derivable Sigma (j_tm Gamma e0 (eqT A x0 x1)) -> derivable Sigma (j_tm Gamma e1 (eqT A x1 x2)) ->
  derivable Sigma (j_tm Gamma e2 (eqT A x2 x3)) -> derivable Sigma (j_tm Gamma e3 (eqT A x3 x4)) ->
  derivable Sigma (j_tm Gamma (glue (view A) [x0;x1;x2;x3;x4] [(0,1,e0);(1,2,e1);(2,3,e2);(3,4,e3)] 0 4)
    (eqT A x0 x4)).
Proof.
  intros A registry W_type X_type a_type b_type x0_type x1_type x2_type x3_type x4_type e0_type e1_type e2_type e3_type.
  set (xs := [x0;x1;x2;x3;x4]).
  set (es := [(0,1,e0);(1,2,e1);(2,3,e2);(3,4,e3)]).
  destruct variance, side;
    eapply glue_typed_from_coherent_template; try reflexivity;
    try exact (Logic.proj2 (term_presupposition _ _ _ _ registry x0_type)).
  all: try solve [unfold xs; repeat constructor; assumption].
  all: try solve [unfold es, xs;
    repeat (apply Forall_cons; [unfold typed_glue_edge; do 2 eexists; split; [reflexivity|split; [reflexivity|assumption]]|]); constructor].
  all: try solve [change Sigma with ([] ++ Sigma); apply derivable_registry_extension;
    apply (run_sound [] 78 []); [eapply derive; [apply r_empty|constructor]|vm_compute; reflexivity]].
  all: apply (coherent_b_sound 60); vm_compute; reflexivity.
Qed.

Local Lemma paste_type_formed Sigma Gamma variance side W X a b z l q r L Q R prefix k actual_back compared :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma a (mapT W X)) -> derivable Sigma (j_tm Gamma b (mapT W X)) ->
  derivable Sigma (j_tm Gamma z (mapT W X)) ->
  derivable Sigma (j_tm Gamma l (eqm W X a a)) -> derivable Sigma (j_tm Gamma q (eqm W X b b)) ->
  derivable Sigma (j_tm Gamma r (eqm W X z z)) ->
  derivable Sigma (j_tm Gamma L (eqq W X a a l (reflT (mapT W X) a))) ->
  derivable Sigma (j_tm Gamma Q (eqq W X b b q (reflT (mapT W X) b))) ->
  derivable Sigma (j_tm Gamma R (eqq W X z z r (reflT (mapT W X) z))) ->
  derivable Sigma (j_tm Gamma prefix (arrv variance side W X a b)) ->
  derivable Sigma (j_tm Gamma k (arrv variance side W X b z)) ->
  let B := arrv variance side W X a b in
  let C := eqT B (PullbackLiftTotalArrow.move_lift_leg variance side W X a b a b l q prefix) prefix in
  derivable Sigma (j_tm Gamma actual_back C) ->
  derivable Sigma (j_tm Gamma compared (eqT C actual_back (pre_back variance side W X a b l q L Q prefix))) ->
  derivable Sigma (j_ty Gamma (total_right_unit_paste_type variance side W X a b z l q r L Q R prefix k actual_back)).
Proof.
  intros registry W_type X_type a_type b_type z_type l_type q_type r_type L_type Q_type R_type prefix_type k_type
    B C back_type compared_type.
  pose proof (PullbackLiftTotalArrow.move_lift_leg_typed Sigma Gamma variance side W X a b a b l q prefix
    W_type X_type a_type b_type a_type b_type l_type q_type prefix_type) as prefix'_type.
  pose proof (PullbackLiftTotalArrow.move_lift_leg_typed Sigma Gamma variance side W X b z b z q r k
    W_type X_type b_type z_type b_type z_type q_type r_type k_type) as k'_type.
  pose proof (unary_map_refl_typed Sigma Gamma W X b W_type X_type b_type) as r_b.
  pose proof (PullbackLiftTotalArrow.move_lift_leg_typed Sigma Gamma variance side W X b z b z _ r k
    W_type X_type b_type z_type b_type z_type r_b r_type k_type) as K_type.
  pose proof (directed_arrow_refl_typed Sigma Gamma variance side W X b z k registry k_type) as k_refl.
  pose proof (LiftArrowTransformEquations.map_path_refl_typed Sigma Gamma W X z z r registry r_type) as r_refl.
  pose proof (directed_endpoint_transport_congruence_typed Sigma Gamma variance side W X b z b z q r _ r k k
    Q _ _ W_type X_type b_type z_type b_type z_type q_type r_type r_b r_type k_type k_type Q_type r_refl k_refl)
    as k_path.
  pose proof (ChiRightPrefixTransportTyping.transport_composite_typed Sigma Gamma variance side W X a b z a b z
    l q r prefix k W_type X_type a_type b_type z_type a_type b_type z_type l_type q_type r_type prefix_type k_type)
    as e1_type.
  pose proof (ChiRightPrefixTransportTyping.compose_comparison_typed Sigma Gamma variance side W X a b z
    _ prefix _ actual_back W_type X_type a_type b_type z_type prefix'_type prefix_type k'_type back_type) as e2_type.
  pose proof (ChiRightPrefixTransportTyping.change_outgoing_typed Sigma Gamma variance side W X a b z
    prefix _ _ _ W_type X_type a_type b_type z_type prefix_type k'_type K_type k_path) as e3_type.
  pose proof (second_path_unit_typed Sigma Gamma variance side W X b z k r R
    W_type X_type b_type z_type k_type r_type R_type) as second_unit.
  pose proof (ChiRightPrefixTransportTyping.change_outgoing_typed Sigma Gamma variance side W X a b z
    prefix k _ _ W_type X_type a_type b_type z_type prefix_type k_type K_type second_unit) as expected.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry e1_type)) as e1_formed.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry e2_type)) as e2_formed.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry expected)) as expected_formed.
  unfold total_right_unit_paste_type.
  apply equality_type_formation_at_last_gap; try assumption.
  all: destruct variance, side;
    destruct (typed_cell_endpoints _ _ _ _ _ _ _ e1_formed) as [moved_type separate_type];
    destruct (typed_cell_endpoints _ _ _ _ _ _ _ e2_formed) as [_ unfolded_type];
    destruct (typed_cell_endpoints _ _ _ _ _ _ _ expected_formed) as [raw_type final_type].
  all: lazymatch goal with |- derivable _ (j_tm _ (glue (view (arrv ?sgn ?sd _ _ _ _)) _ _ _ _) _) =>
    pose proof (move_unit_typed Sigma Gamma sgn sd W X a z l r _ L R
      W_type X_type a_type z_type l_type r_type raw_type L_type R_type) as e0_type;
    exact (four_chain_typed Sigma Gamma sgn sd W X a z _ _ _ _ _ _ _ _ _ registry W_type X_type a_type z_type
      raw_type moved_type separate_type unfolded_type final_type e0_type e1_type e2_type e3_type)
  end.
Qed.

Local Lemma template_context variance side :
  derivable [] (j_ctx (tel_ctx (chitotalrightunitpaste_parameters variance side))).
Proof.
  apply (run_sound [] 90 []).
  - eapply derive; [apply r_empty|constructor].
  - destruct variance, side; vm_compute; reflexivity.
Qed.
Local Lemma template_formed variance side :
  derivable [] (j_ty (tel_ctx (chitotalrightunitpaste_parameters variance side)) (chitotalrightunitpaste_template variance side)).
Proof.
  pose proof (template_context variance side) as frame.
  assert (shape : chitotalrightunitpaste_template variance side =
    total_right_unit_paste_type variance side (v 14) (v 13) (v 12) (v 11) (v 10)
      (v 9) (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 2) (v 1)).
  { destruct variance, side; lazymatch goal with |- ?lhs = ?rhs => exact (eq_refl lhs <: lhs = rhs) end. }
  rewrite shape.
  apply (paste_type_formed _ _ variance side _ _ _ _ _ _ _ _ _ _ _ _ _ _ (v 0)).
  all: first [exact no_definitions |
    lazymatch goal with |- derivable _ (j_tm _ (var ?j) _) =>
      pose proof (variable_derivable [] _ j _ frame eq_refl) as located; exact located
    end |
    lazymatch goal with |- derivable _ (j_tm _ (var ?j) _) =>
      destruct variance, side; exact (variable_derivable [] _ j _ frame eq_refl)
    end].
Qed.

Theorem total_right_unit_paste_typed Sigma Gamma variance side W X a b z l q r L Q R prefix k actual_back compared :
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma a (mapT W X)) -> derivable Sigma (j_tm Gamma b (mapT W X)) ->
  derivable Sigma (j_tm Gamma z (mapT W X)) ->
  derivable Sigma (j_tm Gamma l (eqm W X a a)) -> derivable Sigma (j_tm Gamma q (eqm W X b b)) ->
  derivable Sigma (j_tm Gamma r (eqm W X z z)) ->
  derivable Sigma (j_tm Gamma L (eqq W X a a l (reflT (mapT W X) a))) ->
  derivable Sigma (j_tm Gamma Q (eqq W X b b q (reflT (mapT W X) b))) ->
  derivable Sigma (j_tm Gamma R (eqq W X z z r (reflT (mapT W X) z))) ->
  derivable Sigma (j_tm Gamma prefix (arrv variance side W X a b)) ->
  derivable Sigma (j_tm Gamma k (arrv variance side W X b z)) ->
  let B := arrv variance side W X a b in
  let C := eqT B (PullbackLiftTotalArrow.move_lift_leg variance side W X a b a b l q prefix) prefix in
  derivable Sigma (j_tm Gamma actual_back C) ->
  derivable Sigma (j_tm Gamma compared (eqT C actual_back (pre_back variance side W X a b l q L Q prefix))) ->
  derivable Sigma (j_tm Gamma (total_right_unit_paste variance side W X a b z l q r L Q R prefix k actual_back compared)
    (total_right_unit_paste_type variance side W X a b z l q r L Q R prefix k actual_back)).
Proof.
  intros W_type X_type a_type b_type z_type l_type q_type r_type L_type Q_type R_type prefix_type k_type B C back_type compared_type.
  set (args := [compared;actual_back;k;prefix;R;Q;L;r;q;l;z;b;a;X;W]).
  assert (shape : (chitotalrightunitpaste_template variance side)[^args] = total_right_unit_paste_type variance side W X a b z l q r L Q R prefix k actual_back).
  { destruct variance, side; lazymatch goal with |- ?lhs = ?rhs => exact (eq_refl lhs <: lhs = rhs) end. }
  rewrite <- shape.
  unfold total_right_unit_paste. fold args.
  pose proof (derivable_registry_extension [] Sigma _ (template_formed variance side)) as formed.
  apply reflexivity_apply_coherence; [exact formed|apply paste_coherent|].
  apply substitution_iff. split; [exact (type_context _ _ _ formed)|].
  unfold args, chitotalrightunitpaste_parameters, pre_back in *.
  destruct variance, side; repeat (apply arguments_ext_iff; split; [|assumption]);
    apply arguments_empty_iff; exact (term_context _ _ _ _ W_type).
Qed.
End ChiTotalRightUnitPasteProofs.
