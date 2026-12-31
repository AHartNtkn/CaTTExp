(* Returning an endpoint transport is natural in an equation of arrows. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CanonicalCylinderPostcomposition ConeSubstitution ContractionReflexivityTyping
  CylinderEvaluationPostcomposition DirectedArrowEquality EqualityTelescopeFormation FibrationUnaryWhiskering
  LiftArrowTransformEquations PasteSubstitution Presupposition PullbackLiftTotalArrow PullbackSquarePastingLaws
  RenamingSound ResultTypeFormation SourceSubstitution Substitution SubstitutionJudgment TermFormation TypedRenaming.
From CaTTExp.Derived Require Import ChiRestrictionTermSubstitution ChiRightReturnFields ChiTransportedEquationReflexivity
  ChiTriangleTransportCancellation EqualityMapCongruence.
Import ListNotations.
Local Abbreviation v := var.
Local Abbreviation move := PullbackLiftTotalArrow.move_lift_leg.
Local Abbreviation transport := lift_transport_arrow_equation.
Local Abbreviation join := directed_arrow_equality_chain.

Local Definition unit_parameters variance side :=
  let A := arrv variance side (v 0) (v 1) (v 2) (v 3) in
  [star; star; mapT (v 0) (v 1); mapT (v 0) (v 1); A; A; eqT A (v 4) (v 4); eqT A (v 4) (v 5);
   eqT (eqT A (v 4) (v 4)) (v 6) (reflT A (v 4))].
Local Definition unit_type variance side W E a b z w e q :=
  let A := arrv variance side W E a b in
  eqT (eqT A z w)
    (join variance side W E a b z z w e q) (join variance side W E a b z w w q (reflT A w)).
Local Definition unit_paste variance side W E a b z w e q h :=
  coh (tel_ctx (unit_parameters variance side))
    (unit_type variance side (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 2) (v 1)) [h; q; e; w; z; b; a; E; W].
Local Lemma unit_paste_typed Sigma Gamma variance side W E a b z w e q h :
  let A := arrv variance side W E a b in
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma E star) ->
  derivable Sigma (j_tm Gamma a (mapT W E)) -> derivable Sigma (j_tm Gamma b (mapT W E)) ->
  derivable Sigma (j_tm Gamma z A) -> derivable Sigma (j_tm Gamma w A) ->
  derivable Sigma (j_tm Gamma e (eqT A z z)) -> derivable Sigma (j_tm Gamma q (eqT A z w)) ->
  derivable Sigma (j_tm Gamma h (eqT (eqT A z z) e (reflT A z))) ->
  derivable Sigma (j_tm Gamma (unit_paste variance side W E a b z w e q h) (unit_type variance side W E a b z w e q)).
Proof.
  intros A W_type E_type a_type b_type z_type w_type e_type q_type h_type.
  set (D := tel_ctx (unit_parameters variance side)).
  set (C := unit_type variance side (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 2) (v 1)).
  set (args := [h; q; e; w; z; b; a; E; W]).
  assert (instance : C[^ args] = unit_type variance side W E a b z w e q).
  { unfold C, unit_type. cbv zeta.
    now rewrite !subst_eqT, !arrow_chain_substitution, subst_reflT, !FibrationUnaryWhiskering.whisker_type_substitution. }
  rewrite <- instance.
  change (derivable Sigma (j_tm Gamma (coh D C args) (C[^ args]))).
  apply (PullbackSquarePastingLaws.checked_pasting_coherence Sigma Gamma D C args 76 58).
  - destruct variance, side; vm_compute; reflexivity.
  - destruct variance, side; vm_compute; reflexivity.
  - destruct variance, side; repeat (apply arguments_ext_iff; split; [|assumption]);
      apply arguments_empty_iff; exact (term_context _ _ _ _ W_type).
Qed.

Section Return.
Context (variance : sign) (side : side) (W E a b A B l r L R source_cancel target_cancel : tm).
Local Abbreviation S := (arrv variance side W E a b).
Local Abbreviation T := (arrv variance side W E A B).
Local Abbreviation forward := (move variance side W E a b A B l r).
Local Abbreviation backward := (move variance side W E A B a b L R).
Local Definition image z := backward (forward z).
Local Definition moved z w e :=
  transport variance side W E A B a b L R (forward z) (forward w)
    (transport variance side W E a b A B l r z w e).
Local Definition returned z :=
  reverse_transport_readout variance side W E A B a b L R l r z (forward z)
    (reflT T (forward z)) source_cancel target_cancel.

Definition transported_equation_return_type z w e :=
  eqT (eqT S (image z) w)
    (join variance side W E a b (image z) (image w) w (moved z w e) (returned w))
    (join variance side W E a b (image z) z w (returned z) e).

Local Definition identity_point z :=
  unit_paste variance side W E a b (image z) z (moved z z (reflT S z)) (returned z)
    (double_transported_arrow_refl variance side W E a b A B l r L R z).

Local Lemma returned_arrow_typed Sigma Gamma z :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma E star) ->
  derivable Sigma (j_tm Gamma a (mapT W E)) -> derivable Sigma (j_tm Gamma b (mapT W E)) ->
  derivable Sigma (j_tm Gamma A (mapT W E)) -> derivable Sigma (j_tm Gamma B (mapT W E)) ->
  derivable Sigma (j_tm Gamma l (eqm W E A a)) -> derivable Sigma (j_tm Gamma r (eqm W E B b)) ->
  derivable Sigma (j_tm Gamma L (eqm W E a A)) -> derivable Sigma (j_tm Gamma R (eqm W E b B)) ->
  derivable Sigma (j_tm Gamma source_cancel
    (eqq W E a a (cylinder_endpoint_chain W E a A a L l) (reflT (mapT W E) a))) ->
  derivable Sigma (j_tm Gamma target_cancel
    (eqq W E b b (cylinder_endpoint_chain W E b B b R r) (reflT (mapT W E) b))) ->
  derivable Sigma (j_tm Gamma z S) ->
  derivable Sigma (j_tm Gamma (forward z) T) /\
  derivable Sigma (j_tm Gamma (image z) S) /\
  derivable Sigma (j_tm Gamma (returned z) (eqT S (image z) z)).
Proof.
  intros registry W_type E_type a_type b_type A_type B_type l_type r_type L_type R_type src tgt x_type.
  pose proof (PullbackLiftTotalArrow.move_lift_leg_typed Sigma Gamma variance side W E a b A B l r z
    W_type E_type a_type b_type A_type B_type l_type r_type x_type) as forward_type.
  pose proof (PullbackLiftTotalArrow.move_lift_leg_typed Sigma Gamma variance side W E A B a b L R (forward z)
    W_type E_type A_type B_type a_type b_type L_type R_type forward_type) as image_type.
  pose proof (directed_arrow_refl_typed Sigma Gamma variance side W E A B (forward z) registry forward_type) as reflexive.
  split; [exact forward_type|]. split; [exact image_type|].
  exact (reverse_transport_readout_typed variance side W E A B a b L R l r z (forward z) _
    source_cancel target_cancel Sigma Gamma registry W_type E_type A_type B_type a_type b_type L_type R_type l_type r_type
    x_type reflexive src tgt).
Qed.

Local Lemma return_type_formed Sigma Gamma z w e :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma E star) ->
  derivable Sigma (j_tm Gamma a (mapT W E)) -> derivable Sigma (j_tm Gamma b (mapT W E)) ->
  derivable Sigma (j_tm Gamma A (mapT W E)) -> derivable Sigma (j_tm Gamma B (mapT W E)) ->
  derivable Sigma (j_tm Gamma l (eqm W E A a)) -> derivable Sigma (j_tm Gamma r (eqm W E B b)) ->
  derivable Sigma (j_tm Gamma L (eqm W E a A)) -> derivable Sigma (j_tm Gamma R (eqm W E b B)) ->
  derivable Sigma (j_tm Gamma source_cancel
    (eqq W E a a (cylinder_endpoint_chain W E a A a L l) (reflT (mapT W E) a))) ->
  derivable Sigma (j_tm Gamma target_cancel
    (eqq W E b b (cylinder_endpoint_chain W E b B b R r) (reflT (mapT W E) b))) ->
  derivable Sigma (j_tm Gamma z S) -> derivable Sigma (j_tm Gamma w S) ->
  derivable Sigma (j_tm Gamma e (eqT S z w)) ->
  derivable Sigma (j_ty Gamma (transported_equation_return_type z w e)).
Proof.
  intros registry W_type E_type a_type b_type A_type B_type l_type r_type L_type R_type src tgt z_type w_type e_type.
  pose proof (returned_arrow_typed Sigma Gamma) as typed.
  destruct (typed z registry W_type E_type a_type b_type A_type B_type l_type r_type L_type R_type src tgt z_type)
    as (forward_z & image_z & return_z).
  destruct (typed w registry W_type E_type a_type b_type A_type B_type l_type r_type L_type R_type src tgt w_type)
    as (forward_w & image_w & return_w).
  pose proof (lift_transport_arrow_equation_typed Sigma Gamma variance side W E a b A B l r z w e
    registry W_type E_type a_type b_type A_type B_type l_type r_type e_type) as forward_path.
  pose proof (lift_transport_arrow_equation_typed Sigma Gamma variance side W E A B a b L R (forward z) (forward w) _
    registry W_type E_type A_type B_type a_type b_type L_type R_type forward_path) as both_paths.
  pose proof (directed_arrow_equality_chain_typed Sigma Gamma variance side W E a b (image z) (image w) w _ _
    registry W_type E_type a_type b_type image_z image_w w_type both_paths return_w) as first.
  pose proof (directed_arrow_equality_chain_typed Sigma Gamma variance side W E a b (image z) z w _ _
    registry W_type E_type a_type b_type image_z z_type w_type return_z e_type) as second.
  unfold transported_equation_return_type.
  exact (equality_type_formation_at_last_gap Sigma Gamma _ _ _
    (Logic.proj2 (term_presupposition _ _ _ _ registry first)) first second).
Qed.
Local Lemma identity_point_typed Sigma Gamma z :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma E star) ->
  derivable Sigma (j_tm Gamma a (mapT W E)) -> derivable Sigma (j_tm Gamma b (mapT W E)) ->
  derivable Sigma (j_tm Gamma A (mapT W E)) -> derivable Sigma (j_tm Gamma B (mapT W E)) ->
  derivable Sigma (j_tm Gamma l (eqm W E A a)) -> derivable Sigma (j_tm Gamma r (eqm W E B b)) ->
  derivable Sigma (j_tm Gamma L (eqm W E a A)) -> derivable Sigma (j_tm Gamma R (eqm W E b B)) ->
  derivable Sigma (j_tm Gamma source_cancel
    (eqq W E a a (cylinder_endpoint_chain W E a A a L l) (reflT (mapT W E) a))) ->
  derivable Sigma (j_tm Gamma target_cancel
    (eqq W E b b (cylinder_endpoint_chain W E b B b R r) (reflT (mapT W E) b))) ->
  derivable Sigma (j_tm Gamma z S) ->
  derivable Sigma (j_tm Gamma (identity_point z) (transported_equation_return_type z z (reflT S z))).
Proof.
  intros registry W_type E_type a_type b_type A_type B_type l_type r_type L_type R_type src tgt z_type.
  destruct (returned_arrow_typed Sigma Gamma z registry W_type E_type a_type b_type A_type B_type l_type r_type
    L_type R_type src tgt z_type) as (forward_z & image_z & return_z).
  pose proof (directed_arrow_refl_typed Sigma Gamma variance side W E a b z registry z_type) as reflexive.
  pose proof (lift_transport_arrow_equation_typed Sigma Gamma variance side W E a b A B l r z z (reflT S z)
    registry W_type E_type a_type b_type A_type B_type l_type r_type reflexive) as move_once.
  pose proof (lift_transport_arrow_equation_typed Sigma Gamma variance side W E A B a b L R (forward z) (forward z) _
    registry W_type E_type A_type B_type a_type b_type L_type R_type move_once) as move_twice.
  pose proof (double_transported_arrow_refl_typed variance side W E a b A B l r L R z Sigma Gamma
    registry W_type E_type a_type b_type A_type B_type l_type r_type L_type R_type z_type) as normalized.
  exact (unit_paste_typed Sigma Gamma variance side W E a b (image z) z _ (returned z) _
    W_type E_type a_type b_type image_z z_type move_twice return_z normalized).
Qed.
End Return.

Local Lemma return_type_substitution f variance side W E a b A B l r L R source_cancel target_cancel z w e :
  sub_ty f (transported_equation_return_type variance side W E a b A B l r L R source_cancel target_cancel z w e) =
  transported_equation_return_type variance side (sub f W) (sub f E) (sub f a) (sub f b) (sub f A) (sub f B)
    (sub f l) (sub f r) (sub f L) (sub f R) (sub f source_cancel) (sub f target_cancel) (sub f z) (sub f w) (sub f e).
Proof.
  unfold transported_equation_return_type, image, moved, returned.
  rewrite !subst_eqT, !arrow_chain_substitution, !ChiRightReturnFields.inverse_readout_substitution,
    !equation_transport_substitution, !move_arrow_substitution, !subst_reflT,
    !FibrationUnaryWhiskering.whisker_type_substitution.
  now rewrite !move_arrow_substitution.
Qed.

Local Lemma directed_equality_cell variance side W E a b z w :
  let A := arrv variance side W E a b in
  eqT A z w = cell Eq (gap_at side) A z w.
Proof. destruct variance, side; reflexivity. Qed.

Local Lemma shifted_arrow n variance side W E a b :
  wk_ty n (arrv variance side W E a b) = arrv variance side (wk n W) (wk n E) (wk n a) (wk n b).
Proof.
  unfold wk_ty. rewrite ren_ty_as_sub, FibrationUnaryWhiskering.whisker_type_substitution.
  now rewrite <- !wk_as_sub.
Qed.

Local Lemma shifted_cycle n W E a b L l :
  wk_ty n (eqq W E a a (cylinder_endpoint_chain W E a b a L l) (reflT (mapT W E) a)) =
  eqq (wk n W) (wk n E) (wk n a) (wk n a)
    (cylinder_endpoint_chain (wk n W) (wk n E) (wk n a) (wk n b) (wk n a) (wk n L) (wk n l))
    (reflT (mapT (wk n W) (wk n E)) (wk n a)).
Proof.
  unfold wk_ty. rewrite ren_ty_as_sub, subst_eqq, subst_reflT, SelfPullSubstitution.subst_mapT.
  unfold cylinder_endpoint_chain. rewrite subst_glue, subst_mH. cbn [sub_args map].
  now rewrite <- !wk_as_sub.
Qed.

Section Natural.
Context (variance : sign) (side : side) (W E a b A B l r L R source_cancel target_cancel z : tm).
Local Abbreviation S := (arrv variance side W E a b).
Local Abbreviation g := (gap_at side).
Local Abbreviation w := (wk 2).
Local Definition motive :=
  transported_equation_return_type variance side (w W) (w E) (w a) (w b) (w A) (w B)
    (w l) (w r) (w L) (w R) (w source_cancel) (w target_cancel) (w z) (v 1) (v 0).

Definition transported_equation_return y e :=
  con (ordinary_motive (ePt true g S z)) motive
    (identity_point variance side W E a b A B l r L R source_cancel target_cancel z) [e; y].

Local Lemma motive_instance y e :
  motive[^ [e; y]] = transported_equation_return_type variance side W E a b A B l r L R source_cancel target_cancel z y e.
Proof.
  unfold motive. rewrite return_type_substitution.
  change 2 with (length [e; y]) at 1 2 3 4 5 6 7 8 9 10 11 12 13.
  now rewrite !SourceSubstitution.subst_args_cancel_wk.
Qed.

Theorem transported_equation_return_typed Sigma Gamma y e :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma E star) ->
  derivable Sigma (j_tm Gamma a (mapT W E)) -> derivable Sigma (j_tm Gamma b (mapT W E)) ->
  derivable Sigma (j_tm Gamma A (mapT W E)) -> derivable Sigma (j_tm Gamma B (mapT W E)) ->
  derivable Sigma (j_tm Gamma l (eqm W E A a)) -> derivable Sigma (j_tm Gamma r (eqm W E B b)) ->
  derivable Sigma (j_tm Gamma L (eqm W E a A)) -> derivable Sigma (j_tm Gamma R (eqm W E b B)) ->
  derivable Sigma (j_tm Gamma source_cancel
    (eqq W E a a (cylinder_endpoint_chain W E a A a L l) (reflT (mapT W E) a))) ->
  derivable Sigma (j_tm Gamma target_cancel
    (eqq W E b b (cylinder_endpoint_chain W E b B b R r) (reflT (mapT W E) b))) ->
  derivable Sigma (j_tm Gamma e (eqT S z y)) ->
  derivable Sigma (j_tm Gamma (transported_equation_return y e)
    (transported_equation_return_type variance side W E a b A B l r L R source_cancel target_cancel z y e)).
Proof.
  intros registry W_type E_type a_type b_type A_type B_type l_type r_type L_type R_type src tgt e_type.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry e_type)) as formed.
  rewrite directed_equality_cell in formed, e_type.
  destruct (reflexivity_cell_premises _ _ Eq g S z y formed) as (S_type & z_type & y_type & gap).
  pose proof (equality_path_contraction Sigma Gamma true g S z S_type z_type gap) as contract.
  destruct (EqualityTelescopeFormation.equality_telescope_formation Sigma Gamma true g S z _ _ registry contract)
    as (frame & _).
  set (D := equality_path_frame true g S z).
  pose proof (fun value A typed => weaken_typed_term_aligned Sigma Gamma D value A registry frame typed) as weaken.
  change (length D) with 2 in weaken.
  assert (w_y : derivable Sigma (j_tm (D ++ Gamma) (v 1) (wk_ty 2 S))).
  { apply variable_derivable; [exact frame|reflexivity]. }
  assert (w_e : derivable Sigma (j_tm (D ++ Gamma) (v 0) (cell Eq g (wk_ty 2 S) (w z) (v 1)))).
  { set (B0 := equality_path_type true g (wk_ty 1 S) (wk 1 z) (v 0)).
    assert (at_head : derivable Sigma (j_tm (D ++ Gamma) (v 0) (wk_ty 1 B0))).
    { apply variable_derivable; [exact frame|reflexivity]. }
    unfold B0, equality_path_type in at_head.
    change (derivable Sigma (j_tm (D ++ Gamma) (v 0)
      (cell Eq g (wk_ty 1 (wk_ty 1 S)) (wk 1 (wk 1 z)) (v 1)))) in at_head.
    now rewrite wk_ty_plus, wk_add in at_head. }
  rewrite shifted_arrow in w_y, w_e. rewrite <- directed_equality_cell in w_e.
  pose proof (weaken _ _ z_type) as w_z. rewrite shifted_arrow in w_z.
  pose proof (weaken _ _ src) as w_src. rewrite shifted_cycle in w_src.
  pose proof (weaken _ _ tgt) as w_tgt. rewrite shifted_cycle in w_tgt.
  assert (motive_type : derivable Sigma (j_ty (D ++ Gamma) motive)).
  { exact (return_type_formed variance side (w W) (w E) (w a) (w b) (w A) (w B)
      (w l) (w r) (w L) (w R) (w source_cancel) (w target_cancel)
      Sigma (D ++ Gamma) (w z) (v 1) (v 0) registry (weaken _ _ W_type) (weaken _ _ E_type)
      (weaken _ _ a_type) (weaken _ _ b_type) (weaken _ _ A_type) (weaken _ _ B_type)
      (weaken _ _ l_type) (weaken _ _ r_type) (weaken _ _ L_type) (weaken _ _ R_type) w_src w_tgt w_z w_y w_e). }
  assert (point_type : derivable Sigma (j_tm Gamma
    (identity_point variance side W E a b A B l r L R source_cancel target_cancel z)
    (motive[^ equality_path_point g S z]))).
  { unfold equality_path_point.
    assert (point : refl_at g S z = reflT S z) by (destruct variance, side; reflexivity).
    rewrite point, motive_instance.
    exact (identity_point_typed variance side W E a b A B l r L R source_cancel target_cancel Sigma Gamma z
      registry W_type E_type a_type b_type A_type B_type l_type r_type L_type R_type src tgt z_type). }
  rewrite <- motive_instance. unfold transported_equation_return.
  apply equality_path_eliminate_typed; try assumption. discriminate.
Qed.
End Natural.
