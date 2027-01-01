From CaTTExp.Facts Require Import DirectedArrowPrecomposition.
From CaTTExp.Derived Require Import ChiRightPrefixTransportTyping.
(* The second endpoint of identity transport distributes over a directed pair. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import TypedRenaming CoherenceSound ContractionReflexivityTyping FibrationUnaryWhiskering
  CylinderEvaluationPostcomposition DirectedArrowEquality LiftArrowTransformEquations PullbackLiftTotalArrow
  EqualityTelescopeFormation LaxCommaProjectionTransport ProductProjectionTyping ResultTypeFormation RunSound
  PullbackSquarePastingLaws Presupposition SubstitutionJudgment TermFormation UnaryArrowTransport UnaryMapEquations.
From CaTTExp.Derived Require Import ChiRestrictionEquation ChiRightConeRebase ChiRightIdentityTransportAction.
Import ListNotations.
(* Prefer the local comparison definitions when checking the instantiated template. *)
Local Strategy 1000 [thenm postc glue].

Local Abbreviation v := var.
Local Abbreviation move := PullbackLiftTotalArrow.move_lift_leg.

Section Pair.
Context (variance : sign) (side : side) (W X a b c a2 b2 c2 a3 b3 c3 a4 b4 c4 a5 b5 c5
  l2 m2 r2 l3 m3 r3 l4 m4 r4 l5 m5 r5 L M R qL qM qR prefix outgoing : tm).
Local Abbreviation I := (id_ob W).
Local Definition lift_obj x := thenm W W X I x.
Local Abbreviation a1 := (lift_obj a).
Local Abbreviation b1 := (lift_obj b).
Local Abbreviation c1 := (lift_obj c).
Local Abbreviation compose := (ChiRightConeRebase.prefix_compose variance side W X).
Local Abbreviation pre := (pre_lift_cell variance side W W X I).
Local Abbreviation transport := (move variance side W X).
Local Abbreviation transport_path := (lift_transport_arrow_equation variance side W X).
Local Definition stage a b c A B C l m r x y :=
  ChiRestrictionEquation.chi_transport_composite variance side W X a b c A B C l m r x y.

Local Definition x1 := pre a b prefix.
Local Definition y1 := pre b c outgoing.
Local Definition z1 := pre a c (compose a b c prefix outgoing).
Local Definition x2 := transport a1 b1 a2 b2 l2 m2 x1.
Local Definition y2 := transport b1 c1 b2 c2 m2 r2 y1.
Local Definition z2 := transport a1 c1 a2 c2 l2 r2 z1.
Local Definition x3 := transport a2 b2 a3 b3 l3 m3 x2.
Local Definition y3 := transport b2 c2 b3 c3 m3 r3 y2.
Local Definition z3 := transport a2 c2 a3 c3 l3 r3 z2.
Local Definition x4 := transport a3 b3 a4 b4 l4 m4 x3.
Local Definition y4 := transport b3 c3 b4 c4 m4 r4 y3.
Local Definition z4 := transport a3 c3 a4 c4 l4 r4 z3.
Local Definition x5 := transport a4 b4 a5 b5 l5 m5 x4.
Local Definition y5 := transport b4 c4 b5 c5 m5 r5 y4.
Local Definition z5 := transport a4 c4 a5 c5 l5 r5 z4.

Local Definition right1 := compose a1 b1 c1 x1 y1.
Local Definition right2 := compose a2 b2 c2 x2 y2.
Local Definition right3 := compose a3 b3 c3 x3 y3.
Local Definition right4 := compose a4 b4 c4 x4 y4.
Local Definition right5 := compose a5 b5 c5 x5 y5.
Local Abbreviation cat := (directed_arrow_equality_chain variance side W X).
Local Definition paste1 :=
  precompose_directed_pair variance side W W X I a b c prefix outgoing.
Local Definition paste2 := cat a2 c2 z2 (transport a1 c1 a2 c2 l2 r2 right1) right2
  (transport_path a1 c1 a2 c2 l2 r2 z1 right1 paste1)
  (stage a1 b1 c1 a2 b2 c2 l2 m2 r2 x1 y1).
Local Definition paste3 := cat a3 c3 z3 (transport a2 c2 a3 c3 l3 r3 right2) right3
  (transport_path a2 c2 a3 c3 l3 r3 z2 right2 paste2)
  (stage a2 b2 c2 a3 b3 c3 l3 m3 r3 x2 y2).
Local Definition paste4 := cat a4 c4 z4 (transport a3 c3 a4 c4 l4 r4 right3) right4
  (transport_path a3 c3 a4 c4 l4 r4 z3 right3 paste3)
  (stage a3 b3 c3 a4 b4 c4 l4 m4 r4 x3 y3).
Local Definition paste5 := cat a5 c5 z5 (transport a4 c4 a5 c5 l5 r5 right4) right5
  (transport_path a4 c4 a5 c5 l5 r5 z4 right4 paste4)
  (stage a4 b4 c4 a5 b5 c5 l5 m5 r5 x4 y4).

Local Definition x := transport a b a5 b5 L M prefix.
Local Definition y := transport b c b5 c5 M R outgoing.
Local Definition z := transport a c a5 c5 L R (compose a b c prefix outgoing).
Local Definition right := compose a5 b5 c5 x y.
Local Abbreviation identity_arrow := (identity_transport_arrow variance side W X).
Local Definition x_path := identity_arrow a b a2 b2 a3 b3 a4 b4 a5 b5
  l2 m2 l3 m3 l4 m4 l5 m5 L M qL qM prefix.
Local Definition y_path := identity_arrow b c b2 c2 b3 c3 b4 c4 b5 c5
  m2 r2 m3 r3 m4 r4 m5 r5 M R qM qR outgoing.
Local Definition z_path := identity_arrow a c a2 c2 a3 c3 a4 c4 a5 c5
  l2 r2 l3 r3 l4 r4 l5 r5 L R qL qR (compose a b c prefix outgoing).
Local Definition compose_path := cat a5 c5 right5 (compose a5 b5 c5 x y5) right
  (ChiRestrictionEquation.chi_compose_comparison variance side W X a5 b5 c5 x5 x y5 x_path)
  (ChiRightConeRebase.change_outgoing variance side W X a5 b5 c5 x y5 y y_path).
Local Definition across := cat a5 c5 z5 right5 right paste5 compose_path.
Local Definition down := cat a5 c5 z5 z right z_path (stage a b c a5 b5 c5 L M R prefix outgoing).
Definition identity_transport_pair_type := eqT (eqT (arrv variance side W X a5 c5) z5 right) across down.
End Pair.

Local Definition chain_paths W X a1 a2 a3 a4 a5 a l2 l3 l4 l5 :=
  cylinder_endpoint_chain W X a5 a4 a l5
    (cylinder_endpoint_chain W X a4 a3 a l4
      (cylinder_endpoint_chain W X a3 a2 a l3
        (cylinder_endpoint_chain W X a2 a1 a l2 (unit_l W X a)))).
Local Definition parameters variance side :=
  let T := mapT (v 0) (v 1) in
  let Q a b := eqm (v 0) (v 1) a b in
  let pre a := thenm (v 0) (v 0) (v 1) (id_ob (v 0)) (v a) in
  let path a a2 a3 a4 a5 l2 l3 l4 l5 := chain_paths (v 0) (v 1)
    (pre a) (v a2) (v a3) (v a4) (v a5) (v a) (v l2) (v l3) (v l4) (v l5) in
  [star;star; T;T;T; T;T;T; T;T;T; T;T;T; T;T;T;
   Q (v 5) (pre 2);Q (v 6) (pre 3);Q (v 7) (pre 4);
   Q (v 8) (v 5);Q (v 9) (v 6);Q (v 10) (v 7);
   Q (v 11) (v 8);Q (v 12) (v 9);Q (v 13) (v 10);
   Q (v 14) (v 11);Q (v 15) (v 12);Q (v 16) (v 13);
   Q (v 14) (v 2);Q (v 15) (v 3);Q (v 16) (v 4);
   eqq (v 0) (v 1) (v 14) (v 2) (path 2 5 8 11 14 17 20 23 26) (v 29);
   eqq (v 0) (v 1) (v 15) (v 3) (path 3 6 9 12 15 18 21 24 27) (v 30);
   eqq (v 0) (v 1) (v 16) (v 4) (path 4 7 10 13 16 19 22 25 28) (v 31);
   arrv variance side (v 0) (v 1) (v 2) (v 3);
   arrv variance side (v 0) (v 1) (v 3) (v 4)].
Local Definition template variance side := lower_ty 37 (identity_transport_pair_type variance side
  (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) (v 9) (v 10)
  (v 11) (v 12) (v 13) (v 14) (v 15) (v 16) (v 17) (v 18) (v 19) (v 20) (v 21) (v 22)
  (v 23) (v 24) (v 25) (v 26) (v 27) (v 28) (v 29) (v 30) (v 31) (v 32) (v 33) (v 34) (v 35) (v 36)).

Definition identity_transport_pair variance side W X a b c a2 b2 c2 a3 b3 c3 a4 b4 c4 a5 b5 c5
  l2 m2 r2 l3 m3 r3 l4 m4 r4 l5 m5 r5 L M R qL qM qR prefix outgoing :=
  coh (tel_ctx (parameters variance side)) (template variance side)
    [outgoing;prefix;qR;qM;qL;R;M;L;r5;m5;l5;r4;m4;l4;r3;m3;l3;r2;m2;l2;
     c5;b5;a5;c4;b4;a4;c3;b3;a3;c2;b2;a2;c;b;a;X;W].

Local Lemma template_coherent variance side : side_holds (s_coherent (tel_ctx (parameters variance side)) (template variance side)).
Proof.
  apply (coherent_b_sound 105). destruct variance, side.
  - abstract (vm_compute; reflexivity).
  - abstract (vm_compute; reflexivity).
  - abstract (vm_compute; reflexivity).
  - abstract (vm_compute; reflexivity).
Qed.

Local Lemma advance_pair_typed Sigma Gamma variance side W X a b c A B C l m r prefix outgoing x previous :
  let S a b := arrv variance side W X a b in
  let compose := ChiRightConeRebase.prefix_compose variance side W X in
  let move := PullbackLiftTotalArrow.move_lift_leg variance side W X in
  let y := compose a b c prefix outgoing in
  let P := move a b A B l m prefix in let K := move b c B C m r outgoing in
  let X' := move a c A C l r x in let Y := move a c A C l r y in
  let Pk := compose A B C P K in
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma a (mapT W X)) -> derivable Sigma (j_tm Gamma b (mapT W X)) ->
  derivable Sigma (j_tm Gamma c (mapT W X)) -> derivable Sigma (j_tm Gamma A (mapT W X)) ->
  derivable Sigma (j_tm Gamma B (mapT W X)) -> derivable Sigma (j_tm Gamma C (mapT W X)) ->
  derivable Sigma (j_tm Gamma l (eqm W X A a)) -> derivable Sigma (j_tm Gamma m (eqm W X B b)) ->
  derivable Sigma (j_tm Gamma r (eqm W X C c)) ->
  derivable Sigma (j_tm Gamma prefix (S a b)) -> derivable Sigma (j_tm Gamma outgoing (S b c)) ->
  derivable Sigma (j_tm Gamma previous (eqT (S a c) x y)) ->
  derivable Sigma (j_tm Gamma P (S A B)) /\ derivable Sigma (j_tm Gamma K (S B C)) /\
  derivable Sigma (j_tm Gamma (directed_arrow_equality_chain variance side W X A C X' Y Pk
    (lift_transport_arrow_equation variance side W X a c A C l r x y previous)
    (ChiRestrictionEquation.chi_transport_composite variance side W X a b c A B C l m r prefix outgoing))
    (eqT (S A C) X' Pk)).
Proof.
  intros S compose move y P K X' Y Pk registry W_type X_type a_type b_type c_type A_type B_type C_type
    l_type m_type r_type pref_type out_type prev_type.
  split.
  { exact (PullbackLiftTotalArrow.move_lift_leg_typed Sigma Gamma variance side W X a b A B l m prefix
      W_type X_type a_type b_type A_type B_type l_type m_type pref_type). }
  split.
  { exact (PullbackLiftTotalArrow.move_lift_leg_typed Sigma Gamma variance side W X b c B C m r outgoing
      W_type X_type b_type c_type B_type C_type m_type r_type out_type). }
  pose proof (lift_transport_arrow_equation_typed Sigma Gamma variance side W X a c A C l r x y previous
    registry W_type X_type a_type c_type A_type C_type l_type r_type prev_type) as moved.
  pose proof (ChiRightPrefixTransportTyping.transport_composite_typed Sigma Gamma variance side W X a b c A B C
    l m r prefix outgoing W_type X_type a_type b_type c_type A_type B_type C_type l_type m_type r_type pref_type out_type) as separate.
  destruct (LaxCommaProjectionTransport.directed_equality_endpoints Sigma Gamma variance side W X A C
    _ _ _ registry moved) as (left_type & mid_type).
  destruct (LaxCommaProjectionTransport.directed_equality_endpoints Sigma Gamma variance side W X A C
    _ _ _ registry separate) as (_ & right_type).
  exact (directed_arrow_equality_chain_typed Sigma Gamma variance side W X A C _ _ _ _ _
    registry W_type X_type A_type C_type left_type mid_type right_type moved separate).
Qed.
Local Lemma pair_type_formed Sigma Gamma variance side W X a b c a2 b2 c2 a3 b3 c3 a4 b4 c4 a5 b5 c5
  l2 m2 r2 l3 m3 r3 l4 m4 r4 l5 m5 r5 L M R qL qM qR prefix outgoing :
  let D := mapT W X in
  let Q := eqm W X in
  let pre x := thenm W W X (id_ob W) x in
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma a D) -> derivable Sigma (j_tm Gamma b D) -> derivable Sigma (j_tm Gamma c D) ->
  derivable Sigma (j_tm Gamma a2 D) -> derivable Sigma (j_tm Gamma b2 D) -> derivable Sigma (j_tm Gamma c2 D) ->
  derivable Sigma (j_tm Gamma a3 D) -> derivable Sigma (j_tm Gamma b3 D) -> derivable Sigma (j_tm Gamma c3 D) ->
  derivable Sigma (j_tm Gamma a4 D) -> derivable Sigma (j_tm Gamma b4 D) -> derivable Sigma (j_tm Gamma c4 D) ->
  derivable Sigma (j_tm Gamma a5 D) -> derivable Sigma (j_tm Gamma b5 D) -> derivable Sigma (j_tm Gamma c5 D) ->
  derivable Sigma (j_tm Gamma l2 (Q a2 (pre a))) ->
  derivable Sigma (j_tm Gamma m2 (Q b2 (pre b))) ->
  derivable Sigma (j_tm Gamma r2 (Q c2 (pre c))) ->
  derivable Sigma (j_tm Gamma l3 (Q a3 a2)) -> derivable Sigma (j_tm Gamma m3 (Q b3 b2)) ->
  derivable Sigma (j_tm Gamma r3 (Q c3 c2)) -> derivable Sigma (j_tm Gamma l4 (Q a4 a3)) ->
  derivable Sigma (j_tm Gamma m4 (Q b4 b3)) -> derivable Sigma (j_tm Gamma r4 (Q c4 c3)) ->
  derivable Sigma (j_tm Gamma l5 (Q a5 a4)) -> derivable Sigma (j_tm Gamma m5 (Q b5 b4)) ->
  derivable Sigma (j_tm Gamma r5 (Q c5 c4)) -> derivable Sigma (j_tm Gamma L (Q a5 a)) ->
  derivable Sigma (j_tm Gamma M (Q b5 b)) -> derivable Sigma (j_tm Gamma R (Q c5 c)) ->
  derivable Sigma (j_tm Gamma qL (eqq W X a5 a (chain_paths W X (pre a) a2 a3 a4 a5 a l2 l3 l4 l5) L)) ->
  derivable Sigma (j_tm Gamma qM (eqq W X b5 b (chain_paths W X (pre b) b2 b3 b4 b5 b m2 m3 m4 m5) M)) ->
  derivable Sigma (j_tm Gamma qR (eqq W X c5 c (chain_paths W X (pre c) c2 c3 c4 c5 c r2 r3 r4 r5) R)) ->
  derivable Sigma (j_tm Gamma prefix (arrv variance side W X a b)) ->
  derivable Sigma (j_tm Gamma outgoing (arrv variance side W X b c)) ->
  derivable Sigma (j_ty Gamma
    (identity_transport_pair_type variance side W X a b c a2 b2 c2 a3 b3 c3 a4 b4 c4 a5 b5 c5
      l2 m2 r2 l3 m3 r3 l4 m4 r4 l5 m5 r5 L M R qL qM qR prefix outgoing)).
Proof.
  intros D Q pre registry W_type X_type a_type b_type c_type a2_type b2_type c2_type a3_type b3_type c3_type
    a4_type b4_type c4_type a5_type b5_type c5_type l2_type m2_type r2_type l3_type m3_type r3_type
    l4_type m4_type r4_type l5_type m5_type r5_type L_type M_type R_type qL_type qM_type qR_type pref_type out_type.
  pose proof (object_identity_typed Sigma Gamma W W_type) as id_type.
  pose proof (fun x H => thenm_typed Sigma Gamma W W X (id_ob W) x W_type W_type X_type id_type H) as pre_type.
  pose proof (pre_lift_cell_typed Sigma Gamma variance side W W X (id_ob W) a b prefix registry
    W_type W_type X_type id_type a_type b_type pref_type) as p1_type.
  pose proof (pre_lift_cell_typed Sigma Gamma variance side W W X (id_ob W) b c outgoing registry
    W_type W_type X_type id_type b_type c_type out_type) as k1_type.
  pose proof (precompose_directed_pair_typed Sigma Gamma variance side W W X (id_ob W) a b c prefix outgoing
    W_type W_type X_type id_type a_type b_type c_type pref_type out_type) as eq1.
  destruct (advance_pair_typed Sigma Gamma variance side W X (pre a) (pre b) (pre c) a2 b2 c2 l2 m2 r2 _ _ _ _
    registry W_type X_type (pre_type _ a_type) (pre_type _ b_type) (pre_type _ c_type) a2_type b2_type c2_type
    l2_type m2_type r2_type p1_type k1_type eq1) as (p2_type & k2_type & eq2).
  destruct (advance_pair_typed Sigma Gamma variance side W X a2 b2 c2 a3 b3 c3 l3 m3 r3 _ _ _ _
    registry W_type X_type a2_type b2_type c2_type a3_type b3_type c3_type
    l3_type m3_type r3_type p2_type k2_type eq2) as (p3_type & k3_type & eq3).
  destruct (advance_pair_typed Sigma Gamma variance side W X a3 b3 c3 a4 b4 c4 l4 m4 r4 _ _ _ _
    registry W_type X_type a3_type b3_type c3_type a4_type b4_type c4_type
    l4_type m4_type r4_type p3_type k3_type eq3) as (p4_type & k4_type & eq4).
  destruct (advance_pair_typed Sigma Gamma variance side W X a4 b4 c4 a5 b5 c5 l5 m5 r5 _ _ _ _
    registry W_type X_type a4_type b4_type c4_type a5_type b5_type c5_type
    l5_type m5_type r5_type p4_type k4_type eq4) as (p5_type & k5_type & eq5).
  pose proof (directed_arrow_refl_typed Sigma Gamma variance side W X a b prefix registry pref_type) as pref_refl.
  pose proof (ChiRightPrefixTransportTyping.compose_comparison_typed Sigma Gamma variance side W X a b c
    prefix prefix outgoing _ W_type X_type a_type b_type c_type pref_type pref_type out_type pref_refl) as pair_refl.
  destruct (LaxCommaProjectionTransport.directed_equality_endpoints Sigma Gamma variance side W X a c
    _ _ _ registry pair_refl) as (pair_type & _).
  pose proof (identity_transport_arrow_typed Sigma Gamma variance side W X a b a2 b2 a3 b3 a4 b4 a5 b5
    l2 m2 l3 m3 l4 m4 l5 m5 L M qL qM prefix W_type X_type a_type b_type a2_type b2_type a3_type b3_type
    a4_type b4_type a5_type b5_type l2_type m2_type l3_type m3_type l4_type m4_type l5_type m5_type
    L_type M_type pref_type qL_type qM_type) as pref_actor.
  pose proof (identity_transport_arrow_typed Sigma Gamma variance side W X b c b2 c2 b3 c3 b4 c4 b5 c5
    m2 r2 m3 r3 m4 r4 m5 r5 M R qM qR outgoing W_type X_type b_type c_type b2_type c2_type b3_type c3_type
    b4_type c4_type b5_type c5_type m2_type r2_type m3_type r3_type m4_type r4_type m5_type r5_type
    M_type R_type out_type qM_type qR_type) as out_actor.
  pose proof (identity_transport_arrow_typed Sigma Gamma variance side W X a c a2 c2 a3 c3 a4 c4 a5 c5
    l2 r2 l3 r3 l4 r4 l5 r5 L R qL qR _ W_type X_type a_type c_type a2_type c2_type a3_type c3_type
    a4_type c4_type a5_type c5_type l2_type r2_type l3_type r3_type l4_type r4_type l5_type r5_type
    L_type R_type pair_type qL_type qR_type) as pair_actor.
  destruct (LaxCommaProjectionTransport.directed_equality_endpoints Sigma Gamma variance side W X a5 b5
    _ _ _ registry pref_actor) as (_ & moved_pref).
  destruct (LaxCommaProjectionTransport.directed_equality_endpoints Sigma Gamma variance side W X b5 c5
    _ _ _ registry out_actor) as (_ & moved_out).
  pose proof (ChiRightPrefixTransportTyping.compose_comparison_typed Sigma Gamma variance side W X a5 b5 c5
    _ _ _ _ W_type X_type a5_type b5_type c5_type p5_type moved_pref k5_type pref_actor) as prefix_effect.
  pose proof (ChiRightPrefixTransportTyping.change_outgoing_typed Sigma Gamma variance side W X a5 b5 c5
    _ _ _ _ W_type X_type a5_type b5_type c5_type moved_pref k5_type moved_out out_actor) as outgoing_effect.
  destruct (LaxCommaProjectionTransport.directed_equality_endpoints Sigma Gamma variance side W X a5 c5
    _ _ _ registry prefix_effect) as (z_pair_type & mid_type).
  destruct (LaxCommaProjectionTransport.directed_equality_endpoints Sigma Gamma variance side W X a5 c5
    _ _ _ registry outgoing_effect) as (_ & result_type).
  pose proof (directed_arrow_equality_chain_typed Sigma Gamma variance side W X a5 c5 _ _ _ _ _
    registry W_type X_type a5_type c5_type z_pair_type mid_type result_type prefix_effect outgoing_effect) as after.
  destruct (LaxCommaProjectionTransport.directed_equality_endpoints Sigma Gamma variance side W X a5 c5
    _ _ _ registry eq5) as (initial_type & _).
  pose proof (directed_arrow_equality_chain_typed Sigma Gamma variance side W X a5 c5 _ _ _ _ _
    registry W_type X_type a5_type c5_type initial_type z_pair_type result_type eq5 after) as across_type.
  pose proof (ChiRightPrefixTransportTyping.transport_composite_typed Sigma Gamma variance side W X a b c a5 b5 c5
    L M R prefix outgoing W_type X_type a_type b_type c_type a5_type b5_type c5_type L_type M_type R_type pref_type out_type)
    as direct_effect.
  destruct (LaxCommaProjectionTransport.directed_equality_endpoints Sigma Gamma variance side W X a5 c5
    _ _ _ registry pair_actor) as (_ & midpoint_type).
  pose proof (directed_arrow_equality_chain_typed Sigma Gamma variance side W X a5 c5 _ _ _ _ _
    registry W_type X_type a5_type c5_type initial_type midpoint_type result_type pair_actor direct_effect) as down_type.
  exact (equality_type_formation_at_last_gap Sigma Gamma _ _ _
    (Logic.proj2 (term_presupposition _ _ _ _ registry across_type)) across_type down_type).
Qed.

Local Lemma pair_template_instantiation variance side W X a b c a2 b2 c2 a3 b3 c3 a4 b4 c4 a5 b5 c5
  l2 m2 r2 l3 m3 r3 l4 m4 r4 l5 m5 r5 L M R qL qM qR prefix outgoing :
  (template variance side)[^[outgoing;prefix;qR;qM;qL;R;M;L;r5;m5;l5;r4;m4;l4;r3;m3;l3;r2;m2;l2;
    c5;b5;a5;c4;b4;a4;c3;b3;a3;c2;b2;a2;c;b;a;X;W]] =
    identity_transport_pair_type variance side W X a b c a2 b2 c2 a3 b3 c3 a4 b4 c4 a5 b5 c5
      l2 m2 r2 l3 m3 r3 l4 m4 r4 l5 m5 r5 L M R qL qM qR prefix outgoing.
Proof.
  destruct variance, side.
  - abstract (lazymatch goal with |- ?lhs = ?rhs => exact (eq_refl lhs <: lhs = rhs) end).
  - abstract (lazymatch goal with |- ?lhs = ?rhs => exact (eq_refl lhs <: lhs = rhs) end).
  - abstract (lazymatch goal with |- ?lhs = ?rhs => exact (eq_refl lhs <: lhs = rhs) end).
  - abstract (lazymatch goal with |- ?lhs = ?rhs => exact (eq_refl lhs <: lhs = rhs) end).
Qed.

Local Lemma pair_template_formed variance side :
  derivable [] (j_ty (tel_ctx (parameters variance side)) (template variance side)).
Proof.
  set (D := tel_ctx (parameters variance side)).
  assert (empty : derivable [] (j_ctx [])) by (eapply derive; [apply r_empty|constructor]).
  assert (formed : derivable [] (j_ctx D)).
  { apply (run_sound [] 105 [] _ empty). destruct variance, side; vm_compute; reflexivity. }
  assert (shape : template variance side = identity_transport_pair_type variance side
    (v 36) (v 35) (v 34) (v 33) (v 32) (v 31) (v 30) (v 29) (v 28) (v 27) (v 26)
    (v 25) (v 24) (v 23) (v 22) (v 21) (v 20) (v 19) (v 18) (v 17) (v 16) (v 15) (v 14)
    (v 13) (v 12) (v 11) (v 10) (v 9) (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0)).
  { transitivity ((template variance side)[^ids 37]).
    - symmetry. apply ChiRightIdentityTransportAction.lowered_template_identity.
    - apply pair_template_instantiation. }
  rewrite shape.
  apply pair_type_formed.
  1: constructor.
  all: lazymatch goal with |- derivable [] (j_tm ?G (var ?i) _) =>
    pose proof (variable_derivable [] G i _ formed eq_refl) as located;
    first [exact located | destruct variance, side; exact located]
  end.
Qed.
Theorem identity_transport_pair_typed Sigma Gamma variance side W X a b c a2 b2 c2 a3 b3 c3 a4 b4 c4 a5 b5 c5
  l2 m2 r2 l3 m3 r3 l4 m4 r4 l5 m5 r5 L M R qL qM qR prefix outgoing :
  let D := mapT W X in
  let Q := eqm W X in
  let pre x := thenm W W X (id_ob W) x in
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma a D) -> derivable Sigma (j_tm Gamma b D) -> derivable Sigma (j_tm Gamma c D) ->
  derivable Sigma (j_tm Gamma a2 D) -> derivable Sigma (j_tm Gamma b2 D) -> derivable Sigma (j_tm Gamma c2 D) ->
  derivable Sigma (j_tm Gamma a3 D) -> derivable Sigma (j_tm Gamma b3 D) -> derivable Sigma (j_tm Gamma c3 D) ->
  derivable Sigma (j_tm Gamma a4 D) -> derivable Sigma (j_tm Gamma b4 D) -> derivable Sigma (j_tm Gamma c4 D) ->
  derivable Sigma (j_tm Gamma a5 D) -> derivable Sigma (j_tm Gamma b5 D) -> derivable Sigma (j_tm Gamma c5 D) ->
  derivable Sigma (j_tm Gamma l2 (Q a2 (pre a))) ->
  derivable Sigma (j_tm Gamma m2 (Q b2 (pre b))) ->
  derivable Sigma (j_tm Gamma r2 (Q c2 (pre c))) ->
  derivable Sigma (j_tm Gamma l3 (Q a3 a2)) -> derivable Sigma (j_tm Gamma m3 (Q b3 b2)) ->
  derivable Sigma (j_tm Gamma r3 (Q c3 c2)) -> derivable Sigma (j_tm Gamma l4 (Q a4 a3)) ->
  derivable Sigma (j_tm Gamma m4 (Q b4 b3)) -> derivable Sigma (j_tm Gamma r4 (Q c4 c3)) ->
  derivable Sigma (j_tm Gamma l5 (Q a5 a4)) -> derivable Sigma (j_tm Gamma m5 (Q b5 b4)) ->
  derivable Sigma (j_tm Gamma r5 (Q c5 c4)) -> derivable Sigma (j_tm Gamma L (Q a5 a)) ->
  derivable Sigma (j_tm Gamma M (Q b5 b)) -> derivable Sigma (j_tm Gamma R (Q c5 c)) ->
  derivable Sigma (j_tm Gamma qL (eqq W X a5 a (chain_paths W X (pre a) a2 a3 a4 a5 a l2 l3 l4 l5) L)) ->
  derivable Sigma (j_tm Gamma qM (eqq W X b5 b (chain_paths W X (pre b) b2 b3 b4 b5 b m2 m3 m4 m5) M)) ->
  derivable Sigma (j_tm Gamma qR (eqq W X c5 c (chain_paths W X (pre c) c2 c3 c4 c5 c r2 r3 r4 r5) R)) ->
  derivable Sigma (j_tm Gamma prefix (arrv variance side W X a b)) ->
  derivable Sigma (j_tm Gamma outgoing (arrv variance side W X b c)) ->
  derivable Sigma (j_tm Gamma (identity_transport_pair variance side W X a b c a2 b2 c2 a3 b3 c3 a4 b4 c4 a5 b5 c5
    l2 m2 r2 l3 m3 r3 l4 m4 r4 l5 m5 r5 L M R qL qM qR prefix outgoing)
    (identity_transport_pair_type variance side W X a b c a2 b2 c2 a3 b3 c3 a4 b4 c4 a5 b5 c5
      l2 m2 r2 l3 m3 r3 l4 m4 r4 l5 m5 r5 L M R qL qM qR prefix outgoing)).
Proof.
  intros D Q pre W_type X_type a_type b_type c_type a2_type b2_type c2_type a3_type b3_type c3_type
    a4_type b4_type c4_type a5_type b5_type c5_type l2_type m2_type r2_type l3_type m3_type r3_type
    l4_type m4_type r4_type l5_type m5_type r5_type L_type M_type R_type qL_type qM_type qR_type pref_type out_type.
  set (args := [outgoing;prefix;qR;qM;qL;R;M;L;r5;m5;l5;r4;m4;l4;r3;m3;l3;r2;m2;l2;
    c5;b5;a5;c4;b4;a4;c3;b3;a3;c2;b2;a2;c;b;a;X;W]).
  assert (shape : (template variance side)[^args] =
    identity_transport_pair_type variance side W X a b c a2 b2 c2 a3 b3 c3 a4 b4 c4 a5 b5 c5
      l2 m2 r2 l3 m3 r3 l4 m4 r4 l5 m5 r5 L M R qL qM qR prefix outgoing).
  { apply pair_template_instantiation. }
  rewrite <- shape.
  pose proof (derivable_registry_extension [] Sigma _ (pair_template_formed variance side)) as formed.
  apply reflexivity_apply_coherence.
  - exact formed.
  - apply template_coherent.
  - apply substitution_iff. split; [exact (type_context _ _ _ formed)|].
    unfold args, parameters.
    apply arguments_ext_iff; split; [|destruct variance, side; exact out_type].
    apply arguments_ext_iff; split; [|destruct variance, side; exact pref_type].
    let take H := (apply arguments_ext_iff; split; [|lazymatch goal with |- ?G => exact (H <: G) end]) in
      take qR_type; take qM_type; take qL_type; take R_type; take M_type; take L_type;
      take r5_type; take m5_type; take l5_type; take r4_type; take m4_type; take l4_type;
      take r3_type; take m3_type; take l3_type; take r2_type; take m2_type; take l2_type;
      take c5_type; take b5_type; take a5_type; take c4_type; take b4_type; take a4_type;
      take c3_type; take b3_type; take a3_type; take c2_type; take b2_type; take a2_type;
      take c_type; take b_type; take a_type; take X_type; take W_type;
      apply arguments_empty_iff; exact (term_context _ _ _ _ W_type).
Qed.
