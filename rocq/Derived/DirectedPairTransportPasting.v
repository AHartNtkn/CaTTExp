(* Paste three endpoint changes of a directed factoring equation. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CoherenceSound ContractionReflexivityTyping DirectedArrowEquality DirectedEndpointTransportPasting
  DirectedPostcompositionPair EqualityTelescopeFormation LiftArrowTransformEquations LaxCommaProjectionTransport
  Presupposition PullbackLiftTotalArrow ResultTypeFormation RunSound SelfPullPasteFormation
  SubstitutionJudgment TermFormation TypedRenaming UnaryArrowTransport.
From CaTTExp.Derived Require Import DirectedPairTransportFusion.
Import ListNotations.

Section Pasting.
Context (v : sign) (s : side)
  (W X a0 b0 c0 a1 b1 c1 a2 b2 c2 a3 b3 c3 x0 p0 k0 x1 p1 k1 x2 p2 k2 x3 p3 k3 l1 m1 n1 l2 m2 n2 l3 m3 n3 old mx1 mp1 mk1 mx2 mp2 mk2 mx3 mp3 mk3 : tm).

Local Definition move := PullbackLiftTotalArrow.move_lift_leg v s W X.
Local Definition inverse a b r := reverse_map_equality W X a b r.
Local Definition paste := three (mH W X).

Local Definition join a0 b0 a1 b1 a2 b2 a3 b3 z0 z1 z2 z3 l1 l2 l3 r1 r2 r3 h1 h2 h3 :=
  let lift2 := move a1 b1 a2 b2 l2 r2 in
  let lift3 := move a2 b2 a3 b3 l3 r3 in
  let step1 := move a0 b0 a1 b1 (inverse a0 a1 l1) (inverse b0 b1 r1) z0 in
  let first := lift3 z2 in
  let second := lift3 (lift2 z1) in
  let third := lift3 (lift2 step1) in
  let finish := move a0 b0 a3 b3 (paste a3 a2 a1 a0 l3 l2 l1) (paste b3 b2 b1 b0 r3 r2 r1) z0 in
  let lift_eq := lift_transport_arrow_equation v s W X in
  let eq2 := lift_eq a2 b2 a3 b3 l3 r3 z2 (lift2 z1) h2 in
  let eq3 := lift_eq a2 b2 a3 b3 l3 r3 (lift2 z1) (lift2 step1) (lift_eq a1 b1 a2 b2 l2 r2 z1 step1 h1) in
  let eq4 := directed_endpoint_transport_pasting v s W X a3 a2 a1 a0 b3 b2 b1 b0 l3 l2 l1 r3 r2 r1 z0 in
  let chain := directed_arrow_equality_chain v s W X a3 b3 in
  chain z3 second finish (chain z3 first second h3 eq2) (chain second third finish eq3 eq4).

Local Lemma join_typed Σ Γ a0_ b0_ a1_ b1_ a2_ b2_ a3_ b3_ z0_ z1_ z2_ z3_ l1_ l2_ l3_ r1_ r2_ r3_ h1_ h2_ h3_ :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ a0_ (mapT W X)) ->
  derivable Σ (j_tm Γ b0_ (mapT W X)) ->
  derivable Σ (j_tm Γ a1_ (mapT W X)) ->
  derivable Σ (j_tm Γ b1_ (mapT W X)) ->
  derivable Σ (j_tm Γ a2_ (mapT W X)) ->
  derivable Σ (j_tm Γ b2_ (mapT W X)) ->
  derivable Σ (j_tm Γ a3_ (mapT W X)) ->
  derivable Σ (j_tm Γ b3_ (mapT W X)) ->
  derivable Σ (j_tm Γ z0_ (arrv v s W X a0_ b0_)) ->
  derivable Σ (j_tm Γ z1_ (arrv v s W X a1_ b1_)) ->
  derivable Σ (j_tm Γ z2_ (arrv v s W X a2_ b2_)) ->
  derivable Σ (j_tm Γ z3_ (arrv v s W X a3_ b3_)) ->
  derivable Σ (j_tm Γ l1_ (eqm W X a0_ a1_)) ->
  derivable Σ (j_tm Γ l2_ (eqm W X a2_ a1_)) ->
  derivable Σ (j_tm Γ l3_ (eqm W X a3_ a2_)) ->
  derivable Σ (j_tm Γ r1_ (eqm W X b0_ b1_)) ->
  derivable Σ (j_tm Γ r2_ (eqm W X b2_ b1_)) ->
  derivable Σ (j_tm Γ r3_ (eqm W X b3_ b2_)) ->
  derivable Σ (j_tm Γ h1_ (eqT (arrv v s W X a1_ b1_) z1_ (move a0_ b0_ a1_ b1_ (inverse a0_ a1_ l1_) (inverse b0_ b1_ r1_) z0_))) ->
  derivable Σ (j_tm Γ h2_ (eqT (arrv v s W X a2_ b2_) z2_ (move a1_ b1_ a2_ b2_ l2_ r2_ z1_))) ->
  derivable Σ (j_tm Γ h3_ (eqT (arrv v s W X a3_ b3_) z3_ (move a2_ b2_ a3_ b3_ l3_ r3_ z2_))) ->
  derivable Σ (j_tm Γ (join a0_ b0_ a1_ b1_ a2_ b2_ a3_ b3_ z0_ z1_ z2_ z3_ l1_ l2_ l3_ r1_ r2_ r3_ h1_ h2_ h3_)
    (eqT (arrv v s W X a3_ b3_) z3_ (move a0_ b0_ a3_ b3_ (paste a3_ a2_ a1_ a0_ l3_ l2_ l1_) (paste b3_ b2_ b1_ b0_ r3_ r2_ r1_) z0_))).
Proof.
  intros registry Wt Xt A0 B0 A1 B1 A2 B2 A3 B3 Z0 Z1 Z2 Z3 L1 L2 L3 R1 R2 R3 H1 H2 H3.
  pose proof (lift_transport_arrow_equation_typed Σ Γ v s W X a1_ b1_ a2_ b2_ l2_ r2_ z1_
    (move a0_ b0_ a1_ b1_ (inverse a0_ a1_ l1_) (inverse b0_ b1_ r1_) z0_) h1_ registry Wt Xt A1 B1 A2 B2 L2 R2 H1) as carried.
  pose proof (lift_transport_arrow_equation_typed Σ Γ v s W X a2_ b2_ a3_ b3_ l3_ r3_ z2_ _
    h2_ registry Wt Xt A2 B2 A3 B3 L3 R3 H2) as second.
  pose proof (lift_transport_arrow_equation_typed Σ Γ v s W X a2_ b2_ a3_ b3_ l3_ r3_ _ _
    _ registry Wt Xt A2 B2 A3 B3 L3 R3 carried) as third.
  pose proof (directed_endpoint_transport_pasting_typed Σ Γ v s W X a3_ a2_ a1_ a0_ b3_ b2_ b1_ b0_
    l3_ l2_ l1_ r3_ r2_ r1_ z0_ Wt Xt A3 A2 A1 A0 B3 B2 B1 B0 L3 L2 L1 R3 R2 R1 Z0) as fourth.
  destruct (LaxCommaProjectionTransport.directed_equality_endpoints Σ Γ v s W X a3_ b3_ _ _ _ registry second)
    as [stage1 stage2].
  destruct (LaxCommaProjectionTransport.directed_equality_endpoints Σ Γ v s W X a3_ b3_ _ _ _ registry fourth)
    as [stage3 finish].
  pose proof (directed_arrow_equality_chain_typed Σ Γ v s W X a3_ b3_ z3_ _ _ h3_ _
    registry Wt Xt A3 B3 Z3 stage1 stage2 H3 second) as prefix.
  pose proof (directed_arrow_equality_chain_typed Σ Γ v s W X a3_ b3_ _ _ _ _ _
    registry Wt Xt A3 B3 stage2 stage3 finish third fourth) as suffix.
  exact (directed_arrow_equality_chain_typed Σ Γ v s W X a3_ b3_ z3_ _ _ _ _
    registry Wt Xt A3 B3 Z3 stage2 finish prefix suffix).
Qed.

Local Definition mx := join a0 c0 a1 c1 a2 c2 a3 c3 x0 x1 x2 x3 l1 l2 l3 n1 n2 n3 mx1 mx2 mx3.
Local Definition mp := join a0 b0 a1 b1 a2 b2 a3 b3 p0 p1 p2 p3 l1 l2 l3 m1 m2 m3 mp1 mp2 mp3.
Local Definition mk := join b0 c0 b1 c1 b2 c2 b3 c3 k0 k1 k2 k3 m1 m2 m3 n1 n2 n3 mk1 mk2 mk3.
Local Definition first := directed_pair_transport v s W X a0 b0 c0 a1 b1 c1
  (inverse a0 a1 l1) (inverse b0 b1 m1) (inverse c0 c1 n1) x0 p0 k0 x1 p1 k1 old mx1 mp1 mk1.
Local Definition second := directed_pair_transport v s W X a1 b1 c1 a2 b2 c2 l2 m2 n2 x1 p1 k1 x2 p2 k2 first mx2 mp2 mk2.
Local Definition third := directed_pair_transport v s W X a2 b2 c2 a3 b3 c3 l3 m3 n3 x2 p2 k2 x3 p3 k3 second mx3 mp3 mk3.
Local Definition pasted := directed_pair_transport v s W X a0 b0 c0 a3 b3 c3
  (paste a3 a2 a1 a0 l3 l2 l1) (paste b3 b2 b1 b0 m3 m2 m1) (paste c3 c2 c1 c0 n3 n2 n1)
  x0 p0 k0 x3 p3 k3 old mx mp mk.

Definition directed_pair_transport_pasting_type :=
  eqT (eqT (arrv v s W X a3 c3) x3 (DirectedPostcompositionPair.seq_ v s W X a3 b3 c3 p3 k3)) pasted third.
Local Lemma pasting_type_formed Σ Γ :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ W (star)) ->
  derivable Σ (j_tm Γ X (star)) ->
  derivable Σ (j_tm Γ a0 (mapT W X)) ->
  derivable Σ (j_tm Γ b0 (mapT W X)) ->
  derivable Σ (j_tm Γ c0 (mapT W X)) ->
  derivable Σ (j_tm Γ a1 (mapT W X)) ->
  derivable Σ (j_tm Γ b1 (mapT W X)) ->
  derivable Σ (j_tm Γ c1 (mapT W X)) ->
  derivable Σ (j_tm Γ a2 (mapT W X)) ->
  derivable Σ (j_tm Γ b2 (mapT W X)) ->
  derivable Σ (j_tm Γ c2 (mapT W X)) ->
  derivable Σ (j_tm Γ a3 (mapT W X)) ->
  derivable Σ (j_tm Γ b3 (mapT W X)) ->
  derivable Σ (j_tm Γ c3 (mapT W X)) ->
  derivable Σ (j_tm Γ x0 (arrv v s W X a0 c0)) ->
  derivable Σ (j_tm Γ p0 (arrv v s W X a0 b0)) ->
  derivable Σ (j_tm Γ k0 (arrv v s W X b0 c0)) ->
  derivable Σ (j_tm Γ x1 (arrv v s W X a1 c1)) ->
  derivable Σ (j_tm Γ p1 (arrv v s W X a1 b1)) ->
  derivable Σ (j_tm Γ k1 (arrv v s W X b1 c1)) ->
  derivable Σ (j_tm Γ x2 (arrv v s W X a2 c2)) ->
  derivable Σ (j_tm Γ p2 (arrv v s W X a2 b2)) ->
  derivable Σ (j_tm Γ k2 (arrv v s W X b2 c2)) ->
  derivable Σ (j_tm Γ x3 (arrv v s W X a3 c3)) ->
  derivable Σ (j_tm Γ p3 (arrv v s W X a3 b3)) ->
  derivable Σ (j_tm Γ k3 (arrv v s W X b3 c3)) ->
  derivable Σ (j_tm Γ l1 (eqm W X a0 a1)) ->
  derivable Σ (j_tm Γ m1 (eqm W X b0 b1)) ->
  derivable Σ (j_tm Γ n1 (eqm W X c0 c1)) ->
  derivable Σ (j_tm Γ l2 (eqm W X a2 a1)) ->
  derivable Σ (j_tm Γ m2 (eqm W X b2 b1)) ->
  derivable Σ (j_tm Γ n2 (eqm W X c2 c1)) ->
  derivable Σ (j_tm Γ l3 (eqm W X a3 a2)) ->
  derivable Σ (j_tm Γ m3 (eqm W X b3 b2)) ->
  derivable Σ (j_tm Γ n3 (eqm W X c3 c2)) ->
  derivable Σ (j_tm Γ old (eqT (arrv v s W X a0 c0) x0 (DirectedPostcompositionPair.seq_ v s W X a0 b0 c0 p0 k0))) ->
  derivable Σ (j_tm Γ mx1 (eqT (arrv v s W X a1 c1) x1 (move a0 c0 a1 c1 (inverse a0 a1 l1) (inverse c0 c1 n1) x0))) ->
  derivable Σ (j_tm Γ mp1 (eqT (arrv v s W X a1 b1) p1 (move a0 b0 a1 b1 (inverse a0 a1 l1) (inverse b0 b1 m1) p0))) ->
  derivable Σ (j_tm Γ mk1 (eqT (arrv v s W X b1 c1) k1 (move b0 c0 b1 c1 (inverse b0 b1 m1) (inverse c0 c1 n1) k0))) ->
  derivable Σ (j_tm Γ mx2 (eqT (arrv v s W X a2 c2) x2 (move a1 c1 a2 c2 l2 n2 x1))) ->
  derivable Σ (j_tm Γ mp2 (eqT (arrv v s W X a2 b2) p2 (move a1 b1 a2 b2 l2 m2 p1))) ->
  derivable Σ (j_tm Γ mk2 (eqT (arrv v s W X b2 c2) k2 (move b1 c1 b2 c2 m2 n2 k1))) ->
  derivable Σ (j_tm Γ mx3 (eqT (arrv v s W X a3 c3) x3 (move a2 c2 a3 c3 l3 n3 x2))) ->
  derivable Σ (j_tm Γ mp3 (eqT (arrv v s W X a3 b3) p3 (move a2 b2 a3 b3 l3 m3 p2))) ->
  derivable Σ (j_tm Γ mk3 (eqT (arrv v s W X b3 c3) k3 (move b2 c2 b3 c3 m3 n3 k2))) ->
  derivable Σ (j_ty Γ directed_pair_transport_pasting_type).
Proof.
  intros registry W_t X_t a0_t b0_t c0_t a1_t b1_t c1_t a2_t b2_t c2_t a3_t b3_t c3_t x0_t p0_t k0_t x1_t p1_t k1_t x2_t p2_t k2_t x3_t p3_t k3_t l1_t m1_t n1_t l2_t m2_t n2_t l3_t m3_t n3_t old_t mx1_t mp1_t mk1_t mx2_t mp2_t mk2_t mx3_t mp3_t mk3_t.
  pose proof (reverse_map_equality_typed Σ Γ W X a0 a1 l1 W_t X_t a0_t a1_t l1_t) as l_back.
  pose proof (three_typed Σ Γ W X a3 a2 a1 a0 l3 l2 l1
    W_t X_t a3_t a2_t a1_t a0_t l3_t l2_t l1_t) as l_paste.
  pose proof (reverse_map_equality_typed Σ Γ W X b0 b1 m1 W_t X_t b0_t b1_t m1_t) as m_back.
  pose proof (three_typed Σ Γ W X b3 b2 b1 b0 m3 m2 m1
    W_t X_t b3_t b2_t b1_t b0_t m3_t m2_t m1_t) as m_paste.
  pose proof (reverse_map_equality_typed Σ Γ W X c0 c1 n1 W_t X_t c0_t c1_t n1_t) as n_back.
  pose proof (three_typed Σ Γ W X c3 c2 c1 c0 n3 n2 n1
    W_t X_t c3_t c2_t c1_t c0_t n3_t n2_t n1_t) as n_paste.
  pose proof (directed_pair_transport_typed v s W X a0 b0 c0 a1 b1 c1
    (inverse a0 a1 l1) (inverse b0 b1 m1) (inverse c0 c1 n1) x0 p0 k0 x1 p1 k1 old mx1 mp1 mk1 Σ Γ registry
    W_t X_t a0_t b0_t c0_t a1_t b1_t c1_t
    l_back m_back n_back x0_t p0_t k0_t x1_t p1_t k1_t old_t
    mx1_t mp1_t mk1_t) as first_t.
  pose proof (directed_pair_transport_typed v s W X a1 b1 c1 a2 b2 c2
    l2 m2 n2 x1 p1 k1 x2 p2 k2 first mx2 mp2 mk2 Σ Γ registry
    W_t X_t a1_t b1_t c1_t a2_t b2_t c2_t
    l2_t m2_t n2_t x1_t p1_t k1_t x2_t p2_t k2_t first_t
    mx2_t mp2_t mk2_t) as second_t.
  pose proof (directed_pair_transport_typed v s W X a2 b2 c2 a3 b3 c3
    l3 m3 n3 x2 p2 k2 x3 p3 k3 second mx3 mp3 mk3 Σ Γ registry
    W_t X_t a2_t b2_t c2_t a3_t b3_t c3_t
    l3_t m3_t n3_t x2_t p2_t k2_t x3_t p3_t k3_t second_t
    mx3_t mp3_t mk3_t) as third_t.
  pose proof (join_typed Σ Γ a0 c0 a1 c1 a2 c2 a3 c3 x0 x1 x2 x3 l1 l2 l3 n1 n2 n3 mx1 mx2 mx3
    registry W_t X_t a0_t c0_t a1_t c1_t a2_t c2_t a3_t c3_t x0_t x1_t x2_t x3_t
    l1_t l2_t l3_t n1_t n2_t n3_t mx1_t mx2_t mx3_t) as mx_t.
  pose proof (join_typed Σ Γ a0 b0 a1 b1 a2 b2 a3 b3 p0 p1 p2 p3 l1 l2 l3 m1 m2 m3 mp1 mp2 mp3
    registry W_t X_t a0_t b0_t a1_t b1_t a2_t b2_t a3_t b3_t p0_t p1_t p2_t p3_t
    l1_t l2_t l3_t m1_t m2_t m3_t mp1_t mp2_t mp3_t) as mp_t.
  pose proof (join_typed Σ Γ b0 c0 b1 c1 b2 c2 b3 c3 k0 k1 k2 k3 m1 m2 m3 n1 n2 n3 mk1 mk2 mk3
    registry W_t X_t b0_t c0_t b1_t c1_t b2_t c2_t b3_t c3_t k0_t k1_t k2_t k3_t
    m1_t m2_t m3_t n1_t n2_t n3_t mk1_t mk2_t mk3_t) as mk_t.
  pose proof (directed_pair_transport_typed v s W X a0 b0 c0 a3 b3 c3
    (paste a3 a2 a1 a0 l3 l2 l1) (paste b3 b2 b1 b0 m3 m2 m1) (paste c3 c2 c1 c0 n3 n2 n1)
    x0 p0 k0 x3 p3 k3 old mx mp mk Σ Γ registry W_t X_t a0_t b0_t c0_t a3_t b3_t c3_t
    l_paste m_paste n_paste x0_t p0_t k0_t x3_t p3_t k3_t old_t mx_t mp_t mk_t) as pasted_t.
  unfold directed_pair_transport_pasting_type.
  apply equality_type_formation_at_last_gap.
  - exact (Logic.proj2 (term_presupposition _ _ _ _ registry third_t)).
  - exact pasted_t.
  - exact third_t.
Qed.

End Pasting.

Local Definition parameters v s :=
  let move := PullbackLiftTotalArrow.move_lift_leg v s (var 0) (var 1) in
  let left := reverse_map_equality (var 0) (var 1) (var 2) (var 5) (var 26) in
  let middle := reverse_map_equality (var 0) (var 1) (var 3) (var 6) (var 27) in
  let right := reverse_map_equality (var 0) (var 1) (var 4) (var 7) (var 28) in
  [star;
   star;
   mapT (var 0) (var 1);
   mapT (var 0) (var 1);
   mapT (var 0) (var 1);
   mapT (var 0) (var 1);
   mapT (var 0) (var 1);
   mapT (var 0) (var 1);
   mapT (var 0) (var 1);
   mapT (var 0) (var 1);
   mapT (var 0) (var 1);
   mapT (var 0) (var 1);
   mapT (var 0) (var 1);
   mapT (var 0) (var 1);
   arrv v s (var 0) (var 1) (var 2) (var 4);
   arrv v s (var 0) (var 1) (var 2) (var 3);
   arrv v s (var 0) (var 1) (var 3) (var 4);
   arrv v s (var 0) (var 1) (var 5) (var 7);
   arrv v s (var 0) (var 1) (var 5) (var 6);
   arrv v s (var 0) (var 1) (var 6) (var 7);
   arrv v s (var 0) (var 1) (var 8) (var 10);
   arrv v s (var 0) (var 1) (var 8) (var 9);
   arrv v s (var 0) (var 1) (var 9) (var 10);
   arrv v s (var 0) (var 1) (var 11) (var 13);
   arrv v s (var 0) (var 1) (var 11) (var 12);
   arrv v s (var 0) (var 1) (var 12) (var 13);
   eqm (var 0) (var 1) (var 2) (var 5);
   eqm (var 0) (var 1) (var 3) (var 6);
   eqm (var 0) (var 1) (var 4) (var 7);
   eqm (var 0) (var 1) (var 8) (var 5);
   eqm (var 0) (var 1) (var 9) (var 6);
   eqm (var 0) (var 1) (var 10) (var 7);
   eqm (var 0) (var 1) (var 11) (var 8);
   eqm (var 0) (var 1) (var 12) (var 9);
   eqm (var 0) (var 1) (var 13) (var 10);
   eqT (arrv v s (var 0) (var 1) (var 2) (var 4)) (var 14) (DirectedPostcompositionPair.seq_ v s (var 0) (var 1) (var 2) (var 3) (var 4) (var 15) (var 16));
   eqT (arrv v s (var 0) (var 1) (var 5) (var 7)) (var 17) (move (var 2) (var 4) (var 5) (var 7) left right (var 14));
   eqT (arrv v s (var 0) (var 1) (var 5) (var 6)) (var 18) (move (var 2) (var 3) (var 5) (var 6) left middle (var 15));
   eqT (arrv v s (var 0) (var 1) (var 6) (var 7)) (var 19) (move (var 3) (var 4) (var 6) (var 7) middle right (var 16));
   eqT (arrv v s (var 0) (var 1) (var 8) (var 10)) (var 20) (move (var 5) (var 7) (var 8) (var 10) (var 29) (var 31) (var 17));
   eqT (arrv v s (var 0) (var 1) (var 8) (var 9)) (var 21) (move (var 5) (var 6) (var 8) (var 9) (var 29) (var 30) (var 18));
   eqT (arrv v s (var 0) (var 1) (var 9) (var 10)) (var 22) (move (var 6) (var 7) (var 9) (var 10) (var 30) (var 31) (var 19));
   eqT (arrv v s (var 0) (var 1) (var 11) (var 13)) (var 23) (move (var 8) (var 10) (var 11) (var 13) (var 32) (var 34) (var 20));
   eqT (arrv v s (var 0) (var 1) (var 11) (var 12)) (var 24) (move (var 8) (var 9) (var 11) (var 12) (var 32) (var 33) (var 21));
   eqT (arrv v s (var 0) (var 1) (var 12) (var 13)) (var 25) (move (var 9) (var 10) (var 12) (var 13) (var 33) (var 34) (var 22))].

Local Definition template v s :=
  directed_pair_transport_pasting_type v s (var 44) (var 43) (var 42) (var 41) (var 40) (var 39) (var 38) (var 37) (var 36) (var 35) (var 34) (var 33) (var 32) (var 31) (var 30) (var 29) (var 28) (var 27) (var 26) (var 25) (var 24) (var 23) (var 22) (var 21) (var 20) (var 19) (var 18) (var 17) (var 16) (var 15) (var 14) (var 13) (var 12) (var 11) (var 10) (var 9) (var 8) (var 7) (var 6) (var 5) (var 4) (var 3) (var 2) (var 1) (var 0).

Local Lemma model_coherent v s :
  side_holds (s_coherent (tel_ctx (parameters v s)) (template v s)).
Proof. apply (coherent_b_sound 170). destruct v, s; vm_compute; reflexivity. Qed.

Local Lemma empty_context : derivable [] (j_ctx []).
Proof. eapply derive; [apply r_empty|constructor]. Qed.
Local Lemma model_typed v s : derivable [] (j_ty (tel_ctx (parameters v s)) (template v s)).
Proof.
  set (D := tel_ctx (parameters v s)).
  assert (formed : derivable [] (j_ctx D)).
  { apply (run_sound [] 130 [] _ empty_context). destruct v, s; vm_compute; reflexivity. }
  unfold template.
  apply pasting_type_formed; [constructor|..].
  all: lazymatch goal with |- derivable [] (j_tm ?Γ (var ?i) _) =>
    pose proof (variable_derivable [] Γ i _ formed eq_refl) as located;
    first [exact located | destruct v, s; exact located]
  end.
Qed.

Definition directed_pair_transport_pasting v s W X a0 b0 c0 a1 b1 c1 a2
    b2 c2 a3 b3 c3 x0 p0 k0 x1
    p1 k1 x2 p2 k2 x3 p3 k3 l1
    m1 n1 l2 m2 n2 l3 m3 n3 old
    mx1 mp1 mk1 mx2 mp2 mk2 mx3 mp3 mk3 :=
  coh (tel_ctx (parameters v s)) (template v s) [mk3;mp3;mx3;mk2;mp2;mx2;mk1;mp1;mx1;old;n3;m3;l3;n2;m2;l2;n1;m1;l1;k3;p3;x3;k2;p2;x2;k1;p1;x1;k0;p0;x0;c3;b3;a3;c2;b2;a2;c1;b1;a1;c0;b0;a0;X;W].

Theorem directed_pair_transport_pasting_typed Σ Γ v s W X a0 b0 c0 a1 b1 c1 a2
    b2 c2 a3 b3 c3 x0 p0 k0 x1
    p1 k1 x2 p2 k2 x3 p3 k3 l1
    m1 n1 l2 m2 n2 l3 m3 n3 old
    mx1 mp1 mk1 mx2 mp2 mk2 mx3 mp3 mk3 :
  derivable Σ (j_tm Γ W (star)) ->
  derivable Σ (j_tm Γ X (star)) ->
  derivable Σ (j_tm Γ a0 (mapT W X)) ->
  derivable Σ (j_tm Γ b0 (mapT W X)) ->
  derivable Σ (j_tm Γ c0 (mapT W X)) ->
  derivable Σ (j_tm Γ a1 (mapT W X)) ->
  derivable Σ (j_tm Γ b1 (mapT W X)) ->
  derivable Σ (j_tm Γ c1 (mapT W X)) ->
  derivable Σ (j_tm Γ a2 (mapT W X)) ->
  derivable Σ (j_tm Γ b2 (mapT W X)) ->
  derivable Σ (j_tm Γ c2 (mapT W X)) ->
  derivable Σ (j_tm Γ a3 (mapT W X)) ->
  derivable Σ (j_tm Γ b3 (mapT W X)) ->
  derivable Σ (j_tm Γ c3 (mapT W X)) ->
  derivable Σ (j_tm Γ x0 (arrv v s W X a0 c0)) ->
  derivable Σ (j_tm Γ p0 (arrv v s W X a0 b0)) ->
  derivable Σ (j_tm Γ k0 (arrv v s W X b0 c0)) ->
  derivable Σ (j_tm Γ x1 (arrv v s W X a1 c1)) ->
  derivable Σ (j_tm Γ p1 (arrv v s W X a1 b1)) ->
  derivable Σ (j_tm Γ k1 (arrv v s W X b1 c1)) ->
  derivable Σ (j_tm Γ x2 (arrv v s W X a2 c2)) ->
  derivable Σ (j_tm Γ p2 (arrv v s W X a2 b2)) ->
  derivable Σ (j_tm Γ k2 (arrv v s W X b2 c2)) ->
  derivable Σ (j_tm Γ x3 (arrv v s W X a3 c3)) ->
  derivable Σ (j_tm Γ p3 (arrv v s W X a3 b3)) ->
  derivable Σ (j_tm Γ k3 (arrv v s W X b3 c3)) ->
  derivable Σ (j_tm Γ l1 (eqm W X a0 a1)) ->
  derivable Σ (j_tm Γ m1 (eqm W X b0 b1)) ->
  derivable Σ (j_tm Γ n1 (eqm W X c0 c1)) ->
  derivable Σ (j_tm Γ l2 (eqm W X a2 a1)) ->
  derivable Σ (j_tm Γ m2 (eqm W X b2 b1)) ->
  derivable Σ (j_tm Γ n2 (eqm W X c2 c1)) ->
  derivable Σ (j_tm Γ l3 (eqm W X a3 a2)) ->
  derivable Σ (j_tm Γ m3 (eqm W X b3 b2)) ->
  derivable Σ (j_tm Γ n3 (eqm W X c3 c2)) ->
  derivable Σ (j_tm Γ old (eqT (arrv v s W X a0 c0) x0 (DirectedPostcompositionPair.seq_ v s W X a0 b0 c0 p0 k0))) ->
  derivable Σ (j_tm Γ mx1 (eqT (arrv v s W X a1 c1) x1 (PullbackLiftTotalArrow.move_lift_leg v s W X a0 c0 a1 c1 (reverse_map_equality W X a0 a1 l1) (reverse_map_equality W X c0 c1 n1) x0))) ->
  derivable Σ (j_tm Γ mp1 (eqT (arrv v s W X a1 b1) p1 (PullbackLiftTotalArrow.move_lift_leg v s W X a0 b0 a1 b1 (reverse_map_equality W X a0 a1 l1) (reverse_map_equality W X b0 b1 m1) p0))) ->
  derivable Σ (j_tm Γ mk1 (eqT (arrv v s W X b1 c1) k1 (PullbackLiftTotalArrow.move_lift_leg v s W X b0 c0 b1 c1 (reverse_map_equality W X b0 b1 m1) (reverse_map_equality W X c0 c1 n1) k0))) ->
  derivable Σ (j_tm Γ mx2 (eqT (arrv v s W X a2 c2) x2 (PullbackLiftTotalArrow.move_lift_leg v s W X a1 c1 a2 c2 l2 n2 x1))) ->
  derivable Σ (j_tm Γ mp2 (eqT (arrv v s W X a2 b2) p2 (PullbackLiftTotalArrow.move_lift_leg v s W X a1 b1 a2 b2 l2 m2 p1))) ->
  derivable Σ (j_tm Γ mk2 (eqT (arrv v s W X b2 c2) k2 (PullbackLiftTotalArrow.move_lift_leg v s W X b1 c1 b2 c2 m2 n2 k1))) ->
  derivable Σ (j_tm Γ mx3 (eqT (arrv v s W X a3 c3) x3 (PullbackLiftTotalArrow.move_lift_leg v s W X a2 c2 a3 c3 l3 n3 x2))) ->
  derivable Σ (j_tm Γ mp3 (eqT (arrv v s W X a3 b3) p3 (PullbackLiftTotalArrow.move_lift_leg v s W X a2 b2 a3 b3 l3 m3 p2))) ->
  derivable Σ (j_tm Γ mk3 (eqT (arrv v s W X b3 c3) k3 (PullbackLiftTotalArrow.move_lift_leg v s W X b2 c2 b3 c3 m3 n3 k2))) ->
  derivable Σ (j_tm Γ (directed_pair_transport_pasting v s W X a0 b0 c0 a1 b1 c1 a2
    b2 c2 a3 b3 c3 x0 p0 k0 x1
    p1 k1 x2 p2 k2 x3 p3 k3 l1
    m1 n1 l2 m2 n2 l3 m3 n3 old
    mx1 mp1 mk1 mx2 mp2 mk2 mx3 mp3 mk3)
    (directed_pair_transport_pasting_type v s W X a0 b0 c0 a1 b1 c1 a2
    b2 c2 a3 b3 c3 x0 p0 k0 x1
    p1 k1 x2 p2 k2 x3 p3 k3 l1
    m1 n1 l2 m2 n2 l3 m3 n3 old
    mx1 mp1 mk1 mx2 mp2 mk2 mx3 mp3 mk3)).
Proof.
  intros W_t X_t a0_t b0_t c0_t a1_t b1_t c1_t a2_t b2_t c2_t a3_t b3_t c3_t x0_t p0_t k0_t x1_t p1_t k1_t x2_t p2_t k2_t x3_t p3_t k3_t l1_t m1_t n1_t l2_t m2_t n2_t l3_t m3_t n3_t old_t mx1_t mp1_t mk1_t mx2_t mp2_t mk2_t mx3_t mp3_t mk3_t.
  set (Θ := tel_ctx (parameters v s)).
  set (T := template v s).
  set (args := [mk3;mp3;mx3;mk2;mp2;mx2;mk1;mp1;mx1;old;n3;m3;l3;n2;m2;l2;n1;m1;l1;k3;p3;x3;k2;p2;x2;k1;p1;x1;k0;p0;x0;c3;b3;a3;c2;b2;a2;c1;b1;a1;c0;b0;a0;X;W]).
  assert (formed : derivable Σ (j_ty Θ T)).
  { change Σ with ([] ++ Σ). apply derivable_registry_extension, model_typed. }
  replace (directed_pair_transport_pasting_type v s W X a0 b0 c0 a1 b1 c1 a2
    b2 c2 a3 b3 c3 x0 p0 k0 x1
    p1 k1 x2 p2 k2 x3 p3 k3 l1
    m1 n1 l2 m2 n2 l3 m3 n3 old
    mx1 mp1 mk1 mx2 mp2 mk2 mx3 mp3 mk3) with (T[^ args]).
  2: { destruct v, s; lazymatch goal with |- ?lhs = ?rhs => exact (eq_refl lhs <: lhs = rhs) end. }
  unfold directed_pair_transport_pasting.
  apply reflexivity_apply_coherence; [exact formed|apply model_coherent|].
  apply substitution_iff. split; [exact (type_context _ _ _ formed)|].
  destruct v, s; repeat (apply arguments_ext_iff; split; [|assumption]);
    apply arguments_empty_iff; exact (term_context _ _ _ _ W_t).
Qed.
