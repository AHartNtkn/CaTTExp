(* Distribute a directed pair after posting through a typed square. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import DirectedEquationChain DirectedPostcompositionEquality DirectedPostcompositionPair
  FibrationUnaryWhiskering PullbackArrowProjectionAgreement PullbackSquareAt UnaryArrowTransport
  LaxCommaProjectionTransport ProductProjectionTyping ResultTypeFormation Presupposition SelfPullCellCoherences SelfPullSupportingCoherences.
From CaTTExp.Derived Require Import DirectedPairChangePosting DirectedPairDoublePosting DirectedPairDoublePostingBack
  ChiRightPrefixTransportTyping DirectedPairTransportCongruence DirectedPairTransportFusion DirectedPairTransportPasting.
Import ListNotations.

Section Distribution.
Context (v : sign) (s : side) (W U E S X e q p t sq a b c prefix outgoing : tm).
Local Definition seq_ := DirectedPostcompositionPair.seq_ v s W.
Local Definition composite := seq_ U a b c prefix outgoing.
Local Definition e_p := thenm U E X e p.
Local Definition q_t := thenm U S X q t.
Local Definition sq0 x := thenm W S X (thenm W U S x q) t.
Local Definition sq1 x := thenm W U X x q_t.
Local Definition sq2 x := thenm W U X x e_p.
Local Definition sq3 x := thenm W E X (thenm W U E x e) p.
Local Definition post := post_lift_cell v s W.
Local Definition post0 a b z := post S X (thenm W U S a q) (thenm W U S b q) (post U S a b z q) t.
Local Definition post1 a b z := post U X a b z q_t.
Local Definition post2 a b z := post U X a b z e_p.
Local Definition post3 a b z := post E X (thenm W U E a e) (thenm W U E b e) (post U E a b z e) p.
Local Definition l1 x := assoc3 W U S X x q t.
Local Definition l2 x := wh W U X x e_p q_t sq.
Local Definition l3 x := assoc3 W U E X x e p.
Local Definition l1_back x := reverse_map_equality W X (sq0 x) (sq1 x) (l1 x).
Local Definition sq_at x := pullback_square_at W U E S X x e q p t sq.
Local Definition arc1 a b z := directed_postcomposition_associativity true v s W U S X a b z q t.
Local Definition arc2 a b z := directed_postcomposition_equality v s W U X a b z e_p q_t sq.
Local Definition arc3 a b z := directed_postcomposition_associativity false v s W U E X a b z e p.
Local Definition square_arc a b z := square_arrow_projection_agreement v s W U E S X e q p t sq a b z.
Local Definition r0 := DirectedPairDoublePosting.double v s W U S X a b c prefix outgoing q t.
Local Definition r1 := distr v s W U a b prefix c outgoing X q_t.
Local Definition r2 := distr v s W U a b prefix c outgoing X e_p.
Local Definition r3 := DirectedPairDoublePosting.double v s W U E X a b c prefix outgoing e p.
Local Definition phase1 :=
  directed_pair_transport v s W X (sq0 a) (sq0 b) (sq0 c) (sq1 a) (sq1 b) (sq1 c)
    (l1_back a) (l1_back b) (l1_back c) (post0 a c composite) (post0 a b prefix) (post0 b c outgoing)
    (post1 a c composite) (post1 a b prefix) (post1 b c outgoing) r0
    (arc1 a c composite) (arc1 a b prefix) (arc1 b c outgoing).
Local Definition phase2 r :=
  directed_pair_transport v s W X (sq1 a) (sq1 b) (sq1 c) (sq2 a) (sq2 b) (sq2 c)
    (l2 a) (l2 b) (l2 c) (post1 a c composite) (post1 a b prefix) (post1 b c outgoing)
    (post2 a c composite) (post2 a b prefix) (post2 b c outgoing) r
    (arc2 a c composite) (arc2 a b prefix) (arc2 b c outgoing).
Local Definition phase3 r :=
  directed_pair_transport v s W X (sq2 a) (sq2 b) (sq2 c) (sq3 a) (sq3 b) (sq3 c)
    (l3 a) (l3 b) (l3 c) (post2 a c composite) (post2 a b prefix) (post2 b c outgoing)
    (post3 a c composite) (post3 a b prefix) (post3 b c outgoing) r
    (arc3 a c composite) (arc3 a b prefix) (arc3 b c outgoing).
Local Definition transported :=
  directed_pair_transport v s W X (sq0 a) (sq0 b) (sq0 c) (sq3 a) (sq3 b) (sq3 c)
    (sq_at a) (sq_at b) (sq_at c) (post0 a c composite) (post0 a b prefix) (post0 b c outgoing)
    (post3 a c composite) (post3 a b prefix) (post3 b c outgoing) r0
    (square_arc a c composite) (square_arc a b prefix) (square_arc b c outgoing).
Local Definition ungroup :=
  directed_pair_transport_pasting v s W X
    (sq0 a) (sq0 b) (sq0 c) (sq1 a) (sq1 b) (sq1 c) (sq2 a) (sq2 b) (sq2 c) (sq3 a) (sq3 b) (sq3 c)
    (post0 a c composite) (post0 a b prefix) (post0 b c outgoing)
    (post1 a c composite) (post1 a b prefix) (post1 b c outgoing)
    (post2 a c composite) (post2 a b prefix) (post2 b c outgoing)
    (post3 a c composite) (post3 a b prefix) (post3 b c outgoing)
    (l1 a) (l1 b) (l1 c) (l2 a) (l2 b) (l2 c) (l3 a) (l3 b) (l3 c) r0
    (arc1 a c composite) (arc1 a b prefix) (arc1 b c outgoing)
    (arc2 a c composite) (arc2 a b prefix) (arc2 b c outgoing)
    (arc3 a c composite) (arc3 a b prefix) (arc3 b c outgoing).
Local Definition read1 := directed_pair_double_posting_back v s W U S X a b c prefix outgoing q t.
Local Definition read2 := directed_pair_change_posting v s W U X a b c prefix outgoing e_p q_t sq.
Local Definition read3 := directed_pair_double_posting v s W U E X a b c prefix outgoing e p.
Local Definition compatible2 :=
  directed_pair_transport_congruence v s W X (sq1 a) (sq1 b) (sq1 c) (sq2 a) (sq2 b) (sq2 c)
    (l2 a) (l2 b) (l2 c) (post1 a c composite) (post1 a b prefix) (post1 b c outgoing)
    (post2 a c composite) (post2 a b prefix) (post2 b c outgoing) phase1 r1
    (arc2 a c composite) (arc2 a b prefix) (arc2 b c outgoing) read1.
Local Definition chain2 := directed_equation_chain v s W X (sq2 a) (sq2 c)
  (post2 a c composite) (seq_ X (sq2 a) (sq2 b) (sq2 c) (post2 a b prefix) (post2 b c outgoing)).
Local Definition stage2 := chain2 (phase2 phase1) (phase2 r1) r2 compatible2 read2.
Local Definition compatible3 :=
  directed_pair_transport_congruence v s W X (sq2 a) (sq2 b) (sq2 c) (sq3 a) (sq3 b) (sq3 c)
    (l3 a) (l3 b) (l3 c) (post2 a c composite) (post2 a b prefix) (post2 b c outgoing)
    (post3 a c composite) (post3 a b prefix) (post3 b c outgoing) (phase2 phase1) r2
    (arc3 a c composite) (arc3 a b prefix) (arc3 b c outgoing) stage2.
Local Definition chain3 := directed_equation_chain v s W X (sq3 a) (sq3 c)
  (post3 a c composite) (seq_ X (sq3 a) (sq3 b) (sq3 c) (post3 a b prefix) (post3 b c outgoing)).
Definition square_directed_pair_distribution :=
  chain3 transported (phase3 r2) r3 (chain3 transported (phase3 (phase2 phase1)) (phase3 r2) ungroup compatible3) read3.

Definition square_directed_pair_distribution_type :=
  eqT (eqT (arrv v s W X (sq3 a) (sq3 c)) (post3 a c composite)
    (seq_ X (sq3 a) (sq3 b) (sq3 c) (post3 a b prefix) (post3 b c outgoing))) transported r3.

Local Definition arrow0 x y := arrv v s W X (sq0 x) (sq0 y).
Local Definition arrow1 x y := arrv v s W X (sq1 x) (sq1 y).
Local Definition arrow2 x y := arrv v s W X (sq2 x) (sq2 y).
Local Definition arrow3 x y := arrv v s W X (sq3 x) (sq3 y).
Local Definition move := PullbackLiftTotalArrow.move_lift_leg v s W X.

Local Opaque thenm postc pre.
Local Lemma posted_arrow_and_paths_typed Σ Γ x y z :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ U star) ->
  derivable Σ (j_tm Γ E star) -> derivable Σ (j_tm Γ S star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ e (mapT U E)) -> derivable Σ (j_tm Γ q (mapT U S)) ->
  derivable Σ (j_tm Γ p (mapT E X)) -> derivable Σ (j_tm Γ t (mapT S X)) ->
  derivable Σ (j_tm Γ sq (eqm U X e_p q_t)) ->
  derivable Σ (j_tm Γ x (mapT W U)) -> derivable Σ (j_tm Γ y (mapT W U)) ->
  derivable Σ (j_tm Γ z (arrv v s W U x y)) ->
  derivable Σ (j_tm Γ (post0 x y z) (arrow0 x y)) /\
  derivable Σ (j_tm Γ (post1 x y z) (arrow1 x y)) /\
  derivable Σ (j_tm Γ (post2 x y z) (arrow2 x y)) /\
  derivable Σ (j_tm Γ (post3 x y z) (arrow3 x y)) /\
  derivable Σ (j_tm Γ (arc1 x y z) (eqT (arrow1 x y) (post1 x y z)
    (move (sq0 x) (sq0 y) (sq1 x) (sq1 y) (l1_back x) (l1_back y) (post0 x y z)))) /\
  derivable Σ (j_tm Γ (arc2 x y z) (eqT (arrow2 x y) (post2 x y z)
    (move (sq1 x) (sq1 y) (sq2 x) (sq2 y) (l2 x) (l2 y) (post1 x y z)))) /\
  derivable Σ (j_tm Γ (arc3 x y z) (eqT (arrow3 x y) (post3 x y z)
    (move (sq2 x) (sq2 y) (sq3 x) (sq3 y) (l3 x) (l3 y) (post2 x y z)))).
Proof.
  intros registry Wt Ut Et St Xt et qt pt tt square xt yt zt.
  pose proof (thenm_typed _ _ _ _ _ _ _ Ut Et Xt et pt) as ept.
  pose proof (thenm_typed _ _ _ _ _ _ _ Ut St Xt qt tt) as qtt.
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Ut St xt qt) as xSt.
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Ut St yt qt) as ySt.
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Ut Et xt et) as xEt.
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Ut Et yt et) as yEt.
  pose proof (post_lift_cell_typed Σ Γ v s W U S x y z q registry Wt Ut St xt yt zt qt) as zSt.
  pose proof (post_lift_cell_typed Σ Γ v s W U E x y z e registry Wt Ut Et xt yt zt et) as zEt.
  pose proof (post_lift_cell_typed Σ Γ v s W S X _ _ _ t registry Wt St Xt xSt ySt zSt tt) as z0t.
  pose proof (post_lift_cell_typed Σ Γ v s W U X x y z q_t registry Wt Ut Xt xt yt zt qtt) as z1t.
  pose proof (post_lift_cell_typed Σ Γ v s W U X x y z e_p registry Wt Ut Xt xt yt zt ept) as z2t.
  pose proof (post_lift_cell_typed Σ Γ v s W E X _ _ _ p registry Wt Et Xt xEt yEt zEt pt) as z3t.
  pose proof (directed_postcomposition_associativity_typed Σ Γ true v s W U S X x y z q t
    Wt Ut St Xt xt yt zt qt tt) as eq1.
  pose proof (directed_postcomposition_equality_typed Σ Γ v s W U X x y z e_p q_t sq
    Wt Ut Xt xt yt zt ept qtt square) as eq2.
  pose proof (directed_postcomposition_associativity_typed Σ Γ false v s W U E X x y z e p
    Wt Ut Et Xt xt yt zt et pt) as eq3.
  repeat split; assumption.
Qed.

Local Lemma posted_coordinates_typed Σ Γ x :
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ U star) ->
  derivable Σ (j_tm Γ E star) -> derivable Σ (j_tm Γ S star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ e (mapT U E)) -> derivable Σ (j_tm Γ q (mapT U S)) ->
  derivable Σ (j_tm Γ p (mapT E X)) -> derivable Σ (j_tm Γ t (mapT S X)) ->
  derivable Σ (j_tm Γ x (mapT W U)) ->
  derivable Σ (j_tm Γ (sq0 x) (mapT W X)) /\
  derivable Σ (j_tm Γ (sq1 x) (mapT W X)) /\
  derivable Σ (j_tm Γ (sq2 x) (mapT W X)) /\
  derivable Σ (j_tm Γ (sq3 x) (mapT W X)).
Proof.
  intros Wt Ut Et St Xt et qt pt tt xt.
  pose proof (thenm_typed _ _ _ _ _ _ _ Ut Et Xt et pt) as ept.
  pose proof (thenm_typed _ _ _ _ _ _ _ Ut St Xt qt tt) as qtt.
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Ut St xt qt) as xSt.
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Ut Et xt et) as xEt.
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt St Xt xSt tt) as x0t.
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Ut Xt xt qtt) as x1t.
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Ut Xt xt ept) as x2t.
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Et Xt xEt pt) as x3t.
  repeat split; assumption.
Qed.

Theorem square_directed_pair_distribution_typed Σ Γ :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ U star) ->
  derivable Σ (j_tm Γ E star) -> derivable Σ (j_tm Γ S star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ e (mapT U E)) -> derivable Σ (j_tm Γ q (mapT U S)) ->
  derivable Σ (j_tm Γ p (mapT E X)) -> derivable Σ (j_tm Γ t (mapT S X)) ->
  derivable Σ (j_tm Γ sq (eqm U X e_p q_t)) ->
  derivable Σ (j_tm Γ a (mapT W U)) -> derivable Σ (j_tm Γ b (mapT W U)) -> derivable Σ (j_tm Γ c (mapT W U)) ->
  derivable Σ (j_tm Γ prefix (arrv v s W U a b)) ->
  derivable Σ (j_tm Γ outgoing (arrv v s W U b c)) ->
  derivable Σ (j_tm Γ square_directed_pair_distribution square_directed_pair_distribution_type).
Proof.
  intros registry Wt Ut Et St Xt et qt pt tt square atype btype ctype pref out.
  pose proof (DirectedArrowEquality.directed_arrow_refl_typed Σ Γ v s W U a b prefix registry pref) as prefix_id.
  pose proof (compose_comparison_typed Σ Γ v s W U a b c prefix prefix outgoing _
    Wt Ut atype btype ctype pref pref out prefix_id) as formed_composite.
  destruct (LaxCommaProjectionTransport.directed_equality_endpoints Σ Γ v s W U a c composite composite _ registry formed_composite)
    as [composite_t _].
  pose proof (fun x y z => posted_arrow_and_paths_typed Σ Γ x y z registry Wt Ut Et St Xt et qt pt tt square) as posted.
  destruct (posted a c composite atype ctype composite_t) as (x0 & x1 & x2 & x3 & x01 & x12 & x23).
  destruct (posted a b prefix atype btype pref) as (p0 & p1 & p2 & p3 & p01 & p12 & p23).
  destruct (posted b c outgoing btype ctype out) as (k0 & k1 & k2 & k3 & k01 & k12 & k23).
  pose proof (fun x => posted_coordinates_typed Σ Γ x Wt Ut Et St Xt et qt pt tt) as coords.
  destruct (coords a atype) as (a0 & a1 & a2 & a3).
  destruct (coords b btype) as (b0 & b1 & b2 & b3).
  destruct (coords c ctype) as (c0 & c1 & c2 & c3).
  pose proof (thenm_typed _ _ _ _ _ _ _ Ut Et Xt et pt) as ept.
  pose proof (thenm_typed _ _ _ _ _ _ _ Ut St Xt qt tt) as qtt.
  pose proof (fun x xt => assoc3_typed Σ Γ W U S X x q t Wt Ut St Xt xt qt tt) as assocS.
  pose proof (fun x xt => wh_typed Σ Γ W U X x e_p q_t sq registry Wt Ut Xt xt ept qtt square) as squareW.
  pose proof (fun x xt => assoc3_typed Σ Γ W U E X x e p Wt Ut Et Xt xt et pt) as assocE.
  pose proof (directed_pair_double_posting_typed Σ Γ v s W U S X a b c prefix outgoing q t
    Wt Ut St Xt atype btype ctype pref out qt tt) as r0_path.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry r0_path)) as r0_eq.
  apply directed_equation_path_endpoints in r0_eq as [_ r0_t].
  pose proof (directed_pair_double_posting_back_typed Σ Γ v s W U S X a b c prefix outgoing q t
    Wt Ut St Xt atype btype ctype pref out qt tt) as first.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry first)) as first_eq.
  apply directed_equation_path_endpoints in first_eq as [phase1_t r1_t].
  pose proof (directed_pair_change_posting_typed Σ Γ v s W U X a b c prefix outgoing e_p q_t sq
    Wt Ut Xt atype btype ctype pref out ept qtt square) as second.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry second)) as second_eq.
  apply directed_equation_path_endpoints in second_eq as [phase2_r1_t r2_t].
  pose proof (directed_pair_double_posting_typed Σ Γ v s W U E X a b c prefix outgoing e p
    Wt Ut Et Xt atype btype ctype pref out et pt) as third.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry third)) as third_eq.
  apply directed_equation_path_endpoints in third_eq as [phase3_r2_t r3_t].
  pose proof (directed_pair_transport_pasting_typed Σ Γ v s W X
    (sq0 a) (sq0 b) (sq0 c) (sq1 a) (sq1 b) (sq1 c) (sq2 a) (sq2 b) (sq2 c) (sq3 a) (sq3 b) (sq3 c)
    (post0 a c composite) (post0 a b prefix) (post0 b c outgoing)
    (post1 a c composite) (post1 a b prefix) (post1 b c outgoing)
    (post2 a c composite) (post2 a b prefix) (post2 b c outgoing)
    (post3 a c composite) (post3 a b prefix) (post3 b c outgoing)
    (l1 a) (l1 b) (l1 c) (l2 a) (l2 b) (l2 c) (l3 a) (l3 b) (l3 c) r0
    (arc1 a c composite) (arc1 a b prefix) (arc1 b c outgoing)
    (arc2 a c composite) (arc2 a b prefix) (arc2 b c outgoing)
    (arc3 a c composite) (arc3 a b prefix) (arc3 b c outgoing)
    Wt Xt a0 b0 c0 a1 b1 c1 a2 b2 c2 a3 b3 c3 x0 p0 k0 x1 p1 k1 x2 p2 k2 x3 p3 k3
    (assocS a atype) (assocS b btype) (assocS c ctype)
    (squareW a atype) (squareW b btype) (squareW c ctype)
    (assocE a atype) (assocE b btype) (assocE c ctype) r0_t x01 p01 k01 x12 p12 k12 x23 p23 k23) as grouped.
  pose proof (directed_pair_transport_congruence_typed Σ Γ v s W X (sq1 a) (sq1 b) (sq1 c) (sq2 a) (sq2 b) (sq2 c)
    (l2 a) (l2 b) (l2 c) (post1 a c composite) (post1 a b prefix) (post1 b c outgoing)
    (post2 a c composite) (post2 a b prefix) (post2 b c outgoing) phase1 r1
    (arc2 a c composite) (arc2 a b prefix) (arc2 b c outgoing) read1
    Wt Xt a1 b1 c1 a2 b2 c2 (squareW a atype) (squareW b btype) (squareW c ctype)
    x1 p1 k1 x2 p2 k2 phase1_t r1_t x12 p12 k12 first) as between.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry between)) as between_eq.
  apply directed_equation_path_endpoints in between_eq as [phase2_phase1_t _].
  destruct (LaxCommaProjectionTransport.directed_equality_endpoints Σ Γ v s W X (sq2 a) (sq2 c) _ _ _ registry r2_t) as [_ target2].
  pose proof (directed_equation_chain_typed Σ Γ v s W X (sq2 a) (sq2 c) (post2 a c composite)
    (seq_ X (sq2 a) (sq2 b) (sq2 c) (post2 a b prefix) (post2 b c outgoing))
    (phase2 phase1) (phase2 r1) r2 compatible2 read2 Wt Xt a2 c2 x2 target2 phase2_phase1_t phase2_r1_t r2_t
    between second) as staged2.
  pose proof (directed_pair_transport_congruence_typed Σ Γ v s W X (sq2 a) (sq2 b) (sq2 c) (sq3 a) (sq3 b) (sq3 c)
    (l3 a) (l3 b) (l3 c) (post2 a c composite) (post2 a b prefix) (post2 b c outgoing)
    (post3 a c composite) (post3 a b prefix) (post3 b c outgoing) (phase2 phase1) r2
    (arc3 a c composite) (arc3 a b prefix) (arc3 b c outgoing) stage2
    Wt Xt a2 b2 c2 a3 b3 c3 (assocE a atype) (assocE b btype) (assocE c ctype)
    x2 p2 k2 x3 p3 k3 phase2_phase1_t r2_t x23 p23 k23 staged2) as last.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry grouped)) as grouped_eq.
  apply directed_equation_path_endpoints in grouped_eq as [transported_t phase3_phase2_t].
  destruct (LaxCommaProjectionTransport.directed_equality_endpoints Σ Γ v s W X (sq3 a) (sq3 c) _ _ _ registry r3_t) as [_ target3].
  pose proof (directed_equation_chain_typed Σ Γ v s W X (sq3 a) (sq3 c) (post3 a c composite)
    (seq_ X (sq3 a) (sq3 b) (sq3 c) (post3 a b prefix) (post3 b c outgoing))
    transported (phase3 (phase2 phase1)) (phase3 r2) ungroup compatible3
    Wt Xt a3 c3 x3 target3 transported_t phase3_phase2_t phase3_r2_t grouped last) as prefix_path.
  exact (directed_equation_chain_typed Σ Γ v s W X (sq3 a) (sq3 c) (post3 a c composite)
    (seq_ X (sq3 a) (sq3 b) (sq3 c) (post3 a b prefix) (post3 b c outgoing))
    transported (phase3 r2) r3 _ read3 Wt Xt a3 c3 x3 target3 transported_t phase3_r2_t r3_t prefix_path third).
Qed.
End Distribution.
