(* Cancel the two outer endpoint paths from a comparison of transported arrows. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CanonicalCylinderPostcomposition CylinderEvaluationPostcomposition DirectedArrowEquality DirectedArrowTransportCancellation DirectedEndpointTransportLaws
  DirectedLiftTransportComposition FibrationUnaryWhiskering LaxCommaProjectionTransport LiftArrowTransformEquations
  Presupposition ProductProjectionTyping PullbackEndpointProjectionPasting PullbackLiftTotalArrow RestrictedLiftProjection
  ResultTypeFormation SphereBridgeTyping UnaryArrowTransport.
Import ListNotations.
Local Abbreviation v := var.

Section Cancellation.
Context (v : sign) (s : side) (W E X p a b A B c d C D
  ea eb sa sb xa xb la lb z w ph_a ph_b shared : tm).
Local Definition post x := thenm W E X x p.
Local Definition move := PullbackLiftTotalArrow.move_lift_leg v s W X.
Local Definition e_path u i edge := PullbackEndpointProjectionPasting.post_path W E X p u i edge.
Local Definition zE := PullbackLiftTotalArrow.move_lift_leg v s W E a b A B ea eb z.
Local Definition zX := post_lift_cell v s W E X a b z p.
Local Definition image := post_lift_cell v s W E X A B zE p.
Local Definition base := move c d (post A) (post B) sa sb w.

Definition cancellation_lhs := move (post a) (post b) C D la lb zX.
Definition cancellation_rhs := move (post A) (post B) C D xa xb base.
Local Definition sa_rev := reverse_map_equality W X (post A) c sa.
Local Definition sb_rev := reverse_map_equality W X (post B) d sb.
Local Definition image_on_base := move (post A) (post B) c d sa_rev sb_rev image.
Definition cancellation_type := eqT (arrv v s W X c d) image_on_base w.
Definition shared_transport_type := eqT (arrv v s W X C D) cancellation_rhs cancellation_lhs.
Definition source_boundary_type :=
  eqq W X C (post a) la (cylinder_endpoint_chain W X C (post A) (post a) xa (e_path A a ea)).
Definition target_boundary_type :=
  eqq W X D (post b) lb (cylinder_endpoint_chain W X D (post B) (post b) xb (e_path B b eb)).



Local Definition e_a := e_path A a ea.
Local Definition e_b := e_path B b eb.
Local Definition composed_a := cylinder_endpoint_chain W X C (post A) (post a) xa e_a.
Local Definition composed_b := cylinder_endpoint_chain W X D (post B) (post b) xb e_b.
Local Definition composed := move (post a) (post b) C D composed_a composed_b zX.
Local Definition inner := move (post a) (post b) (post A) (post B) e_a e_b zX.
Local Definition twice := move (post A) (post B) C D xa xb inner.
Local Definition moved_post := move (post A) (post B) C D xa xb image.
Local Definition equal_arrows := arrv v s W X C D.

Local Definition alignment :=
  directed_endpoint_transport_congruence v s W X (post a) (post b) C D la lb composed_a composed_b zX zX
    ph_a ph_b (reflT (arrv v s W X (post a) (post b)) zX).
Local Definition uncompose :=
  directed_arrow_equality_reverse v s W X C D twice composed
    (lift_endpoint_transport_composition v s W X (post a) (post b) (post A) (post B) C D zX e_a e_b xa xb).
Local Definition posting :=
  lift_moved_arrow_postcomposition v s W E X a b A B ea eb z p.
Local Definition post_identifies :=
  lift_transport_arrow_equation v s W X (post A) (post B) C D xa xb inner image
    (directed_arrow_equality_reverse v s W X (post A) (post B) image inner posting).
Local Definition compose := directed_arrow_equality_chain v s W X C D.
Local Definition combined :=
  compose cancellation_rhs cancellation_lhs moved_post shared
    (compose cancellation_lhs twice moved_post
      (compose cancellation_lhs composed twice alignment uncompose) post_identifies).

Local Definition cancelled :=
  directed_arrow_transport_cancellation v s W X (post A) (post B) C D xa xb base image combined.
Local Definition round_trip := transport_cancel_round_trip v s W X c d (post A) (post B) sa sb w.
Definition pullback_arrow_endpoint_cancellation :=
  LaxCommaProjectionTransport.chain v s W X c d round_trip image_on_base w
    (lift_transport_arrow_equation v s W X (post A) (post B) c d sa_rev sb_rev base image cancelled)
    (transport_cancel v s W X c d (post A) (post B) sa sb w).

Local Lemma comp_shape :
  lift_endpoint_transport_composition_type v s W X (post a) (post b) (post A) (post B) C D zX e_a e_b xa xb =
  eqT equal_arrows twice composed.
Proof. reflexivity. Qed.

Theorem pullback_arrow_endpoint_cancellation_typed Σ Γ :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ E star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ p (mapT E X)) ->
  derivable Σ (j_tm Γ a (mapT W E)) -> derivable Σ (j_tm Γ b (mapT W E)) ->
  derivable Σ (j_tm Γ A (mapT W E)) -> derivable Σ (j_tm Γ B (mapT W E)) ->
  derivable Σ (j_tm Γ c (mapT W X)) -> derivable Σ (j_tm Γ d (mapT W X)) ->
  derivable Σ (j_tm Γ C (mapT W X)) -> derivable Σ (j_tm Γ D (mapT W X)) ->
  derivable Σ (j_tm Γ ea (eqm W E A a)) -> derivable Σ (j_tm Γ eb (eqm W E B b)) ->
  derivable Σ (j_tm Γ sa (eqm W X (post A) c)) -> derivable Σ (j_tm Γ sb (eqm W X (post B) d)) ->
  derivable Σ (j_tm Γ xa (eqm W X C (post A))) -> derivable Σ (j_tm Γ xb (eqm W X D (post B))) ->
  derivable Σ (j_tm Γ la (eqm W X C (post a))) -> derivable Σ (j_tm Γ lb (eqm W X D (post b))) ->
  derivable Σ (j_tm Γ z (arrv v s W E a b)) -> derivable Σ (j_tm Γ w (arrv v s W X c d)) ->
  derivable Σ (j_tm Γ ph_a source_boundary_type) -> derivable Σ (j_tm Γ ph_b target_boundary_type) ->
  derivable Σ (j_tm Γ shared shared_transport_type) ->
  derivable Σ (j_tm Γ pullback_arrow_endpoint_cancellation cancellation_type).
Proof.
  intros checked Wt Et Xt pt atype bt At Bt ct dt Ct Dt eat ebt sat sbt xat xbt lat lbt zt wt phat phbt shared_t.
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Et Xt atype pt) as pa.
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Et Xt bt pt) as pb.
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Et Xt At pt) as pA.
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Et Xt Bt pt) as pB.
  pose proof (sphere_post_equation_typed Σ Γ W E X A a ea p checked Wt Et Xt At atype eat pt) as eatX.
  pose proof (sphere_post_equation_typed Σ Γ W E X B b eb p checked Wt Et Xt Bt bt ebt pt) as ebtX.
  pose proof (cylinder_endpoint_chain_typed Σ Γ W X C (post A) (post a) xa e_a Wt Xt Ct pA pa xat eatX) as ca.
  pose proof (cylinder_endpoint_chain_typed Σ Γ W X D (post B) (post b) xb e_b Wt Xt Dt pB pb xbt ebtX) as cb.
  pose proof (post_lift_cell_typed Σ Γ v s W E X a b z p checked Wt Et Xt atype bt zt pt) as zXt.
  pose proof (directed_arrow_refl_typed Σ Γ v s W X (post a) (post b) zX checked zXt) as zX_id.
  pose proof (directed_endpoint_transport_congruence_typed Σ Γ v s W X (post a) (post b) C D
    la lb composed_a composed_b zX zX ph_a ph_b _
    Wt Xt pa pb Ct Dt lat lbt ca cb zXt zXt phat phbt zX_id) as alignment_t.
  pose proof (lift_endpoint_transport_composition_typed Σ Γ v s W X (post a) (post b) (post A) (post B) C D
    zX e_a e_b xa xb Wt Xt pa pb pA pB Ct Dt zXt eatX ebtX xat xbt) as compose_t.
  rewrite comp_shape in compose_t.
  destruct (LaxCommaProjectionTransport.directed_equality_endpoints Σ Γ v s W X C D twice composed _ checked compose_t)
    as [twice_t composed_t].
  pose proof (directed_arrow_refl_typed Σ Γ v s W X C D twice checked twice_t) as twice_id.
  pose proof (LaxCommaProjectionTransport.chain_typed Σ Γ v s W X C D twice composed twice _ _
    Wt Xt Ct Dt twice_t composed_t twice_t compose_t twice_id) as uncompose_t.
  pose proof (lift_moved_arrow_postcomposition_typed Σ Γ v s W E X a b A B ea eb z p
    Wt Et Xt atype bt At Bt eat ebt zt pt) as post_t.
  change (derivable Σ (j_tm Γ posting (eqT (arrv v s W X (post A) (post B)) image inner))) in post_t.
  destruct (LaxCommaProjectionTransport.directed_equality_endpoints Σ Γ v s W X (post A) (post B) image inner _ checked post_t)
    as [image_t inner_t].
  pose proof (directed_arrow_refl_typed Σ Γ v s W X (post A) (post B) image checked image_t) as image_id.
  pose proof (LaxCommaProjectionTransport.chain_typed Σ Γ v s W X (post A) (post B) image inner image _ _
    Wt Xt pA pB image_t inner_t image_t post_t image_id) as posting_rev.
  pose proof (lift_transport_arrow_equation_typed Σ Γ v s W X (post A) (post B) C D xa xb inner image _
    checked Wt Xt pA pB Ct Dt xat xbt posting_rev) as identifies.
  pose proof (RestrictedLiftProjection.chain_typed_from_equations v s W Σ Γ X C D
    cancellation_lhs composed twice _ _ checked Wt Xt Ct Dt alignment_t uncompose_t) as comp_t.
  pose proof (RestrictedLiftProjection.chain_typed_from_equations v s W Σ Γ X C D
    cancellation_lhs twice moved_post _ _ checked Wt Xt Ct Dt comp_t identifies) as left_t.
  pose proof (RestrictedLiftProjection.chain_typed_from_equations v s W Σ Γ X C D
    cancellation_rhs cancellation_lhs moved_post _ _ checked Wt Xt Ct Dt shared_t left_t) as joined.
  pose proof (PullbackLiftTotalArrow.move_lift_leg_typed Σ Γ v s W X c d (post A) (post B) sa sb w
    Wt Xt ct dt pA pB sat sbt wt) as base_t.
  pose proof (directed_arrow_transport_cancellation_typed v s W X (post A) (post B) C D xa xb base image combined
    Σ Γ checked Wt Xt pA pB Ct Dt xat xbt base_t image_t joined) as cancelled_t.
  pose proof (reverse_map_equality_typed Σ Γ W X (post A) c sa Wt Xt pA ct sat) as ra.
  pose proof (reverse_map_equality_typed Σ Γ W X (post B) d sb Wt Xt pB dt sbt) as rb.
  pose proof (lift_transport_arrow_equation_typed Σ Γ v s W X (post A) (post B) c d sa_rev sb_rev base image cancelled
    checked Wt Xt pA pB ct dt ra rb cancelled_t) as return_t.
  pose proof (transport_cancel_typed Σ Γ v s W X c d (post A) (post B) sa sb w Wt Xt ct dt pA pB sat sbt wt) as round_t.
  destruct (LaxCommaProjectionTransport.directed_equality_endpoints Σ Γ v s W X c d round_trip image_on_base _
    checked return_t) as [round_trip_t image_on_base_t].
  exact (LaxCommaProjectionTransport.chain_typed Σ Γ v s W X c d round_trip image_on_base w _ _
    Wt Xt ct dt round_trip_t image_on_base_t wt return_t round_t).
Qed.
End Cancellation.
