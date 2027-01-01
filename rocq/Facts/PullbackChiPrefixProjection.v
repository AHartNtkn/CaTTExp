(* Project a prefixed pulled-back lift and identify it with the restricted lift. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import DirectedArrowEquality DirectedEndpointSpanCancellation
  FibrationUnaryWhiskering LiftArrowTransformEquations MovedArrowPrecomposition ProductProjectionTyping RestrictedLiftProjection
  PullbackLiftTotalArrow SelfPullCellCoherences SelfPullSupportingCoherences UnaryArrowTransport UnaryMapEquations UnaryWhiskeringEquations.


Definition pullback_chi_source_change W V U E u f g e comparison :=
  let flat := thenm W V E u (thenm V U E f e) in
  let restricted := thenm W V E u g in
  let projected := thenm W U E (thenm W V U u f) e in
  unary_map_span W E flat restricted projected
    (wh W V E u (thenm V U E f e) g comparison)
    (reverse_map_equality W E projected flat (assoc3 W V U E u f e)).

Lemma pullback_chi_source_change_typed Σ Γ W V U E u f g e comparison :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ V star) ->
  derivable Σ (j_tm Γ U star) -> derivable Σ (j_tm Γ E star) ->
  derivable Σ (j_tm Γ u (mapT W V)) -> derivable Σ (j_tm Γ f (mapT V U)) ->
  derivable Σ (j_tm Γ g (mapT V E)) -> derivable Σ (j_tm Γ e (mapT U E)) ->
  derivable Σ (j_tm Γ comparison (eqm V E (thenm V U E f e) g)) ->
  derivable Σ (j_tm Γ (pullback_chi_source_change W V U E u f g e comparison)
    (eqm W E (thenm W V E u g) (thenm W U E (thenm W V U u f) e))).
Proof.
  intros checked Wt Vt Ut Et ut ft gt et comparison_type.
  pose proof (thenm_typed Σ Γ W V U u f Wt Vt Ut ut ft) as atype.
  pose proof (thenm_typed Σ Γ W U E (thenm W V U u f) e Wt Ut Et atype et) as projected.
  pose proof (thenm_typed Σ Γ V U E f e Vt Ut Et ft et) as fa.
  pose proof (thenm_typed Σ Γ W V E u (thenm V U E f e) Wt Vt Et ut fa) as flat_type.
  pose proof (thenm_typed Σ Γ W V E u g Wt Vt Et ut gt) as restricted_type.
  pose proof (wh_typed Σ Γ W V E u _ _ comparison checked Wt Vt Et ut fa gt comparison_type) as whiskered.
  pose proof (assoc3_typed Σ Γ W V U E u f e Wt Vt Ut Et ut ft et) as association.
  pose proof (reverse_map_equality_typed Σ Γ W E _ _ _ Wt Et projected flat_type association) as unassociate.
  unfold pullback_chi_source_change. cbv zeta. now apply unary_map_span_typed.
Qed.

Section Prefix.
Context (v : sign) (s : side) (W V U E h e a b A B l r z Z comparison : tm).
Local Definition aE := thenm V U E a e.
Local Definition bE := thenm V U E b e.
Local Definition ha := thenm W V U h a.
Local Definition hb := thenm W V U h b.
Local Definition raw_a := thenm W U E ha e.
Local Definition raw_b := thenm W U E hb e.
Local Definition on x := thenm W V E h x.
Local Definition post := post_lift_cell v s.
Local Definition pre := pre_lift_cell v s.
Local Definition move := PullbackLiftTotalArrow.move_lift_leg v s W E.
Local Definition projected := post V U E a b z e.
Local Definition moved := PullbackLiftTotalArrow.move_lift_leg v s V E A B aE bE l r Z.
Local Definition first := post W U E ha hb (pre W V U h a b z) e.
Local Definition second := pre W V E h aE bE projected.
Local Definition third := pre W V E h aE bE moved.
Local Definition old := pre W V E h A B Z.
Local Definition left := pullback_chi_source_change W V U E h a A e l.
Local Definition right := pullback_chi_source_change W V U E h b B e r.
Local Definition la := assoc3 W V U E h a e.
Local Definition lb := assoc3 W V U E h b e.
Local Definition wa := wh W V E h aE A l.
Local Definition wb := wh W V E h bE B r.
Local Definition move_assoc := move (on aE) (on bE) raw_a raw_b la lb.
Local Definition move_end := move raw_a raw_b (on A) (on B) left right.
Local Definition moved_old := move (on A) (on B) (on aE) (on bE) wa wb old.
Local Definition step0 := move_end first.
Local Definition step1 := move_end (move_assoc second).
Local Definition step2 := move_end (move_assoc third).
Local Definition step3 := move_end (move_assoc moved_old).
Local Definition e0 :=
  lift_transport_arrow_equation v s W E raw_a raw_b (on A) (on B) left right first (move_assoc second)
    (lift_arrow_whiskering_interchange v s W V U E h a b z e).
Local Definition move_comparison p q k :=
  lift_transport_arrow_equation v s W E raw_a raw_b (on A) (on B) left right (move_assoc p) (move_assoc q)
    (lift_transport_arrow_equation v s W E (on aE) (on bE) raw_a raw_b la lb p q k).
Local Definition e1 := move_comparison second third
  (pre_lift_arrow_equation v s W V E h aE bE projected moved comparison).
Local Definition e2 := move_comparison third moved_old
  (moved_arrow_precomposition v s W V E h A B aE bE l r Z).
Local Definition e3 := directed_endpoint_span_cancellation v s W E raw_a raw_b (on aE) (on bE)
  (on A) (on B) la lb wa wb old.
Local Definition chain := directed_arrow_equality_chain v s W E (on A) (on B).

Definition pullback_chi_prefix_projection_type := eqT (arrv v s W E (on A) (on B)) step0 old.
Definition pullback_chi_prefix_projection :=
  chain step0 step2 old (chain step0 step1 step2 e0 e1) (chain step2 step3 old e2 e3).

Local Lemma whiskering_interchange_shape :
  lift_arrow_whiskering_interchange_type v s W V U E h a b z e =
  eqT (arrv v s W E raw_a raw_b) first (move_assoc second).
Proof.
  rewrite lift_arrow_whiskering_interchange_shape.
  cbv [raw_a raw_b first second move_assoc ha hb aE bE la lb on projected pre post move
    LiftArrowTransformEquations.pre LiftArrowTransformEquations.post LiftArrowTransformEquations.move].
  reflexivity.
Qed.

Local Lemma moved_precomposition_shape :
  moved_arrow_precomposition_type v s W V E h A B aE bE l r Z =
  eqT (arrv v s W E (on aE) (on bE)) third moved_old.
Proof. cbv [moved_arrow_precomposition_type third moved old pre move on moved_old wa wb]. reflexivity. Qed.

Local Lemma cancellation_shape :
  directed_endpoint_span_cancellation_type v s W E raw_a raw_b (on aE) (on bE)
    (on A) (on B) la lb wa wb old = eqT (arrv v s W E (on A) (on B)) step3 old.
Proof.
  cbv [directed_endpoint_span_cancellation_type step3 move_end move_assoc moved_old left right
    pullback_chi_source_change raw_a raw_b ha hb on aE bE la lb wa wb move].
  reflexivity.
Qed.

Theorem pullback_chi_prefix_projection_typed Σ Γ :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ V star) ->
  derivable Σ (j_tm Γ U star) -> derivable Σ (j_tm Γ E star) ->
  derivable Σ (j_tm Γ h (mapT W V)) -> derivable Σ (j_tm Γ e (mapT U E)) ->
  derivable Σ (j_tm Γ a (mapT V U)) -> derivable Σ (j_tm Γ b (mapT V U)) ->
  derivable Σ (j_tm Γ A (mapT V E)) -> derivable Σ (j_tm Γ B (mapT V E)) ->
  derivable Σ (j_tm Γ l (eqm V E aE A)) -> derivable Σ (j_tm Γ r (eqm V E bE B)) ->
  derivable Σ (j_tm Γ z (arrv v s V U a b)) -> derivable Σ (j_tm Γ Z (arrv v s V E A B)) ->
  derivable Σ (j_tm Γ comparison (eqT (arrv v s V E aE bE) projected moved)) ->
  derivable Σ (j_tm Γ pullback_chi_prefix_projection pullback_chi_prefix_projection_type).
Proof.
  intros reg Wt Vt Ut Et ht et atype btype At Bt lt rt zt Zt comp.
  pose proof (thenm_typed _ _ _ _ _ _ _ Vt Ut Et atype et) as aEt.
  pose proof (thenm_typed _ _ _ _ _ _ _ Vt Ut Et btype et) as bEt.
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Vt Ut ht atype) as hat.
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Vt Ut ht btype) as hbt.
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Ut Et hat et) as raw_at.
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Ut Et hbt et) as raw_bt.
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Vt Et ht At) as hAt.
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Vt Et ht Bt) as hBt.
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Vt Et ht aEt) as haEt.
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Vt Et ht bEt) as hbEt.
  pose proof (assoc3_typed _ _ _ _ _ _ _ _ _ Wt Vt Ut Et ht atype et) as lat.
  pose proof (assoc3_typed _ _ _ _ _ _ _ _ _ Wt Vt Ut Et ht btype et) as lbt.
  pose proof (wh_typed _ _ _ _ _ _ _ _ _ reg Wt Vt Et ht aEt At lt) as wat.
  pose proof (wh_typed _ _ _ _ _ _ _ _ _ reg Wt Vt Et ht bEt Bt rt) as wbt.
  pose proof (pullback_chi_source_change_typed Σ Γ W V U E h a A e l reg Wt Vt Ut Et ht atype At et lt) as leftt.
  pose proof (pullback_chi_source_change_typed Σ Γ W V U E h b B e r reg Wt Vt Ut Et ht btype Bt et rt) as rightt.
  pose proof (lift_arrow_whiskering_interchange_typed Σ Γ v s W V U E h a b z e Wt Vt Ut Et ht atype btype zt et)
    as interchange.
  rewrite whiskering_interchange_shape in interchange.
  pose proof (lift_transport_arrow_equation_typed Σ Γ v s W E raw_a raw_b (on A) (on B) left right
    first (move_assoc second) _ reg Wt Et raw_at raw_bt hAt hBt leftt rightt interchange) as e0t.
  pose proof (post_lift_cell_typed Σ Γ v s V U E a b z e reg Vt Ut Et atype btype zt et) as projectedt.
  pose proof (PullbackLiftTotalArrow.move_lift_leg_typed Σ Γ v s V E A B aE bE l r Z Vt Et At Bt aEt bEt lt rt Zt)
    as movedt.
  assert (carry : forall p q k,
    derivable Σ (j_tm Γ k (eqT (arrv v s W E (on aE) (on bE)) p q)) ->
    derivable Σ (j_tm Γ (move_comparison p q k) (eqT (arrv v s W E (on A) (on B))
      (move_end (move_assoc p)) (move_end (move_assoc q))))).
  { intros p q k kt.
    pose proof (lift_transport_arrow_equation_typed Σ Γ v s W E (on aE) (on bE) raw_a raw_b la lb p q k
      reg Wt Et haEt hbEt raw_at raw_bt lat lbt kt) as inside.
    exact (lift_transport_arrow_equation_typed Σ Γ v s W E raw_a raw_b (on A) (on B) left right
      (move_assoc p) (move_assoc q) _ reg Wt Et raw_at raw_bt hAt hBt leftt rightt inside). }
  pose proof (pre_lift_arrow_equation_typed Σ Γ v s W V E h aE bE projected moved comparison Wt Vt Et ht
    aEt bEt projectedt movedt comp) as eq_pre.
  pose proof (moved_arrow_precomposition_typed Σ Γ v s W V E h A B aE bE l r Z
    Wt Vt Et ht At Bt aEt bEt lt rt Zt) as eq_move.
  rewrite moved_precomposition_shape in eq_move.
  pose proof (pre_lift_cell_typed Σ Γ v s W V E h A B Z reg Wt Vt Et ht At Bt Zt) as oldt.
  pose proof (directed_endpoint_span_cancellation_typed Σ Γ v s W E raw_a raw_b (on aE) (on bE)
    (on A) (on B) la lb wa wb old Wt Et raw_at raw_bt haEt hbEt hAt hBt lat lbt wat wbt oldt) as e3t.
  rewrite cancellation_shape in e3t.
  pose proof (RestrictedLiftProjection.chain_typed_from_equations v s W Σ Γ E (on A) (on B)
    step0 step1 step2 _ _ reg Wt Et hAt hBt e0t (carry second third _ eq_pre)) as left_chain.
  pose proof (RestrictedLiftProjection.chain_typed_from_equations v s W Σ Γ E (on A) (on B)
    step2 step3 old _ _ reg Wt Et hAt hBt (carry third moved_old _ eq_move) e3t) as right_chain.
  exact (RestrictedLiftProjection.chain_typed_from_equations v s W Σ Γ E (on A) (on B)
    step0 step2 old _ _ reg Wt Et hAt hBt left_chain right_chain).
Qed.
End Prefix.
