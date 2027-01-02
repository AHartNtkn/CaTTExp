(* Calibrate forward and backward transport of a directed mover comparison. *)
From Stdlib Require Import List Lia.
From CaTTExp.Kernel Require Import Judgments Scope.
From CaTTExp.Facts Require Import ContractionReflexivityTyping DirectedIdentityMover
  DependentCellPairContext DirectedIdentityMoverReflection DirectedMoverCoherence DirectedMoverSyntax EqualityPointElimination EqualityPathTransport
  EqualityPointTransportReturn Presupposition RenamingInduction RenamingSound RenamingSyntax ResultTypeFormation
  SimultaneousWhiskDiskTyping SubstitutionJudgment TypedRenaming TypingScope.
Import ListNotations.

Definition backward_moved_comparison g i depth s x u v p q :=
  let F := directed_mover g depth in
  let A := (mover_source F)[^s] in let B := (mover_target F)[^s] in
  equality_point_transport false i A u v p (DirectedIdentityMoverReflection.moved_output g F s B x) q.

Theorem backward_moved_comparison_typed Sigma Gamma g i depth s x u v p q :
  definitions_ok Sigma -> g <= 1 ->
  let F := directed_mover g depth in
  let A := (mover_source F)[^s] in let B := (mover_target F)[^s] in
  derivable Sigma (j_sub Gamma s (mover_context F)) ->
  derivable Sigma (j_ty Gamma A) -> derivable Sigma (j_ty Gamma B) ->
  side_holds (s_gap Eq i A) -> side_holds (s_gap Eq g B) ->
  derivable Sigma (j_tm Gamma u A) -> derivable Sigma (j_tm Gamma v A) ->
  derivable Sigma (j_tm Gamma x B) ->
  derivable Sigma (j_tm Gamma p (cell Eq i A v u)) ->
  derivable Sigma (j_tm Gamma q (cell Eq g B (DirectedIdentityMover.mover_apply g depth s u) x)) ->
  derivable Sigma (j_tm Gamma (backward_moved_comparison g i depth s x u v p q)
    (cell Eq g B (DirectedIdentityMover.mover_apply g depth s v) x)).
Proof.
  intros checked gap F A B args At Bt agap bgap ut vt xt pt qt.
  pose proof (DirectedIdentityMoverReflection.directed_mover_comparison_family_formed Sigma Gamma g depth s x
    checked gap args At Bt bgap xt) as family.
  unfold backward_moved_comparison. fold F A B.
  unfold DirectedIdentityMover.mover_apply in qt |- *. fold F in qt |- *.
  rewrite <- DirectedIdentityMoverReflection.moved_output_instance.
  eapply (equality_point_transport_typed _ _ false); try eassumption.
  - now apply DirectedIdentityMoverReflection.mover_gap_derivable.
  - eapply derive; [apply r_side|constructor]. discriminate.
  - now rewrite DirectedIdentityMoverReflection.moved_output_instance.
Qed.

Definition moved_comparison_calibration g i depth s x u v p q :=
  let F := directed_mover g depth in
  let A := (mover_source F)[^s] in let B := (mover_target F)[^s] in
  equality_point_transport_return false i A (DirectedIdentityMoverReflection.moved_output g F s B x) u q v p.

Theorem moved_comparison_calibration_typed Sigma Gamma g i depth s x u v p q :
  definitions_ok Sigma -> g <= 1 ->
  let F := directed_mover g depth in
  let A := (mover_source F)[^s] in let B := (mover_target F)[^s] in
  derivable Sigma (j_sub Gamma s (mover_context F)) ->
  derivable Sigma (j_ty Gamma A) -> derivable Sigma (j_ty Gamma B) ->
  side_holds (s_gap Eq i A) -> side_holds (s_gap Eq g B) ->
  derivable Sigma (j_tm Gamma u A) -> derivable Sigma (j_tm Gamma v A) ->
  derivable Sigma (j_tm Gamma x B) ->
  derivable Sigma (j_tm Gamma p (cell Eq i A v u)) ->
  let Q := cell Eq g B (DirectedIdentityMover.mover_apply g depth s u) x in
  derivable Sigma (j_tm Gamma q Q) ->
  derivable Sigma (j_tm Gamma (moved_comparison_calibration g i depth s x u v p q)
    (eqT Q (equality_point_transport true i A v u p (DirectedIdentityMoverReflection.moved_output g F s B x)
      (backward_moved_comparison g i depth s x u v p q)) q)).
Proof.
  intros checked gap F A B args At Bt agap bgap ut vt xt pt Q qt.
  pose proof (DirectedIdentityMoverReflection.directed_mover_comparison_family_formed Sigma Gamma g depth s x
    checked gap args At Bt bgap xt) as family.
  assert (agap_t : derivable Sigma (j_side (s_gap Eq i A)))
    by now apply DirectedIdentityMoverReflection.mover_gap_derivable.
  set (C := DirectedIdentityMoverReflection.moved_output g F s B x).
  assert (cell_guard : C <> star) by discriminate.
  assert (center : derivable Sigma (j_tm Gamma q (C[^ [u]]))).
  { unfold C. rewrite DirectedIdentityMoverReflection.moved_output_instance. exact qt. }
  pose proof (equality_point_transport_return_typed false i A C u q Sigma Gamma v p
    checked At ut agap_t family cell_guard center vt pt) as calibrated.
  unfold EqualityPointTransportReturn.returning, EqualityPointTransportReturn.going in calibrated.
  cbn [negb] in calibrated.
  unfold EqualityPointTransportReturn.B,C in calibrated. rewrite DirectedIdentityMoverReflection.moved_output_instance in calibrated.
  exact calibrated.
Qed.

Definition reflect_directed_mover g d s x y u v path px py :=
  let F := directed_mover g d in
  let A := (mover_source F)[^s] in let B := (mover_target F)[^s] in
  let my := DirectedIdentityMover.mover_apply g d s v in
  let q := DirectedIdentityMoverReflection.moved_comparison_at g F s A B x u v path px in
  DirectedIdentityMoverReflection.replace_equality_start g B my x y q py.

Theorem reflect_directed_mover_typed Sigma Gamma g d s x y u v path px py :
  definitions_ok Sigma -> g <= 1 ->
  let F := directed_mover g d in
  let A := (mover_source F)[^s] in let B := (mover_target F)[^s] in
  derivable Sigma (j_sub Gamma s (mover_context F)) ->
  side_holds (s_gap Eq g A) -> side_holds (s_gap Eq g B) ->
  derivable Sigma (j_tm Gamma u A) -> derivable Sigma (j_tm Gamma v A) ->
  derivable Sigma (j_tm Gamma x B) -> derivable Sigma (j_tm Gamma y B) ->
  derivable Sigma (j_tm Gamma path (cell Eq g A u v)) ->
  derivable Sigma (j_tm Gamma px (cell Eq g B (DirectedIdentityMover.mover_apply g d s u) x)) ->
  derivable Sigma (j_tm Gamma py (cell Eq g B (DirectedIdentityMover.mover_apply g d s v) y)) ->
  derivable Sigma (j_tm Gamma (reflect_directed_mover g d s x y u v path px py) (cell Eq g B x y)).
Proof.
  intros checked gap F A B args agap bgap ut vt xt yt pt pxt pyt.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked ut)) as At.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked xt)) as Bt.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked pyt)) as equality.
  destruct (typed_cell_endpoints _ _ _ _ _ _ _ equality) as [moved_y _].
  pose proof (moved_comparison_at_typed Sigma Gamma g d s x u v path px
    checked gap args At Bt agap bgap ut vt xt pt pxt) as q.
  unfold reflect_directed_mover. fold F A B.
  exact (replace_equality_start_typed Sigma Gamma g B _ x y _ py checked bgap Bt moved_y xt yt q pyt).
Qed.

Definition calibrated_moved_bridge g i d s x u v p q r beta :=
  let F := directed_mover g d in
  let A := (mover_source F)[^s] in let B := (mover_target F)[^s] in
  let C := DirectedIdentityMoverReflection.moved_output g F s B x in
  let L := cell Eq g B (DirectedIdentityMover.mover_apply g d s u) x in
  let a := equality_point_transport true i A v u p (DirectedIdentityMoverReflection.moved_output g F s B x) r in
  let b := equality_point_transport true i A v u p (DirectedIdentityMoverReflection.moved_output g F s B x)
    (backward_moved_comparison g i d s x u v p q) in
  equality_path_rebase true g L a b q
    (equality_point_transport_congruence true i A C v u p r
      (backward_moved_comparison g i d s x u v p q) beta)
    (moved_comparison_calibration g i d s x u v p q).

Theorem calibrated_moved_bridge_typed Sigma Gamma g i d s x u v p q r beta :
  definitions_ok Sigma -> g <= 1 ->
  let F := directed_mover g d in
  let A := (mover_source F)[^s] in let B := (mover_target F)[^s] in
  derivable Sigma (j_sub Gamma s (mover_context F)) ->
  side_holds (s_gap Eq i A) -> side_holds (s_gap Eq g B) ->
  derivable Sigma (j_tm Gamma u A) -> derivable Sigma (j_tm Gamma v A) ->
  derivable Sigma (j_tm Gamma x B) ->
  derivable Sigma (j_tm Gamma p (cell Eq i A v u)) ->
  let L := cell Eq g B (DirectedIdentityMover.mover_apply g d s u) x in
  let R := cell Eq g B (DirectedIdentityMover.mover_apply g d s v) x in
  derivable Sigma (j_tm Gamma q L) ->
  derivable Sigma (j_tm Gamma r R) ->
  derivable Sigma (j_tm Gamma beta (eqT R r (backward_moved_comparison g i d s x u v p q))) ->
  derivable Sigma (j_tm Gamma (calibrated_moved_bridge g i d s x u v p q r beta)
    (cell Eq g L (equality_point_transport true i A v u p (DirectedIdentityMoverReflection.moved_output g F s B x) r) q)).
Proof.
  intros checked gap F A B args agap bgap ut vt xt pt L R qt rt bt.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked ut)) as At.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked xt)) as Bt.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked qt)) as Lt.
  pose proof (DirectedIdentityMoverReflection.directed_mover_comparison_family_formed Sigma Gamma g d s x
    checked gap args At Bt bgap xt) as family.
  pose proof (backward_moved_comparison_typed Sigma Gamma g i d s x u v p q
    checked gap args At Bt agap bgap ut vt xt pt qt) as back.
  pose proof (moved_comparison_calibration_typed Sigma Gamma g i d s x u v p q
    checked gap args At Bt agap bgap ut vt xt pt qt) as calibration.
  cbv zeta in calibration.
  fold F A B L in calibration.
  set (C := DirectedIdentityMoverReflection.moved_output g F s B x).
  assert (vl : C[^ [v]] = R).
  { unfold C,R,DirectedIdentityMover.mover_apply. fold F. apply DirectedIdentityMoverReflection.moved_output_instance. }
  assert (ul : C[^ [u]] = L).
  { unfold C,L,DirectedIdentityMover.mover_apply. fold F. apply DirectedIdentityMoverReflection.moved_output_instance. }
  assert (cell_guard : C <> star) by discriminate.
  pose proof (DirectedIdentityMoverReflection.mover_gap_derivable Sigma A i agap) as gAt.
  fold F A B R in back.
  rewrite <- vl in rt,bt,back.
  pose proof (equality_point_transport_congruence_typed true i A C v u p Sigma Gamma r
    (backward_moved_comparison g i d s x u v p q) beta
    checked At vt ut gAt pt family cell_guard rt back bt) as congruence.
  unfold EqualityPointTransportReturn.to_type, EqualityPointTransportReturn.op in congruence.
  rewrite ul in congruence.
  fold (equality_point_transport true i A v u p (DirectedIdentityMoverReflection.moved_output g F s B x) r) in congruence.
  fold (equality_point_transport true i A v u p (DirectedIdentityMoverReflection.moved_output g F s B x)
    (backward_moved_comparison g i d s x u v p q)) in congruence.
  set (a := equality_point_transport true i A v u p (DirectedIdentityMoverReflection.moved_output g F s B x) r).
  set (b := equality_point_transport true i A v u p (DirectedIdentityMoverReflection.moved_output g F s B x)
    (backward_moved_comparison g i d s x u v p q)).
  fold a b in congruence,calibration.
  assert (same_gap : gap_of (last_gap (view L)) = g).
  { unfold L,last_gap. cbn [view faces].
    now destruct (faces (view B)). }
  assert (shape : forall v w, eqT L v w = cell Eq g L v w).
  { intros v0 w. destruct (DependentCellPairContext.equality_kind_at_last_gap _ _ _ v0 w Lt)
      as [_ shape]. cbv zeta in shape. now rewrite same_gap in shape. }
  rewrite shape in congruence,calibration.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked congruence)) as endpoints.
  destruct (typed_cell_endpoints _ _ _ _ _ _ _ endpoints) as [atyp btyp].
  assert (lgap : derivable Sigma (j_side (s_gap Eq g L))).
  { eapply derive; [apply r_side|constructor]. unfold L. cbn [side_holds]. split; [discriminate|reflexivity]. }
  unfold calibrated_moved_bridge. fold F A B C L a b.
  apply equality_path_rebase_typed; assumption.
Qed.
