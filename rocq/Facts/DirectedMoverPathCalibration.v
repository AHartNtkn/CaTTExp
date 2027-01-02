(* Extend a calibrated mover path across an additional bridge coordinate. *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Judgments Scope.
From CaTTExp.Facts Require Import EqualityPathTransport FiniteSubstitution ConeSubstitution DirectedMoverCoherence PlacesAmbientSyntax SourceSubstitution SubstitutionJudgment TypingScope EqualityPointElimination ContractionReflexivityTyping CompleteSubstitution RenamingSyntax SignatureContextSubstitution DependentCellPairContext DirectedIdentityMover
  DirectedIdentityMoverReflection DirectedMoverSyntax DirectedMoverTransportCalibration
  EqualitySubstitutionPath RenamingInduction ResultTypeFormation SubstitutionInduction.
Import ListNotations.

Local Lemma comparison_gap g A a b :
  gap_of (last_gap (view (cell Eq g A a b))) = g.
Proof. unfold last_gap. cbn [view faces]. now destruct (faces (view A)). Qed.

Local Lemma substituted_comparison_gap Sigma Theta Gamma C g :
  definitions_ok Sigma -> derivable Sigma (j_ty Theta C) ->
  (exists A a b, C = cell Eq g A a b) ->
  forall r, typed_substitution_action Sigma Theta Gamma r ->
    derivable Sigma (j_side (s_gap Eq g (sub_ty r C))) /\
    forall v w, eqT (sub_ty r C) v w = cell Eq g (sub_ty r C) v w.
Proof.
  intros checked Ct (A & a & b & ->) r args.
  pose proof (CompleteSubstitution.derivable_substitution_aligned Sigma checked _ Ct Theta Gamma
    [] r eq_refl args) as formed.
  change (derivable Sigma (j_ty Gamma (sub_ty (up_sub 0 r) (cell Eq g A a b)))) in formed.
  rewrite (RenamingSyntax.sub_ty_ext _ _ _ (SignatureContextSubstitution.up_sub_zero r)) in formed.
  set (T := cell Eq g (sub_ty r A) (sub r a) (sub r b)).
  change (derivable Sigma (j_ty Gamma T)) in formed.
  assert (tg : gap_of (last_gap (view T)) = g) by apply comparison_gap.
  split.
  - eapply derive; [apply r_side|constructor].
    destruct (DependentCellPairContext.equality_kind_at_last_gap _ _ _ (var 0) (var 0) formed) as [ok _].
    cbv zeta in ok. now rewrite tg in ok.
  - intros v w.
    destruct (DependentCellPairContext.equality_kind_at_last_gap _ _ _ v w formed) as [_ shape].
    cbv zeta in shape. now rewrite tg in shape.
Qed.

Definition directed_mover_path_bridge g i d s x u v p r :=
  let F := directed_mover g d in
  equality_point_transport true i ((mover_source F)[^s]) v u p
    (DirectedIdentityMoverReflection.moved_output g F s ((mover_target F)[^s]) x) r.

Theorem directed_mover_path_bridge_typed Sigma Gamma g i d s x u v p r :
  definitions_ok Sigma -> g <= 1 ->
  let F := directed_mover g d in let A := (mover_source F)[^s] in let B := (mover_target F)[^s] in
  derivable Sigma (j_sub Gamma s (mover_context F)) ->
  side_holds (s_gap Eq i A) -> side_holds (s_gap Eq g B) ->
  derivable Sigma (j_tm Gamma u A) -> derivable Sigma (j_tm Gamma v A) ->
  derivable Sigma (j_tm Gamma x B) -> derivable Sigma (j_tm Gamma p (cell Eq i A v u)) ->
  derivable Sigma (j_tm Gamma r (cell Eq g B (DirectedIdentityMover.mover_apply g d s v) x)) ->
  derivable Sigma (j_tm Gamma (directed_mover_path_bridge g i d s x u v p r)
    (cell Eq g B (DirectedIdentityMover.mover_apply g d s u) x)).
Proof.
  intros checked gap F A B args agap bgap ut vt xt pt rt.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked ut)) as At.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked xt)) as Bt.
  pose proof (DirectedIdentityMoverReflection.directed_mover_comparison_family_formed Sigma Gamma g d s x
    checked gap args At Bt bgap xt) as family.
  unfold directed_mover_path_bridge. fold F A B.
  unfold DirectedIdentityMover.mover_apply. fold F.
  rewrite <- DirectedIdentityMoverReflection.moved_output_instance.
  eapply (equality_point_transport_typed _ _ true); try eassumption.
  - now apply DirectedIdentityMoverReflection.mover_gap_derivable.
  - eapply derive; [apply r_side|constructor]. discriminate.
  - now rewrite DirectedIdentityMoverReflection.moved_output_instance.
Qed.

Definition directed_mover_path_coordinate g i d s x u v p r (C : ty)
  h route cp beta :=
  let transported := equality_substitution_transport route C cp in
  let bridge := directed_mover_path_bridge g i d s x u v p r in
  equality_substitution_path_extend false route g C h cp bridge
    (calibrated_moved_bridge g i d s x u v p transported r beta).

Theorem directed_mover_path_coordinate_typed Sigma Theta Gamma g i d s x u v p r C f h route cp beta :
  definitions_ok Sigma -> g <= 1 ->
  let F := directed_mover g d in let A := (mover_source F)[^s] in let B := (mover_target F)[^s] in
  derivable Sigma (j_sub Gamma s (mover_context F)) ->
  side_holds (s_gap Eq i A) -> side_holds (s_gap Eq g B) ->
  derivable Sigma (j_tm Gamma u A) -> derivable Sigma (j_tm Gamma v A) ->
  derivable Sigma (j_tm Gamma x B) -> derivable Sigma (j_tm Gamma p (cell Eq i A v u)) ->
  equality_substitution_path_typed Sigma Theta Gamma f route h ->
  typed_substitution_action Sigma Theta Gamma h ->
  derivable Sigma (j_ty Theta C) -> (exists X a b, C = cell Eq g X a b) ->
  derivable Sigma (j_tm Gamma cp (sub_ty f C)) ->
  sub_ty h C = cell Eq g B (DirectedIdentityMover.mover_apply g d s u) x ->
  let R := cell Eq g B (DirectedIdentityMover.mover_apply g d s v) x in
  derivable Sigma (j_tm Gamma r R) ->
  derivable Sigma (j_tm Gamma beta (eqT R r (backward_moved_comparison g i d s x u v p
    (equality_substitution_transport route C cp)))) ->
  equality_substitution_path_typed Sigma (C::Theta) Gamma (prepend_coordinate cp f)
    (directed_mover_path_coordinate g i d s x u v p r C h route cp beta)
    (prepend_coordinate (directed_mover_path_bridge g i d s x u v p r) h).
Proof.
  intros checked gap F A B args agap bgap ut vt xt pt path h_action Ct comparison cpt end_shape R rt bt.
  assert (cells : C <> star) by (destruct comparison as (? & ? & ? & ->); discriminate).
  set (q := equality_substitution_transport route C cp).
  pose proof (equality_substitution_transport_typed Sigma Theta Gamma f route h C cp
    checked path Ct cells cpt) as qt.
  fold q in qt. rewrite end_shape in qt.
  pose proof (directed_mover_path_bridge_typed Sigma Gamma g i d s x u v p r
    checked gap args agap bgap ut vt xt pt rt) as bridge.
  pose proof (calibrated_moved_bridge_typed Sigma Gamma g i d s x u v p q r beta
    checked gap args agap bgap ut vt xt pt qt rt bt) as close.
  unfold directed_mover_path_coordinate. fold q.
  eapply equality_substitution_path_extend_typed; try eassumption.
  - exact (substituted_comparison_gap Sigma Theta Gamma C g checked Ct comparison).
  - rewrite end_shape. exact bridge.
  - rewrite end_shape. exact close.
Qed.

Local Lemma moved_output_substitution r g F s B x :
  sub_ty (up_sub 1 r) (DirectedIdentityMoverReflection.moved_output g F s B x) =
  DirectedIdentityMoverReflection.moved_output g F (map (sub r) s) (sub_ty r B) (sub r x).
Proof.
  unfold DirectedIdentityMoverReflection.moved_output,wks.
  change (cell Eq g (sub_ty (up_sub 1 r) (wk_ty 1 B))
    (coh (mover_source F :: mover_context F) (wk_ty 1 (mover_target F))
      (var 0 :: map (sub (up_sub 1 r)) (map (wk 1) s)))
    (sub (up_sub 1 r) (wk 1 x)) =
    cell Eq g (wk_ty 1 (sub_ty r B))
    (coh (mover_source F :: mover_context F) (wk_ty 1 (mover_target F))
      (var 0 :: map (wk 1) (map (sub r) s))) (wk 1 (sub r x))).
  rewrite subst_wk_ty, !map_map, sub_wk_ambient.
  f_equal. f_equal. f_equal. apply map_ext. intro t. apply sub_wk_ambient.
Qed.

Local Lemma mover_type_substitution r s A :
  scoped_ty (length s) A -> sub_ty r (A[^s]) = A[^map (sub r) s].
Proof.
  intro scope. rewrite ConeSubstitution.subst_instantiated_type.
  assert (fixed : sub_ty (up_sub (length s) r) A = A).
  { transitivity (sub_ty var A); [|apply sub_ty_identity; intro i; reflexivity].
    apply sub_ty_agree with (n:=length s); [exact scope|].
    exact (PlacesAmbientSyntax.up_sub_keeps (length s) r). }
  now rewrite fixed.
Qed.

Lemma directed_mover_path_bridge_substitution Sigma Gamma r g i d s x u v p t :
  definitions_ok Sigma -> g <= 1 ->
  derivable Sigma (j_sub Gamma s (mover_context (directed_mover g d))) ->
  sub r (directed_mover_path_bridge g i d s x u v p t) =
  directed_mover_path_bridge g i d (map (sub r) s) (sub r x) (sub r u) (sub r v) (sub r p) (sub r t).
Proof.
  intros checked gap args.
  destruct (DirectedMoverCoherence.directed_mover_formed Sigma g d checked gap) as [src tgt].
  pose proof (Logic.proj2 (TypingScope.checked_type_scope Sigma checked _ _ src)) as src_scope.
  pose proof (Logic.proj2 (TypingScope.checked_type_scope Sigma checked _ _ tgt)) as tgt_scope.
  apply substitution_iff in args as [_ args].
  pose proof (arguments_length _ _ _ _ args) as width. rewrite <- width in src_scope,tgt_scope.
  unfold directed_mover_path_bridge.
  rewrite equality_point_transport_substitution,moved_output_substitution.
  now rewrite !mover_type_substitution.
Qed.
