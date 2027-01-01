(* Express transport of the top right-cone equation along its total-coordinate path. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CoherenceSound ConeSubstitution PasteSubstitution PullbackConeBaseNaturality CompleteSubstitution LaxCommaProjectionTransport LiftArrowTransformEquations ContractionReflexivityTyping NamedTermSubstitution
  DirectedArrowEquality DirectedEndpointTransportLaws FibrationUnaryWhiskering Presupposition
  ProductProjectionTyping PullbackConeCenterComputation PullbackEndpointProjectionPasting
  PullbackLiftTotalArrow ResultTypeFormation RunSound SphereBridgeTyping SubstitutionJudgment TermFormation
  UnaryArrowTransport UnaryMapEquations.
From CaTTExp.Derived Require Import ChiRestrictionEquation ChiRightConeRebase ChiRightEquationTransport
  ChiRightTotalRebase ChiRightTotalRebaseUnit ChiRestrictionTermSubstitution.
Import ListNotations.
Local Abbreviation v := var.
Local Abbreviation move := PullbackLiftTotalArrow.move_lift_leg.
Local Abbreviation post := PullbackEndpointProjectionPasting.post_path.
Local Abbreviation inv := reverse_map_equality.

Section Unit.
Context (variance : sign) (side : side) (W E a b z : tm).
Local Definition path a := reflT (mapT W E) a.
Local Definition moved_prefix_same_type := moved_prefix_equality variance side W E a b a b (path a) (path b) z z.
End Unit.
Local Definition prefix_parameters variance side :=
  [star;star;mapT (v 0) (v 1);mapT (v 0) (v 1);arrv variance side (v 0) (v 1) (v 2) (v 3)].
Local Definition prefix_template variance side := lower_ty 5
  (moved_prefix_same_type variance side (v 0) (v 1) (v 2) (v 3) (v 4)).
Local Lemma prefix_coherent variance side :
  side_holds (s_coherent (tel_ctx (prefix_parameters variance side)) (prefix_template variance side)).
Proof. apply (coherent_b_sound 60). destruct variance, side; vm_compute; reflexivity. Qed.
Local Lemma prefix_formed variance side :
  derivable [] (j_ty (tel_ctx (prefix_parameters variance side)) (prefix_template variance side)).
Proof.
  apply (run_sound [] 50 []).
  - eapply derive; [apply r_empty|constructor].
  - destruct variance, side; vm_compute; reflexivity.
Qed.
Local Definition moved_prefix_same variance side W E a b z :=
  coh (tel_ctx (prefix_parameters variance side)) (prefix_template variance side) [z;b;a;E;W].
Local Lemma moved_prefix_same_typed Sigma Gamma variance side W E a b z :
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma E star) ->
  derivable Sigma (j_tm Gamma a (mapT W E)) -> derivable Sigma (j_tm Gamma b (mapT W E)) ->
  derivable Sigma (j_tm Gamma z (arrv variance side W E a b)) ->
  derivable Sigma (j_tm Gamma (moved_prefix_same variance side W E a b z)
    (moved_prefix_same_type variance side W E a b z)).
Proof.
  intros W_type E_type a_type b_type z_type.
  set (args := [z;b;a;E;W]).
  replace (moved_prefix_same_type variance side W E a b z) with ((prefix_template variance side)[^args])
    by (unfold prefix_template, args; now destruct variance, side).
  unfold moved_prefix_same. fold args.
  pose proof (derivable_registry_extension [] Sigma _ (prefix_formed variance side)) as formed.
  apply reflexivity_apply_coherence; [exact formed|apply prefix_coherent|].
  apply substitution_iff. split; [exact (type_context _ _ _ formed)|].
  unfold args, prefix_parameters. destruct variance, side;
    repeat (apply arguments_ext_iff; split; [|assumption]);
    apply arguments_empty_iff; exact (term_context _ _ _ _ W_type).
Qed.

Section Transport.
Context (variance : sign) (side : side) (W E X p a b z B q prefix m k r : tm).
Local Definition on f := thenm W E X f p.
Local Definition pA := reflT (mapT W E) a.
Local Definition pB := reflT (mapT W E) b.
Local Definition pZ := inv W E z B q.
Local Definition k_source := post W E X p b b pB.
Local Definition k_target := post W E X p B z pZ.
Local Definition k_identity := reflT (mapT W X) (on b).
Local Definition prefix_base := post_lift_cell variance side W E X a b prefix p.
Local Definition k_moved_with_post := move variance side W X (on b) (on z) (on b) (on B)
  k_source k_target k.
Local Definition m_moved := right_total_first_moved variance side W E a z B q m.
Local Definition k_moved := right_total_second_moved variance side W E X p b z B q k.
Local Definition k_comparison :=
  directed_endpoint_transport_congruence variance side W X (on b) (on z) (on b) (on B)
    k_source k_target k_identity k_target k k
    (PullbackConeCenterComputation.post_refl W E X p b)
    (reflT (eqm W X (on B) (on z)) k_target)
    (reflT (arrv variance side W X (on b) (on z)) k).
Local Definition moved_equation :=
  move_cone_equation variance side W E X p a b z a b B pA pB pZ prefix prefix
    (moved_prefix_same variance side W E a b prefix) m k r.
Definition right_total_equation_explicit :=
  rebase_right_cone_equation variance side W E X p a b B prefix_base
    m_moved m_moved k_moved_with_post k_moved moved_equation
    (reflT (arrv variance side W E a B) m_moved) k_comparison.
End Transport.

Section Reflexive.
Context (variance : sign) (side : side) (W E X p a b z prefix m k r : tm).
Local Definition I := reflT (mapT W E) z.
Local Definition M := right_total_first_moved variance side W E a z z I m.
Local Definition K := right_total_second_moved variance side W E X p b z z I k.
Local Definition pref := post_lift_cell variance side W E X a b prefix p.
Local Definition reflexive_equation :=
  rebase_right_cone_equation variance side W E X p a b z pref m M k K r
    (right_total_first_unit variance side W E a z m) (right_total_second_unit variance side W E X p b z k).
Definition explicit_total_reflexive_comparison_type :=
  eqT (right_cone_equation variance side W E X p a b z pref M K)
    reflexive_equation (right_total_equation_explicit variance side W E X p a b z z I prefix m k r).
End Reflexive.

Local Definition rebase_parameters variance side :=
  [star;star;star;mapT (v 1) (v 2);mapT (v 0) (v 1);mapT (v 0) (v 1);mapT (v 0) (v 1);
   arrv variance side (v 0) (v 2) (thenm (v 0) (v 1) (v 2) (v 4) (v 3)) (thenm (v 0) (v 1) (v 2) (v 5) (v 3));
   arrv variance side (v 0) (v 1) (v 4) (v 6);arrv variance side (v 0) (v 1) (v 4) (v 6);
   arrv variance side (v 0) (v 2) (thenm (v 0) (v 1) (v 2) (v 5) (v 3)) (thenm (v 0) (v 1) (v 2) (v 6) (v 3));
   arrv variance side (v 0) (v 2) (thenm (v 0) (v 1) (v 2) (v 5) (v 3)) (thenm (v 0) (v 1) (v 2) (v 6) (v 3));
   right_cone_equation variance side (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) (v 10);
   eqT (arrv variance side (v 0) (v 1) (v 4) (v 6)) (v 8) (v 9);
   eqT (arrv variance side (v 0) (v 2) (thenm (v 0) (v 1) (v 2) (v 5) (v 3)) (thenm (v 0) (v 1) (v 2) (v 6) (v 3)))
     (v 10) (v 11)].
Local Definition rebase_template variance side := lower_ty 15
  (right_cone_equation variance side (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 9) (v 11)).
Local Definition rebase_term variance side :=
  rebase_right_cone_equation variance side (v 14) (v 13) (v 12) (v 11) (v 10) (v 9) (v 8)
    (v 7) (v 6) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0).
Local Lemma rebase_context variance side : derivable [] (j_ctx (tel_ctx (rebase_parameters variance side))).
Proof.
  apply (run_sound [] 65 []).
  - eapply derive; [apply r_empty|constructor].
  - destruct variance, side; vm_compute; reflexivity.
Qed.
Local Lemma rebase_formed variance side :
  derivable [] (j_tm (tel_ctx (rebase_parameters variance side)) (rebase_term variance side) (rebase_template variance side)).
Proof.
  apply (run_sound [] 65 _ _ (rebase_context variance side)).
  destruct variance, side; vm_compute; reflexivity.
Qed.

Local Lemma rebase_equation_typed Sigma Gamma variance side W E X p a b z prefix m m' k k' r mp kp :
  let on x := thenm W E X x p in
  let M := arrv variance side W E a z in let K := arrv variance side W X (on b) (on z) in
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma E star) ->
  derivable Sigma (j_tm Gamma X star) -> derivable Sigma (j_tm Gamma p (mapT E X)) ->
  derivable Sigma (j_tm Gamma a (mapT W E)) -> derivable Sigma (j_tm Gamma b (mapT W E)) ->
  derivable Sigma (j_tm Gamma z (mapT W E)) ->
  derivable Sigma (j_tm Gamma prefix (arrv variance side W X (on a) (on b))) ->
  derivable Sigma (j_tm Gamma m M) -> derivable Sigma (j_tm Gamma m' M) ->
  derivable Sigma (j_tm Gamma k K) -> derivable Sigma (j_tm Gamma k' K) ->
  derivable Sigma (j_tm Gamma r (right_cone_equation variance side W E X p a b z prefix m k)) ->
  derivable Sigma (j_tm Gamma mp (eqT M m m')) -> derivable Sigma (j_tm Gamma kp (eqT K k k')) ->
  derivable Sigma (j_tm Gamma (rebase_right_cone_equation variance side W E X p a b z prefix m m' k k' r mp kp)
    (right_cone_equation variance side W E X p a b z prefix m' k')).
Proof.
  intros on M K registry W_type E_type X_type p_type a_type b_type z_type prefix_type
    m_type m'_type k_type k'_type r_type mp_type kp_type.
  set (args := [kp;mp;r;k';k;m';m;prefix;z;b;a;p;X;E;W]).
  assert (input : derivable Sigma (j_sub Gamma args (tel_ctx (rebase_parameters variance side)))).
  { apply substitution_iff. split; [exact (derivable_registry_extension [] Sigma _ (rebase_context variance side))|].
    unfold args, rebase_parameters.
    destruct variance, side;
      repeat (apply arguments_ext_iff; split; [|assumption]);
      apply arguments_empty_iff; exact (term_context _ _ _ _ W_type). }
  pose proof (substitute_complete_term Sigma registry _ _ _ _ _ input
    (derivable_registry_extension [] Sigma _ (rebase_formed variance side))) as result.
  assert (shape : (rebase_template variance side)[^args] =
    right_cone_equation variance side W E X p a b z prefix m' k').
  { destruct variance, side; lazymatch goal with |- ?lhs = ?rhs => exact (eq_refl lhs <: lhs = rhs) end. }
  rewrite shape in result.
  unfold args, rebase_term in result.
  rewrite rebase_right_cone_equation_substitution in result.
  exact (result <: derivable Sigma (j_tm Gamma (rebase_right_cone_equation variance side W E X p a b z prefix m m' k k' r mp kp)
    (right_cone_equation variance side W E X p a b z prefix m' k'))).
Qed.

Theorem right_total_equation_explicit_typed Sigma Gamma variance side W E X p a b z B q prefix m k r :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma E star) ->
  derivable Sigma (j_tm Gamma X star) -> derivable Sigma (j_tm Gamma p (mapT E X)) ->
  derivable Sigma (j_tm Gamma a (mapT W E)) -> derivable Sigma (j_tm Gamma b (mapT W E)) ->
  derivable Sigma (j_tm Gamma z (mapT W E)) -> derivable Sigma (j_tm Gamma B (mapT W E)) ->
  derivable Sigma (j_tm Gamma q (eqm W E z B)) ->
  derivable Sigma (j_tm Gamma prefix (arrv variance side W E a b)) ->
  derivable Sigma (j_tm Gamma m (arrv variance side W E a z)) ->
  derivable Sigma (j_tm Gamma k (arrv variance side W X (on W E X p b) (on W E X p z))) ->
  derivable Sigma (j_tm Gamma r (right_cone_equation variance side W E X p a b z
    (prefix_base variance side W E X p a b prefix) m k)) ->
  derivable Sigma (j_tm Gamma (right_total_equation_explicit variance side W E X p a b z B q prefix m k r)
    (right_cone_equation variance side W E X p a b B (prefix_base variance side W E X p a b prefix)
      (m_moved variance side W E a z B q m) (k_moved variance side W E X p b z B q k))).
Proof.
  intros registry W_type E_type X_type p_type a_type b_type z_type B_type q_type prefix_type m_type k_type r_type.
  pose proof (fun x typed => thenm_typed Sigma Gamma W E X x p W_type E_type X_type typed p_type) as on_type.
  pose proof (post_lift_cell_typed Sigma Gamma variance side W E X a b prefix p
    registry W_type E_type X_type a_type b_type prefix_type p_type) as prefix_at_base.
  pose proof (moved_prefix_same_typed Sigma Gamma variance side W E a b prefix W_type E_type a_type b_type prefix_type)
    as prefix_path.
  pose proof (unary_map_refl_typed Sigma Gamma W E a W_type E_type a_type) as a_refl.
  pose proof (unary_map_refl_typed Sigma Gamma W E b W_type E_type b_type) as b_refl.
  pose proof (reverse_map_equality_typed Sigma Gamma W E z B q W_type E_type z_type B_type q_type) as inverse.
  pose proof (sphere_post_equation_typed Sigma Gamma W E X b b _ p registry W_type E_type X_type b_type b_type b_refl p_type)
    as posted_source.
  pose proof (sphere_post_equation_typed Sigma Gamma W E X B z _ p registry W_type E_type X_type B_type z_type inverse p_type)
    as posted_target.
  pose proof (unary_map_refl_typed Sigma Gamma W X (on W E X p b) W_type X_type (on_type b b_type)) as b_base_refl.
  pose proof (PullbackConeCenterComputation.post_refl_typed Sigma Gamma W E X p b W_type E_type X_type p_type b_type)
    as source_unit.
  pose proof (LiftArrowTransformEquations.map_path_refl_typed Sigma Gamma W X (on W E X p B) (on W E X p z)
    _ registry posted_target) as target_unchanged.
  pose proof (directed_arrow_refl_typed Sigma Gamma variance side W X (on W E X p b) (on W E X p z) k
    registry k_type) as k_unchanged.
  pose proof (directed_endpoint_transport_congruence_typed Sigma Gamma variance side W X (on W E X p b)
    (on W E X p z) (on W E X p b) (on W E X p B) _ _ _ _ k k _ _ _
    W_type X_type (on_type b b_type) (on_type z z_type) (on_type b b_type) (on_type B B_type)
    posted_source posted_target b_base_refl posted_target k_type k_type source_unit target_unchanged k_unchanged)
    as k_changed.
  destruct (LaxCommaProjectionTransport.directed_equality_endpoints Sigma Gamma variance side W X (on W E X p b)
    (on W E X p B) _ _ _ registry k_changed) as (first_k & final_k).
  pose proof (PullbackLiftTotalArrow.move_lift_leg_typed Sigma Gamma variance side W E a z a B _ _ m
    W_type E_type a_type z_type a_type B_type a_refl inverse m_type) as m_moved_type.
  pose proof (directed_arrow_refl_typed Sigma Gamma variance side W E a B _ registry m_moved_type) as m_unchanged.
  pose proof (move_cone_equation_typed Sigma Gamma variance side W E X p a b z a b B _ _ _ prefix prefix _ m k r
    registry W_type E_type X_type p_type a_type b_type z_type a_type b_type B_type a_refl b_refl inverse
    prefix_type prefix_type prefix_path m_type k_type r_type) as moved_r.
  exact (rebase_equation_typed Sigma Gamma variance side W E X p a b B _ _ _ _ _ _ _ _
    registry W_type E_type X_type p_type a_type b_type B_type prefix_at_base m_moved_type m_moved_type
    first_k final_k moved_r m_unchanged k_changed).
Qed.

Local Lemma moved_prefix_same_substitution f variance side W E a b z :
  sub f (moved_prefix_same variance side W E a b z) =
  moved_prefix_same variance side (sub f W) (sub f E) (sub f a) (sub f b) (sub f z).
Proof. reflexivity. Qed.

Local Lemma k_comparison_substitution f variance side W E X p b z B q k :
  sub f (k_comparison variance side W E X p b z B q k) =
  k_comparison variance side (sub f W) (sub f E) (sub f X) (sub f p) (sub f b) (sub f z) (sub f B) (sub f q) (sub f k).
Proof.
  unfold k_comparison, directed_endpoint_transport_congruence, k_source, k_identity, k_target, pB, pZ, on.
  cbv zeta. rewrite subst_gencoh. cbn [sub_args map].
  unfold PullbackEndpointProjectionPasting.post_path.
  rewrite !subst_reflT, !subst_eqm, FibrationUnaryWhiskering.whisker_type_substitution,
    !PullbackConeBaseNaturality.unary_post_path_substitution, !reverse_map_equality_substitution, !subst_thenm.
  reflexivity.
Qed.

Lemma right_total_equation_explicit_substitution f variance side W E X p a b z B q prefix m k r :
  sub f (right_total_equation_explicit variance side W E X p a b z B q prefix m k r) =
  right_total_equation_explicit variance side (sub f W) (sub f E) (sub f X) (sub f p) (sub f a) (sub f b)
    (sub f z) (sub f B) (sub f q) (sub f prefix) (sub f m) (sub f k) (sub f r).
Proof.
  unfold right_total_equation_explicit, moved_equation, m_moved, k_moved, k_moved_with_post, prefix_base,
    k_source, k_target, pA, pB, pZ, on.
  rewrite rebase_right_cone_equation_substitution, move_cone_equation_substitution, k_comparison_substitution,
    moved_prefix_same_substitution, !UnaryWhiskeringEquations.post_lift_cell_substitution,
    ChiRightTotalRebase.first_moved_substitution, ChiRightTotalRebase.second_moved_substitution,
    ChiRestrictionTermSubstitution.move_arrow_substitution, !subst_reflT.
  unfold PullbackEndpointProjectionPasting.post_path.
  rewrite !PullbackConeBaseNaturality.unary_post_path_substitution, !reverse_map_equality_substitution,
    !subst_thenm, FibrationUnaryWhiskering.whisker_type_substitution.
  now rewrite !subst_reflT, !SelfPullSubstitution.subst_mapT, ChiRightTotalRebase.first_moved_substitution.
Qed.
