(* Compare successive directed endpoint moves through a prefixed cone. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CanonicalCylinderPostcomposition DirectedArrowRebasePasting CoherenceSound ConeSubstitution ContractionReflexivityTyping CylinderEvaluationPostcomposition
  DirectedArrowEquality DirectedArrowTransportCancellation DirectedEndpointTransportLaws DirectedLiftTransportComposition DirectedPostcompositionEquality EndpointPathNormalForms LaxCommaProjectionTransport RestrictedLiftProjection FibrationUnaryWhiskering GenericTemplateInstantiation
  JudgmentPresentations PasteSubstitution Presupposition PullbackLiftTotalArrow RunSound
  SubstitutionJudgment TermFormation UnaryWhiskeringEquations.
Import ListNotations.
Local Abbreviation v := var.

Section Prefix.
Context (variance : sign) (side : side) (W H X f a b A B C D E F l r m n ll rr k : tm).
Local Definition pre := pre_lift_cell variance side W H X f.
Local Definition on t := thenm W H X f t.
Local Definition move := PullbackLiftTotalArrow.move_lift_leg variance side W X.
Local Definition old_move := PullbackLiftTotalArrow.move_lift_leg variance side H X.
Local Definition legacy := move (on C) (on D) E F ll rr (pre C D (old_move A B C D m n (old_move a b A B l r k))).
Local Definition start := three_endpoint_paths W X (on a) (on A) (on C) E
  (wh W H X f A a l) (wh W H X f C A m) ll.
Local Definition finish := three_endpoint_paths W X (on b) (on B) (on D) F
  (wh W H X f B b r) (wh W H X f D B n) rr.
Local Definition normalized := move (on a) (on b) E F start finish (pre a b k).

Definition prefixed_three_moves_type := eqT (arrv variance side W X E F) legacy normalized.
End Prefix.

Local Definition parameters variance side :=
  [star;star;star;mapT (v 0) (v 1);
   mapT (v 1) (v 2);mapT (v 1) (v 2);mapT (v 1) (v 2);mapT (v 1) (v 2);mapT (v 1) (v 2);mapT (v 1) (v 2);
   mapT (v 0) (v 2);mapT (v 0) (v 2);
   eqm (v 1) (v 2) (v 6) (v 4);eqm (v 1) (v 2) (v 7) (v 5);
   eqm (v 1) (v 2) (v 8) (v 6);eqm (v 1) (v 2) (v 9) (v 7);
   eqm (v 0) (v 2) (v 10) (thenm (v 0) (v 1) (v 2) (v 3) (v 8));
   eqm (v 0) (v 2) (v 11) (thenm (v 0) (v 1) (v 2) (v 3) (v 9));
   arrv variance side (v 1) (v 2) (v 4) (v 5)].
Local Definition goal variance side :=
  prefixed_three_moves_type variance side (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) (v 9)
    (v 10) (v 11) (v 12) (v 13) (v 14) (v 15) (v 16) (v 17) (v 18).
Definition prefixed_three_moves variance side W H X f a b A B C D E F l r m n ll rr k :=
  gencoh (parameters variance side) (goal variance side) [W;H;X;f;a;b;A;B;C;D;E;F;l;r;m;n;ll;rr;k].

Local Lemma empty : derivable [] (j_ctx []).
Proof. eapply derive; [apply r_empty|constructor]. Qed.
Local Lemma frame_typed variance side : derivable [] (j_ctx (tel_ctx (parameters variance side))).
Proof.
  destruct variance, side; apply (run_sound [] 62 [] _ empty); vm_compute; reflexivity.
Qed.
Local Lemma goal_typed variance side :
  derivable [] (j_ty (tel_ctx (parameters variance side)) (lower_ty 19 (goal variance side))).
Proof.
  apply (run_at_sound [] 55 62 _ _ (frame_typed variance side)). destruct variance, side; vm_compute; reflexivity.
Qed.
Local Lemma goal_coherent variance side :
  coherent (tel_ctx (parameters variance side)) (lower_ty 19 (goal variance side)).
Proof. apply (coherent_b_sound 55). destruct variance, side; vm_compute; reflexivity. Qed.

Local Lemma prefix_type_substitution ρ variance side W H X f a b A B C D E F l r m n ll rr k :
  sub_ty ρ (prefixed_three_moves_type variance side W H X f a b A B C D E F l r m n ll rr k) =
  prefixed_three_moves_type variance side (sub ρ W) (sub ρ H) (sub ρ X) (sub ρ f) (sub ρ a) (sub ρ b)
    (sub ρ A) (sub ρ B) (sub ρ C) (sub ρ D) (sub ρ E) (sub ρ F) (sub ρ l) (sub ρ r)
    (sub ρ m) (sub ρ n) (sub ρ ll) (sub ρ rr) (sub ρ k).
Proof.
  unfold prefixed_three_moves_type, legacy, normalized, move, old_move, pre, on, start, finish.
  rewrite subst_eqT, FibrationUnaryWhiskering.whisker_type_substitution.
  rewrite !DirectedPostcompositionEquality.move_lift_leg_substitution, !UnaryWhiskeringEquations.pre_lift_cell_substitution, !subst_thenm.
  unfold three_endpoint_paths. rewrite !subst_glue, !subst_mH. cbn [sub_args map].
  now rewrite !DirectedPostcompositionEquality.move_lift_leg_substitution, !subst_wh, !subst_thenm.
Qed.
Local Opaque thenm.

Theorem prefixed_three_moves_typed Σ Γ variance side W H X f a b A B C D E F l r m n ll rr k :
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ H star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ f (mapT W H)) ->
  derivable Σ (j_tm Γ a (mapT H X)) -> derivable Σ (j_tm Γ b (mapT H X)) ->
  derivable Σ (j_tm Γ A (mapT H X)) -> derivable Σ (j_tm Γ B (mapT H X)) ->
  derivable Σ (j_tm Γ C (mapT H X)) -> derivable Σ (j_tm Γ D (mapT H X)) ->
  derivable Σ (j_tm Γ E (mapT W X)) -> derivable Σ (j_tm Γ F (mapT W X)) ->
  derivable Σ (j_tm Γ l (eqm H X A a)) -> derivable Σ (j_tm Γ r (eqm H X B b)) ->
  derivable Σ (j_tm Γ m (eqm H X C A)) -> derivable Σ (j_tm Γ n (eqm H X D B)) ->
  derivable Σ (j_tm Γ ll (eqm W X E (thenm W H X f C))) -> derivable Σ (j_tm Γ rr (eqm W X F (thenm W H X f D))) ->
  derivable Σ (j_tm Γ k (arrv variance side H X a b)) ->
  derivable Σ (j_tm Γ (prefixed_three_moves variance side W H X f a b A B C D E F l r m n ll rr k)
    (prefixed_three_moves_type variance side W H X f a b A B C D E F l r m n ll rr k)).
Proof.
  intros Wt Ht Xt ft atype bt At Bt Ct Dt Et Ft lt rt mt nt llt rrt kt.
  pose proof (derivable_registry_extension [] Σ _ (goal_typed variance side)) as formed.
  set (args := [W;H;X;f;a;b;A;B;C;D;E;F;l;r;m;n;ll;rr;k]).
  assert (instance :
    ((lower_ty 19 (goal variance side))[^ rev args]) =
    prefixed_three_moves_type variance side W H X f a b A B C D E F l r m n ll rr k).
  { change 19 with (length args).
    rewrite template_lower_instance. unfold goal. rewrite prefix_type_substitution. reflexivity. }
  rewrite <- instance. unfold prefixed_three_moves, gencoh. fold args.
  change (length (parameters variance side)) with 19.
  apply reflexivity_apply_coherence; [exact formed|apply goal_coherent|].
  apply substitution_iff. split; [exact (type_context _ _ _ formed)|].
  unfold args. cbn [rev app].
  apply arguments_ext_iff. split; [|destruct variance, side; exact kt].
  repeat (apply arguments_ext_iff; split; [|assumption]).
  apply arguments_empty_iff. exact (term_context _ _ _ _ Wt).
Qed.

Module Cancel.
Section Return.
Context (variance : sign) (side : side) (W X a b A B C D l r ll rr m n k z : tm).
Local Definition move := PullbackLiftTotalArrow.move_lift_leg variance side W X.
Local Definition left := move A B a b l r k.
Local Definition right := move C D a b ll rr z.
Local Definition moved := move C D A B m n z.
Local Definition source_square :=
  eqq W X a C (cylinder_endpoint_chain W X a A C l m) ll.
Local Definition target_square :=
  eqq W X b D (cylinder_endpoint_chain W X b B D r n) rr.

Definition return_transport_type := eqT (arrv variance side W X A B) k moved.
Context (sl sr comparison : tm).
Local Definition left_chain := cylinder_endpoint_chain W X a A C l m.
Local Definition right_chain := cylinder_endpoint_chain W X b B D r n.
Local Definition chain_move := move C D a b left_chain right_chain z.
Local Definition move_back := move A B a b l r moved.
Local Definition congruence :=
  directed_endpoint_transport_congruence variance side W X C D a b left_chain right_chain ll rr z z sl sr
    (reflT (arrv variance side W X C D) z).
Local Definition compose :=
  lift_endpoint_transport_composition variance side W X C D A B a b z m n l r.
Local Definition concatenate := directed_arrow_equality_chain variance side W X a b.
Local Definition back := concatenate move_back chain_move right compose congruence.
Local Definition chain_comparison := concatenate left right move_back comparison
  (directed_arrow_equality_reverse variance side W X a b move_back right back).

Definition return_transport :=
  directed_arrow_transport_cancellation variance side W X A B a b l r k moved chain_comparison.

Theorem return_transport_typed Σ Γ :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ a (mapT W X)) -> derivable Σ (j_tm Γ b (mapT W X)) ->
  derivable Σ (j_tm Γ A (mapT W X)) -> derivable Σ (j_tm Γ B (mapT W X)) ->
  derivable Σ (j_tm Γ C (mapT W X)) -> derivable Σ (j_tm Γ D (mapT W X)) ->
  derivable Σ (j_tm Γ l (eqm W X a A)) -> derivable Σ (j_tm Γ r (eqm W X b B)) ->
  derivable Σ (j_tm Γ ll (eqm W X a C)) -> derivable Σ (j_tm Γ rr (eqm W X b D)) ->
  derivable Σ (j_tm Γ m (eqm W X A C)) -> derivable Σ (j_tm Γ n (eqm W X B D)) ->
  derivable Σ (j_tm Γ k (arrv variance side W X A B)) ->
  derivable Σ (j_tm Γ z (arrv variance side W X C D)) ->
  derivable Σ (j_tm Γ sl source_square) -> derivable Σ (j_tm Γ sr target_square) ->
  derivable Σ (j_tm Γ comparison (eqT (arrv variance side W X a b) left right)) ->
  derivable Σ (j_tm Γ return_transport return_transport_type).
Proof.
  intros registry Wt Xt atype bt At Bt Ct Dt lt rt llt rrt mt nt kt zt slt srt compared.
  pose proof (PullbackLiftTotalArrow.move_lift_leg_typed Σ Γ variance side W X C D A B m n z Wt Xt Ct Dt At Bt mt nt zt) as moved_t.
  pose proof (cylinder_endpoint_chain_typed Σ Γ W X a A C l m Wt Xt atype At Ct lt mt) as left_t.
  pose proof (cylinder_endpoint_chain_typed Σ Γ W X b B D r n Wt Xt bt Bt Dt rt nt) as right_t.
  pose proof (directed_arrow_refl_typed Σ Γ variance side W X C D z registry zt) as zrefl.
  pose proof (directed_endpoint_transport_congruence_typed Σ Γ variance side W X C D a b left_chain
    right_chain ll rr z z sl sr _ Wt Xt Ct Dt atype bt left_t right_t llt rrt zt zt slt srt zrefl) as congruent.
  pose proof (lift_endpoint_transport_composition_typed Σ Γ variance side W X C D A B a b z m n l r
    Wt Xt Ct Dt At Bt atype bt zt mt nt lt rt) as composed.
  pose proof (RestrictedLiftProjection.chain_typed_from_equations variance side W Σ Γ X a b move_back chain_move right
    compose congruence registry Wt Xt atype bt composed congruent) as back_t.
  pose proof (directed_arrow_reverse_typed Σ Γ variance side W X a b move_back right back
    registry Wt Xt atype bt back_t) as flipped.
  pose proof (RestrictedLiftProjection.chain_typed_from_equations variance side W Σ Γ X a b left right move_back
    comparison _ registry Wt Xt atype bt compared flipped) as chain_t.
  exact (directed_arrow_transport_cancellation_typed variance side W X A B a b l r k moved chain_comparison
    Σ Γ registry Wt Xt At Bt atype bt lt rt kt moved_t chain_t).
Qed.
End Return.
End Cancel.
