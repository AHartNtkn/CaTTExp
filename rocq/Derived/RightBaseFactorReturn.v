(* The first directed field over the base is determined by the factoring equation. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import SphereBridgeTyping CanonicalCylinderPostcomposition ProductProjectionTyping SelfPullSupportingCoherences UnaryArrowTransport ConeSubstitution DirectedPostcompositionEquality PasteSubstitution UnaryWhiskeringEquations CoherenceSound ContractionReflexivityTyping DirectedArrowPrecomposition
  FibrationUnaryWhiskering GenericTemplateInstantiation JudgmentPresentations Presupposition
  PullbackLiftTotalArrow RunSound SubstitutionJudgment TermFormation.
From CaTTExp.Derived Require Import RoundtripCoordinatePosting ChiRightCoordinatePostcomposition RightBaseArrowEndpointPasting.
Import ListNotations.
Local Abbreviation v := var.

Local Lemma posted_coordinate_typed Σ Γ W H U S f x q y beta :
  definitions_ok Σ -> derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ H star) ->
  derivable Σ (j_tm Γ U star) -> derivable Σ (j_tm Γ S star) ->
  derivable Σ (j_tm Γ f (mapT W H)) -> derivable Σ (j_tm Γ x (mapT H U)) ->
  derivable Σ (j_tm Γ q (mapT U S)) -> derivable Σ (j_tm Γ y (mapT W U)) ->
  derivable Σ (j_tm Γ beta (eqm W U (thenm W H U f x) y)) ->
  derivable Σ (j_tm Γ (post_chi_coordinate W H U S f x q y beta)
    (eqm W S (thenm W H S f (thenm H U S x q)) (thenm W U S y q))).
Proof.
  intros registry Wt Ht Ut St ft xt qt yt betat.
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Ht Ut ft xt) as fxt.
  pose proof (thenm_typed _ _ _ _ _ _ _ Ht Ut St xt qt) as xqt.
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Ht St ft xqt) as start_t.
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Ut St fxt qt) as middle_t.
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Ut St yt qt) as target_t.
  pose proof (assoc3_typed _ _ _ _ _ _ _ _ _ Wt Ht Ut St ft xt qt) as assoc_t.
  pose proof (reverse_map_equality_typed Σ Γ W S _ _ _ Wt St middle_t start_t assoc_t) as reassociated.
  pose proof (sphere_post_equation_typed Σ Γ W U S _ y beta q registry Wt Ut St fxt yt betat qt) as posted.
  exact (cylinder_endpoint_chain_typed Σ Γ W S _ _ _ _ _ Wt St start_t middle_t target_t reassociated posted).
Qed.

Module Prefix.
Section Prefix.
Context (variance : sign) (side : side) (W H V U S f h j u a q ell beta : tm).
Local Definition on_total D x m := thenm D V U x m.
Local Definition base D x m := thenm D U S (on_total D x m) q.
Local Definition pull x := thenm W H S f x.
Local Definition posted D x :=
  post_lift_cell variance side D U S (on_total D x u) (on_total D x a)
    (pre_lift_cell variance side D V U x u a ell) q.
Local Definition readout := pre_lift_cell variance side W H S f (base H h u) (base H h a) (posted H h).
Local Definition path m :=
  base_arrow_source_return_path W H V U S f m q h j beta.
Local Definition moved := PullbackLiftTotalArrow.move_lift_leg variance side W S
  (base W j u) (base W j a) (pull (base H h u)) (pull (base H h a)) (path u) (path a) (posted W j).
Definition prefix_base_return_type :=
  eqT (arrv variance side W S (pull (base H h u)) (pull (base H h a))) readout moved.
End Prefix.

Theorem prefix_base_return_path_typed Σ Γ W H V U S f h j q beta :
  definitions_ok Σ -> derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ H star) ->
  derivable Σ (j_tm Γ V star) -> derivable Σ (j_tm Γ U star) -> derivable Σ (j_tm Γ S star) ->
  derivable Σ (j_tm Γ f (mapT W H)) -> derivable Σ (j_tm Γ h (mapT H V)) ->
  derivable Σ (j_tm Γ j (mapT W V)) -> derivable Σ (j_tm Γ q (mapT U S)) ->
  derivable Σ (j_tm Γ beta (eqm W V (thenm W H V f h) j)) ->
  forall x, derivable Σ (j_tm Γ x (mapT V U)) ->
  derivable Σ (j_tm Γ (path W H V U S f h j q beta x)
    (eqm W S (thenm W H S f (thenm H U S (thenm H V U h x) q))
      (thenm W U S (thenm W V U j x) q))).
Proof.
  intros registry Wt Ht Vt Ut St ft ht jt qt betat x xt.
  pose proof (thenm_typed _ _ _ _ _ _ _ Ht Vt Ut ht xt) as hxt.
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Vt Ut jt xt) as jxt.
  pose proof (posted_coordinate_typed Σ Γ W H V U f h x j beta registry Wt Ht Vt Ut ft ht xt jt betat) as inner.
  exact (posted_coordinate_typed Σ Γ W H U S f (thenm H V U h x) q (thenm W V U j x) _
    registry Wt Ht Ut St ft hxt qt jxt inner).
Qed.

Local Definition parameters variance side :=
  [star;star;star;star;star;
   mapT (v 0) (v 1);mapT (v 1) (v 2);mapT (v 0) (v 2);mapT (v 2) (v 3);mapT (v 2) (v 3);mapT (v 3) (v 4);
   arrv variance side (v 2) (v 3) (v 8) (v 9);
   eqm (v 0) (v 2) (thenm (v 0) (v 1) (v 2) (v 5) (v 6)) (v 7)].
Local Definition goal variance side :=
  prefix_base_return_type variance side (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) (v 9) (v 10)
    (v 11) (v 12).
Definition prefix_base_return variance side W H V U S f h j u a q ell beta :=
  gencoh (parameters variance side) (goal variance side) [W;H;V;U;S;f;h;j;u;a;q;ell;beta].
Local Lemma empty : derivable [] (j_ctx []).
Proof. eapply derive; [apply r_empty|constructor]. Qed.

Local Lemma prefix_type_substitution ρ variance side W H V U S f h j u a q ell beta :
  sub_ty ρ (prefix_base_return_type variance side W H V U S f h j u a q ell beta) =
  prefix_base_return_type variance side (sub ρ W) (sub ρ H) (sub ρ V) (sub ρ U) (sub ρ S)
    (sub ρ f) (sub ρ h) (sub ρ j) (sub ρ u) (sub ρ a) (sub ρ q) (sub ρ ell) (sub ρ beta).
Proof.
  unfold prefix_base_return_type, readout, moved, posted, path, base, pull, on_total, base_arrow_source_return_path.
  rewrite subst_eqT, FibrationUnaryWhiskering.whisker_type_substitution.
  rewrite !DirectedPostcompositionEquality.move_lift_leg_substitution, !UnaryWhiskeringEquations.pre_lift_cell_substitution,
    !UnaryWhiskeringEquations.post_lift_cell_substitution, !UnaryWhiskeringEquations.pre_lift_cell_substitution.
  rewrite !RoundtripCoordinatePosting.post_chi_coordinate_substitution.
  now rewrite !subst_thenm.
Qed.
Local Opaque thenm.

Theorem prefix_base_return_typed Σ Γ variance side W H V U S f h j u a q ell beta :
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ H star) ->
  derivable Σ (j_tm Γ V star) -> derivable Σ (j_tm Γ U star) -> derivable Σ (j_tm Γ S star) ->
  derivable Σ (j_tm Γ f (mapT W H)) -> derivable Σ (j_tm Γ h (mapT H V)) ->
  derivable Σ (j_tm Γ j (mapT W V)) -> derivable Σ (j_tm Γ u (mapT V U)) ->
  derivable Σ (j_tm Γ a (mapT V U)) -> derivable Σ (j_tm Γ q (mapT U S)) ->
  derivable Σ (j_tm Γ ell (arrv variance side V U u a)) ->
  derivable Σ (j_tm Γ beta (eqm W V (thenm W H V f h) j)) ->
  derivable Σ (j_tm Γ (prefix_base_return variance side W H V U S f h j u a q ell beta)
    (prefix_base_return_type variance side W H V U S f h j u a q ell beta)).
Proof.
  intros Wt Ht Vt Ut St ft ht jt ut atype qt ellt betat.
  set (D := tel_ctx (parameters variance side)).
  set (C := lower_ty 13 (goal variance side)).
  set (args := [W;H;V;U;S;f;h;j;u;a;q;ell;beta]).
  assert (formed : derivable Σ (j_ty D C)).
  { change Σ with ([] ++ Σ). apply derivable_registry_extension.
    destruct variance, side; apply (run_sound [] 54 [] _ empty); vm_compute; reflexivity. }
  assert (instance : (C[^ rev args]) = prefix_base_return_type variance side W H V U S f h j u a q ell beta).
  { unfold C. change 13 with (length args).
    rewrite template_lower_instance. unfold goal. rewrite prefix_type_substitution. reflexivity. }
  rewrite <- instance. unfold prefix_base_return, gencoh. fold args.
  change (length (parameters variance side)) with 13.
  apply reflexivity_apply_coherence; [exact formed| |].
  - apply (coherent_b_sound 38). destruct variance, side; vm_compute; reflexivity.
  - apply substitution_iff. split; [exact (type_context _ _ _ formed)|].
    destruct variance, side; repeat (apply arguments_ext_iff; split; [|assumption]);
      apply arguments_empty_iff; exact (term_context _ _ _ _ Wt).
Qed.
End Prefix.

Section Factor.
Context (variance : sign) (side : side) (W X a b c A B C l m n prefix outgoing arrow prefix' outgoing' arrow' : tm).
Local Definition seq := DirectedArrowPrecomposition.seq_ variance side W X.
Local Definition move := PullbackLiftTotalArrow.move_lift_leg variance side W X.
Local Definition moved_prefix := move a b A B l m prefix.
Local Definition moved_outgoing := move b c B C m n outgoing.
Local Definition moved_arrow := move a c A C l n arrow.
Definition base_factor_return_type := eqT (arrv variance side W X A C) arrow' moved_arrow.
End Factor.

Local Definition parameters variance side :=
  [star;star;
   mapT (v 0) (v 1);mapT (v 0) (v 1);mapT (v 0) (v 1);mapT (v 0) (v 1);mapT (v 0) (v 1);mapT (v 0) (v 1);
   eqm (v 0) (v 1) (v 5) (v 2);eqm (v 0) (v 1) (v 6) (v 3);eqm (v 0) (v 1) (v 7) (v 4);
   arrv variance side (v 0) (v 1) (v 2) (v 3);arrv variance side (v 0) (v 1) (v 3) (v 4);
   arrv variance side (v 0) (v 1) (v 2) (v 4);
   arrv variance side (v 0) (v 1) (v 5) (v 6);arrv variance side (v 0) (v 1) (v 6) (v 7);
   arrv variance side (v 0) (v 1) (v 5) (v 7);
   eqT (arrv variance side (v 0) (v 1) (v 2) (v 4)) (v 13)
     (DirectedArrowPrecomposition.seq_ variance side (v 0) (v 1) (v 2) (v 3) (v 4) (v 11) (v 12));
   eqT (arrv variance side (v 0) (v 1) (v 5) (v 7)) (v 16)
     (DirectedArrowPrecomposition.seq_ variance side (v 0) (v 1) (v 5) (v 6) (v 7) (v 14) (v 15));
   eqT (arrv variance side (v 0) (v 1) (v 5) (v 6)) (v 14)
     (moved_prefix variance side (v 0) (v 1) (v 2) (v 3) (v 5) (v 6) (v 8) (v 9) (v 11));
   eqT (arrv variance side (v 0) (v 1) (v 6) (v 7)) (v 15)
     (moved_outgoing variance side (v 0) (v 1) (v 3) (v 4) (v 6) (v 7) (v 9) (v 10) (v 12))].
Local Definition goal variance side :=
  base_factor_return_type variance side (v 0) (v 1) (v 2) (v 4) (v 5) (v 7) (v 8) (v 10) (v 13) (v 16).
Definition base_factor_return variance side W X a b c A B C l m n prefix outgoing arrow prefix' outgoing' arrow'
  r r' p_eq k_eq :=
  gencoh (parameters variance side) (goal variance side)
    [W;X;a;b;c;A;B;C;l;m;n;prefix;outgoing;arrow;prefix';outgoing';arrow';r;r';p_eq;k_eq].

Local Lemma empty : derivable [] (j_ctx []).
Proof. eapply derive; [apply r_empty|constructor]. Qed.
Local Lemma frame_typed variance side : derivable [] (j_ctx (tel_ctx (parameters variance side))).
Proof.
  destruct variance, side; apply (run_sound [] 62 [] _ empty); vm_compute; reflexivity.
Qed.
Local Lemma goal_typed variance side :
  derivable [] (j_ty (tel_ctx (parameters variance side)) (lower_ty 21 (goal variance side))).
Proof.
  apply (run_at_sound [] 55 62 _ _ (frame_typed variance side)). destruct variance, side; vm_compute; reflexivity.
Qed.
Local Lemma goal_coherent variance side :
  coherent (tel_ctx (parameters variance side)) (lower_ty 21 (goal variance side)).
Proof. apply (coherent_b_sound 55). destruct variance, side; vm_compute; reflexivity. Qed.

Theorem base_factor_return_typed Σ Γ variance side W X a b c A B C l m n prefix outgoing arrow prefix'
  outgoing' arrow' r r' p_eq k_eq :
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ a (mapT W X)) -> derivable Σ (j_tm Γ b (mapT W X)) ->
  derivable Σ (j_tm Γ c (mapT W X)) -> derivable Σ (j_tm Γ A (mapT W X)) ->
  derivable Σ (j_tm Γ B (mapT W X)) -> derivable Σ (j_tm Γ C (mapT W X)) ->
  derivable Σ (j_tm Γ l (eqm W X A a)) -> derivable Σ (j_tm Γ m (eqm W X B b)) -> derivable Σ (j_tm Γ n (eqm W X C c)) ->
  derivable Σ (j_tm Γ prefix (arrv variance side W X a b)) ->
  derivable Σ (j_tm Γ outgoing (arrv variance side W X b c)) ->
  derivable Σ (j_tm Γ arrow (arrv variance side W X a c)) ->
  derivable Σ (j_tm Γ prefix' (arrv variance side W X A B)) ->
  derivable Σ (j_tm Γ outgoing' (arrv variance side W X B C)) ->
  derivable Σ (j_tm Γ arrow' (arrv variance side W X A C)) ->
  derivable Σ (j_tm Γ r (eqT (arrv variance side W X a c) arrow
    (DirectedArrowPrecomposition.seq_ variance side W X a b c prefix outgoing))) ->
  derivable Σ (j_tm Γ r' (eqT (arrv variance side W X A C) arrow'
    (DirectedArrowPrecomposition.seq_ variance side W X A B C prefix' outgoing'))) ->
  derivable Σ (j_tm Γ p_eq (eqT (arrv variance side W X A B) prefix'
    (moved_prefix variance side W X a b A B l m prefix))) ->
  derivable Σ (j_tm Γ k_eq (eqT (arrv variance side W X B C) outgoing'
    (moved_outgoing variance side W X b c B C m n outgoing))) ->
  derivable Σ (j_tm Γ (base_factor_return variance side W X a b c A B C l m n prefix outgoing arrow prefix'
    outgoing' arrow' r r' p_eq k_eq)
    (base_factor_return_type variance side W X a c A C l n arrow arrow')).
Proof.
  intros Wt Xt at_ bt ct At Bt Ct lt mt nt prefix_t outgoing_t arrow_t prefix'_t outgoing'_t arrow'_t rt r't peq_t keq_t.
  pose proof (derivable_registry_extension [] Σ _ (goal_typed variance side)) as formed.
  set (args := [W;X;a;b;c;A;B;C;l;m;n;prefix;outgoing;arrow;prefix';outgoing';arrow';r;r';p_eq;k_eq]).
  assert (instance :
    ((lower_ty 21 (goal variance side))[^ rev args]) =
    base_factor_return_type variance side W X a c A C l n arrow arrow').
  { change 21 with (length args). rewrite template_lower_instance.
    unfold goal, base_factor_return_type, moved_arrow, move.
    rewrite subst_eqT, FibrationUnaryWhiskering.whisker_type_substitution, DirectedPostcompositionEquality.move_lift_leg_substitution.
    reflexivity. }
  rewrite <- instance. unfold base_factor_return, gencoh. fold args.
  change (length (parameters variance side)) with 21.
  apply reflexivity_apply_coherence; [exact formed|apply goal_coherent|].
  apply substitution_iff. split; [exact (type_context _ _ _ formed)|].
  unfold args. cbn [rev app].
  destruct variance, side; repeat (apply arguments_ext_iff; split; [|assumption]);
    apply arguments_empty_iff; exact (term_context _ _ _ _ Wt).
Qed.
