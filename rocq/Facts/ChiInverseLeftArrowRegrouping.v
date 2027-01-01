(* Normalize a transport in the base cone as a posted total arrow. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CoherenceSound DirectedEndpointTransportLaws FibrationUnaryWhiskering
  ConeSubstitution ContractionReflexivityTyping DirectedPostcompositionEquality PasteSubstitution Presupposition SelfPullDataSubstitution PullbackLiftTotalArrow RunSound SubstitutionJudgment TermFormation UnaryArrowTransport UnaryWhiskeringEquations.
Import ListNotations.
Local Abbreviation v := var.

Section Regroup.
Context (v : sign) (s : side) (W J E X f p a b A C P Q D F l r l' r' j k z : tm).
Local Abbreviation move := (PullbackLiftTotalArrow.move_lift_leg v s W X).
Local Definition posted u := thenm J E X u p.
Local Definition nested u := thenm W J X f u.
Local Definition flat u := thenm W E X (thenm W J E f u) p.
Local Definition first := PullbackLiftTotalArrow.move_lift_leg v s J X (posted a) (posted b) A C l r (post_lift_cell v s J E X a b z p).
Local Definition second := PullbackLiftTotalArrow.move_lift_leg v s J X A C P Q l' r' first.
Local Definition third := pre_lift_cell v s W J X f P Q second.

Definition chi_inverse_left_arrow_before :=
  move (nested P) (nested Q) D F j k third.
Local Definition origin := post_lift_cell v s W E X (thenm W J E f a) (thenm W J E f b)
  (pre_lift_cell v s W J E f a b z) p.

Local Definition boundary u U P D m m' n :=
  four_endpoint_paths W X (flat u) (nested (posted u)) (nested U) (nested P) D
    (reverse_map_equality W X (flat u) (nested (posted u)) (assoc3 W J E X f u p))
    (wh W J X f U (posted u) m) (wh W J X f P U m') n.

Definition chi_inverse_left_arrow_after :=
  move (flat a) (flat b) D F (boundary a A P D l l' j) (boundary b C Q F r r' k) origin.

Definition chi_inverse_left_arrow_regrouping_type :=
  eqT (arrv v s W X D F) chi_inverse_left_arrow_before chi_inverse_left_arrow_after.
End Regroup.

Local Definition parameters variance side :=
  [star;star;star;star;
   mapT (v 0) (v 1);mapT (v 2) (v 3);
   mapT (v 1) (v 2);mapT (v 1) (v 2);mapT (v 1) (v 3);mapT (v 1) (v 3);
   mapT (v 1) (v 3);mapT (v 1) (v 3);
   mapT (v 0) (v 3);mapT (v 0) (v 3);
   eqm (v 1) (v 3) (v 8) (thenm (v 1) (v 2) (v 3) (v 6) (v 5));
   eqm (v 1) (v 3) (v 9) (thenm (v 1) (v 2) (v 3) (v 7) (v 5));
   eqm (v 1) (v 3) (v 10) (v 8);
   eqm (v 1) (v 3) (v 11) (v 9);
   eqm (v 0) (v 3) (v 12) (thenm (v 0) (v 1) (v 3) (v 4) (v 10));
   eqm (v 0) (v 3) (v 13) (thenm (v 0) (v 1) (v 3) (v 4) (v 11));
   arrv variance side (v 1) (v 2) (v 6) (v 7)].
Local Definition goal variance side :=
  chi_inverse_left_arrow_regrouping_type variance side (v 0) (v 1) (v 2) (v 3)
    (v 4) (v 5) (v 6) (v 7) (v 8) (v 9) (v 10) (v 11) (v 12) (v 13) (v 14) (v 15) (v 16) (v 17) (v 18) (v 19) (v 20).

Definition chi_inverse_left_arrow_regrouping variance side W J E X f p a b A C P Q D F l r l' r' j k z :=
  coh (tel_ctx (parameters variance side))
    (chi_inverse_left_arrow_regrouping_type variance side
      (v 20) (v 19) (v 18) (v 17) (v 16) (v 15) (v 14) (v 13) (v 12) (v 11) (v 10)
      (v 9) (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0))
    [z;k;j;r';l';r;l;F;D;Q;P;C;A;b;a;p;f;X;E;J;W].

Local Lemma coherence variance side : coherent (tel_ctx (parameters variance side))
  (lower_ty (length (parameters variance side)) (goal variance side)).
Proof. apply (coherent_b_sound 44). destruct variance, side; vm_compute; reflexivity. Qed.
Local Lemma empty : derivable [] (j_ctx []).
Proof. eapply derive; [apply r_empty|constructor]. Qed.

Local Lemma context_typed variance side : derivable [] (j_ctx (tel_ctx (parameters variance side))).
Proof.
  destruct variance, side; apply (run_sound [] 50 [] _ empty); vm_compute; reflexivity.
Qed.

Local Lemma formed variance side : derivable [] (j_ty (tel_ctx (parameters variance side))
  (lower_ty (length (parameters variance side)) (goal variance side))).
Proof.
  pose proof (context_typed variance side) as context.
  destruct variance, side; apply (run_at_sound [] 44 60 _ _ context); vm_compute; reflexivity.
Qed.


Theorem chi_inverse_left_arrow_regrouping_typed Σ Γ variance side W J E X f p a b A C P Q D F l r l' r' j k z :
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ J star) ->
  derivable Σ (j_tm Γ E star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ f (mapT W J)) -> derivable Σ (j_tm Γ p (mapT E X)) ->
  derivable Σ (j_tm Γ a (mapT J E)) -> derivable Σ (j_tm Γ b (mapT J E)) ->
  derivable Σ (j_tm Γ A (mapT J X)) -> derivable Σ (j_tm Γ C (mapT J X)) ->
  derivable Σ (j_tm Γ P (mapT J X)) -> derivable Σ (j_tm Γ Q (mapT J X)) ->
  derivable Σ (j_tm Γ D (mapT W X)) -> derivable Σ (j_tm Γ F (mapT W X)) ->
  derivable Σ (j_tm Γ l (eqm J X A (thenm J E X a p))) ->
  derivable Σ (j_tm Γ r (eqm J X C (thenm J E X b p))) ->
  derivable Σ (j_tm Γ l' (eqm J X P A)) -> derivable Σ (j_tm Γ r' (eqm J X Q C)) ->
  derivable Σ (j_tm Γ j (eqm W X D (thenm W J X f P))) ->
  derivable Σ (j_tm Γ k (eqm W X F (thenm W J X f Q))) ->
  derivable Σ (j_tm Γ z (arrv variance side J E a b)) ->
  derivable Σ (j_tm Γ (chi_inverse_left_arrow_regrouping variance side W J E X f p a b A C P Q D F l r l' r' j k z)
    (chi_inverse_left_arrow_regrouping_type variance side W J E X f p a b A C P Q D F l r l' r' j k z)).
Proof.
  intros Wt Jt Et Xt ft pt atype btype At Ct Pt Qt Dt Ft lt rt l't r't jt kt zt.
  set (ctx := tel_ctx (parameters variance side)).
  set (T := chi_inverse_left_arrow_regrouping_type variance side
    (v 20) (v 19) (v 18) (v 17) (v 16) (v 15) (v 14) (v 13) (v 12) (v 11) (v 10)
    (v 9) (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0)).
  assert (matches : T = lower_ty (length (parameters variance side)) (goal variance side)).
  { destruct variance, side; vm_compute; reflexivity. }
  set (args := [z;k;j;r';l';r;l;F;D;Q;P;C;A;b;a;p;f;X;E;J;W]).
  pose proof (derivable_registry_extension [] Σ _ (formed variance side)) as model.
  rewrite <- matches in model.
  change (derivable Σ (j_tm Γ (coh ctx T args)
    (chi_inverse_left_arrow_regrouping_type variance side W J E X f p a b A C P Q D F l r l' r' j k z))).
  replace (chi_inverse_left_arrow_regrouping_type variance side W J E X f p a b A C P Q D F l r l' r' j k z)
    with (T[^args]).
  2: {
    unfold T, chi_inverse_left_arrow_regrouping_type, chi_inverse_left_arrow_before,
      chi_inverse_left_arrow_after, origin, first, second, third, boundary, nested, posted, flat,
      four_endpoint_paths.
    rewrite subst_eqT, !DirectedPostcompositionEquality.move_lift_leg_substitution,
      !UnaryWhiskeringEquations.pre_lift_cell_substitution,
      ?UnaryWhiskeringEquations.post_lift_cell_substitution.
    rewrite ?DirectedPostcompositionEquality.move_lift_leg_substitution,
      ?UnaryWhiskeringEquations.post_lift_cell_substitution.
    rewrite !subst_glue.
    cbn [sub_hom sub_args map]. fold sub.
    rewrite !reverse_map_equality_substitution, !subst_assoc3, !subst_wh.
    destruct variance; cbn [arrv cellT sub_ty tr_ty]; fold sub; now rewrite !subst_thenm.
  }
  apply reflexivity_apply_coherence; [exact model|rewrite matches; apply coherence|].
  apply substitution_iff. split; [exact (Presupposition.type_context _ _ _ model)|].
  unfold args, ctx, parameters.
  apply arguments_ext_iff. split; [|destruct variance, side; exact zt].
  repeat (apply arguments_ext_iff; split; [|assumption]).
  apply arguments_empty_iff. exact (term_context _ _ _ _ Wt).
Qed.
