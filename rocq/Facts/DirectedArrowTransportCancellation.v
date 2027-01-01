(* Cancel a shared transport from a directed arrow equality. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CoherenceSound ContractionReflexivityTyping DirectedArrowEquality
  FibrationUnaryWhiskering LaxCommaProjectionTransport LiftArrowTransformEquations Presupposition
  PullbackLiftTotalArrow RestrictedLiftProjection RunSound SubstitutionJudgment TermFormation UnaryArrowTransport.
Import ListNotations.
Local Abbreviation v := var.

Section Undo.
Context (v : sign) (s : side) (W X a b A B l r z : tm).
Local Definition round_trip_move := PullbackLiftTotalArrow.move_lift_leg v s W X.
Local Definition round_trip_lrev := reverse_map_equality W X A a l.
Local Definition round_trip_rrev := reverse_map_equality W X B b r.
Definition transport_cancel_round_trip :=
  round_trip_move A B a b round_trip_lrev round_trip_rrev (round_trip_move a b A B l r z).
Definition transport_cancel_round_trip_type :=
  eqT (arrv v s W X a b) transport_cancel_round_trip z.
End Undo.

Local Definition parameters variance side :=
  [star;star;mapT (v 0) (v 1);mapT (v 0) (v 1);mapT (v 0) (v 1);mapT (v 0) (v 1);
   eqm (v 0) (v 1) (v 4) (v 2);eqm (v 0) (v 1) (v 5) (v 3);
   arrv variance side (v 0) (v 1) (v 2) (v 3)].
Local Definition goal variance side :=
  transport_cancel_round_trip_type variance side (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8).
Definition transport_cancel variance side W X a b A B l r z :=
  gencoh (parameters variance side) (goal variance side) [W;X;a;b;A;B;l;r;z].

Local Lemma empty : derivable [] (j_ctx []).
Proof. eapply derive; [apply r_empty|constructor]. Qed.
Local Lemma model variance side :
  derivable [] (j_ty (tel_ctx (parameters variance side)) (lower_ty 9 (goal variance side))).
Proof. destruct variance, side; apply (run_sound [] 45 [] _ empty); vm_compute; reflexivity. Qed.
Local Lemma coherence variance side :
  coherent (tel_ctx (parameters variance side)) (lower_ty 9 (goal variance side)).
Proof. apply (coherent_b_sound 40). destruct variance, side; vm_compute; reflexivity. Qed.

Theorem transport_cancel_typed Σ Γ variance side W X a b A B l r z :
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ a (mapT W X)) -> derivable Σ (j_tm Γ b (mapT W X)) ->
  derivable Σ (j_tm Γ A (mapT W X)) -> derivable Σ (j_tm Γ B (mapT W X)) ->
  derivable Σ (j_tm Γ l (eqm W X A a)) -> derivable Σ (j_tm Γ r (eqm W X B b)) ->
  derivable Σ (j_tm Γ z (arrv variance side W X a b)) ->
  derivable Σ (j_tm Γ (transport_cancel variance side W X a b A B l r z)
    (transport_cancel_round_trip_type variance side W X a b A B l r z)).
Proof.
  intros Wt Xt atype bt At Bt lt rt zt.
  set (D := tel_ctx (parameters variance side)).
  set (T := lower_ty 9 (goal variance side)).
  set (args := [z;r;l;B;A;b;a;X;W]).
  pose proof (derivable_registry_extension [] Σ _ (model variance side)) as formed.
  change (derivable Σ (j_tm Γ (coh D T args) (transport_cancel_round_trip_type variance side W X a b A B l r z))).
  replace (transport_cancel_round_trip_type variance side W X a b A B l r z) with (T[^args])
    by (destruct variance, side; reflexivity).
  apply reflexivity_apply_coherence; [exact formed|apply coherence|].
  apply substitution_iff. split; [exact (Presupposition.type_context _ _ _ formed)|].
  unfold D, args, parameters.
  apply arguments_ext_iff. split; [|destruct variance, side; exact zt].
  repeat (apply arguments_ext_iff; split; [|assumption]).
  apply arguments_empty_iff. exact (term_context _ _ _ _ Wt).
Qed.

Section Cancel.
Context (v : sign) (s : side) (W X a b A B l r z w h : tm).
Local Definition move := PullbackLiftTotalArrow.move_lift_leg v s W X.
Local Definition lrev := reverse_map_equality W X A a l.
Local Definition rrev := reverse_map_equality W X B b r.
Local Definition mapped u := move a b A B l r u.
Local Definition undo u := transport_cancel_round_trip v s W X a b A B l r u.
Local Definition lift_eq :=
  lift_transport_arrow_equation v s W X A B a b lrev rrev (mapped z) (mapped w) h.

Definition directed_arrow_transport_cancellation :=
  directed_arrow_equality_chain v s W X a b z (undo z) w
    (directed_arrow_equality_reverse v s W X a b (undo z) z (transport_cancel v s W X a b A B l r z))
    (directed_arrow_equality_chain v s W X a b (undo z) (undo w) w
      lift_eq (transport_cancel v s W X a b A B l r w)).

Theorem directed_arrow_transport_cancellation_typed Σ Γ :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ a (mapT W X)) -> derivable Σ (j_tm Γ b (mapT W X)) ->
  derivable Σ (j_tm Γ A (mapT W X)) -> derivable Σ (j_tm Γ B (mapT W X)) ->
  derivable Σ (j_tm Γ l (eqm W X A a)) -> derivable Σ (j_tm Γ r (eqm W X B b)) ->
  derivable Σ (j_tm Γ z (arrv v s W X a b)) -> derivable Σ (j_tm Γ w (arrv v s W X a b)) ->
  derivable Σ (j_tm Γ h (eqT (arrv v s W X A B) (mapped z) (mapped w))) ->
  derivable Σ (j_tm Γ directed_arrow_transport_cancellation (eqT (arrv v s W X a b) z w)).
Proof.
  intros checked Wt Xt atype bt At Bt lt rt zt wt ht.
  pose proof (reverse_map_equality_typed _ _ _ _ _ _ _ Wt Xt At atype lt) as lrev_t.
  pose proof (reverse_map_equality_typed _ _ _ _ _ _ _ Wt Xt Bt bt rt) as rrev_t.
  pose proof (lift_transport_arrow_equation_typed Σ Γ v s W X A B a b lrev rrev (mapped z) (mapped w) h
    checked Wt Xt At Bt atype bt lrev_t rrev_t ht) as lifted.
  pose proof (transport_cancel_typed Σ Γ v s W X a b A B l r z Wt Xt atype bt At Bt lt rt zt) as uncancel_z.
  pose proof (transport_cancel_typed Σ Γ v s W X a b A B l r w Wt Xt atype bt At Bt lt rt wt) as uncancel_w.
  destruct (LaxCommaProjectionTransport.directed_equality_endpoints Σ Γ v s W X a b (undo z) z _
    checked uncancel_z) as [undo_zt _].
  pose proof (directed_arrow_refl_typed Σ Γ v s W X a b (undo z) checked undo_zt) as id.
  pose proof (LaxCommaProjectionTransport.chain_typed Σ Γ v s W X a b (undo z) z (undo z) _ _
    Wt Xt atype bt undo_zt zt undo_zt uncancel_z id) as rev_z.
  pose proof (RestrictedLiftProjection.chain_typed_from_equations v s W Σ Γ X a b
    (undo z) (undo w) w _ _ checked Wt Xt atype bt lifted uncancel_w) as prefix.
  exact (RestrictedLiftProjection.chain_typed_from_equations v s W Σ Γ X a b
    z (undo z) w _ _ checked Wt Xt atype bt rev_z prefix).
Qed.
End Cancel.
