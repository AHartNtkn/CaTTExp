(* Pasting transports along the three paths of a pullback comparison. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CoherenceSound ContractionReflexivityTyping Presupposition
  PullbackLiftTotalArrow RunSound SubstitutionJudgment TermFormation UnaryArrowTransport.
Import ListNotations.
Local Abbreviation v := var.

Local Definition parameters variance s :=
  [star;star; mapT (v 0) (v 1);mapT (v 0) (v 1);mapT (v 0) (v 1);mapT (v 0) (v 1);
   mapT (v 0) (v 1);mapT (v 0) (v 1);mapT (v 0) (v 1);mapT (v 0) (v 1);
   eqm (v 0) (v 1) (v 2) (v 3); eqm (v 0) (v 1) (v 6) (v 7);
   eqm (v 0) (v 1) (v 3) (v 4); eqm (v 0) (v 1) (v 7) (v 8);
   eqm (v 0) (v 1) (v 5) (v 4); eqm (v 0) (v 1) (v 9) (v 8);
   arrv variance s (v 0) (v 1) (v 5) (v 9)].

Definition directed_endpoint_transport_pasting_type variance s W X a b c d A B C D l m n p q r z :=
  let move := PullbackLiftTotalArrow.move_lift_leg variance s W X in
  let step_c := move d D c C (reverse_map_equality W X d c n) (reverse_map_equality W X D C r) z in
  let step_b := move c C b B m q step_c in
  let step_a := move b B a A l p step_b in
  eqT (arrv variance s W X a A) step_a
    (move d D a A (three (mH W X) a b c d l m n) (three (mH W X) A B C D p q r) z).

Local Definition template variance s :=
  directed_endpoint_transport_pasting_type variance s (v 16) (v 15) (v 14) (v 13)
    (v 12) (v 11) (v 10) (v 9) (v 8) (v 7) (v 6) (v 4) (v 2)
    (v 5) (v 3) (v 1) (v 0).

Definition directed_endpoint_transport_pasting variance s W X a b c d A B C D l m n p q r z :=
  coh (tel_ctx (parameters variance s)) (template variance s) [z;r;n;q;m;p;l;D;C;B;A;d;c;b;a;X;W].

Local Lemma empty_context : derivable [] (j_ctx []).
Proof. eapply derive; [apply r_empty|constructor]. Qed.

Theorem directed_endpoint_transport_pasting_typed Σ Γ variance s W X a b c d A B C D l m n p q r z :
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ a (mapT W X)) -> derivable Σ (j_tm Γ b (mapT W X)) ->
  derivable Σ (j_tm Γ c (mapT W X)) -> derivable Σ (j_tm Γ d (mapT W X)) ->
  derivable Σ (j_tm Γ A (mapT W X)) -> derivable Σ (j_tm Γ B (mapT W X)) ->
  derivable Σ (j_tm Γ C (mapT W X)) -> derivable Σ (j_tm Γ D (mapT W X)) ->
  derivable Σ (j_tm Γ l (eqm W X a b)) -> derivable Σ (j_tm Γ m (eqm W X b c)) ->
  derivable Σ (j_tm Γ n (eqm W X d c)) -> derivable Σ (j_tm Γ p (eqm W X A B)) ->
  derivable Σ (j_tm Γ q (eqm W X B C)) -> derivable Σ (j_tm Γ r (eqm W X D C)) ->
  derivable Σ (j_tm Γ z (arrv variance s W X d D)) ->
  derivable Σ (j_tm Γ (directed_endpoint_transport_pasting variance s W X a b c d A B C D l m n p q r z)
    (directed_endpoint_transport_pasting_type variance s W X a b c d A B C D l m n p q r z)).
Proof.
  intros Wt Xt atype bt ct dt At Bt Ct Dt lt mt nt pt qt rt zt.
  set (D0 := tel_ctx (parameters variance s)).
  set (T := template variance s).
  set (args := [z;r;n;q;m;p;l;D;C;B;A;d;c;b;a;X;W]).
  assert (formed : derivable Σ (j_ty D0 T)).
  { change Σ with ([] ++ Σ). apply derivable_registry_extension.
    apply (run_sound [] 45 [] _ empty_context). destruct variance, s; vm_compute; reflexivity. }
  replace (directed_endpoint_transport_pasting_type variance s W X a b c d A B C D l m n p q r z) with (T[^ args])
    by (now destruct variance, s).
  unfold directed_endpoint_transport_pasting.
  apply reflexivity_apply_coherence; [exact formed| |].
  - apply (coherent_b_sound 27). destruct variance, s; vm_compute; reflexivity.
  - apply substitution_iff. split; [exact (type_context _ _ _ formed)|].
    destruct variance, s; repeat (apply arguments_ext_iff; split; [|assumption]);
      apply arguments_empty_iff; exact (term_context _ _ _ _ Wt).
Qed.
