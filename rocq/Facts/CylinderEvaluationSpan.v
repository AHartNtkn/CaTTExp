(* A directed comparison along the difference of two cylinder comparisons. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CoherenceSound ContractionReflexivityTyping
  CylinderEvaluationPostcomposition DirectedPullbackCylinder Presupposition RunSound
  SubstitutionJudgment TermFormation UnaryArrowTransport.
Import ListNotations.
Local Abbreviation v := var.

Definition cylinder_endpoint_difference W X a A C l L :=
  cylinder_endpoint_chain W X A a C (reverse_map_equality W X a A l) L.

Local Definition move s W X := mv (gap_at s) (cylinder_hom s W X).
Definition cylinder_evaluation_span_type s W X a b A B C D w u l r L R :=
  eqT (cellT s W X C D)
    (move s W X A B C D w (cylinder_endpoint_difference W X a A C l L)
      (cylinder_endpoint_difference W X b B D r R)) u.
Local Definition params s :=
  [star;star;mapT (v 0) (v 1);mapT (v 0) (v 1);mapT (v 0) (v 1);mapT (v 0) (v 1);
   mapT (v 0) (v 1);mapT (v 0) (v 1);
   cellT s (v 0) (v 1) (v 2) (v 3);cellT s (v 0) (v 1) (v 4) (v 5);cellT s (v 0) (v 1) (v 6) (v 7);
   eqm (v 0) (v 1) (v 2) (v 4);eqm (v 0) (v 1) (v 3) (v 5);
   eqm (v 0) (v 1) (v 2) (v 6);eqm (v 0) (v 1) (v 3) (v 7);
   eqT (cellT s (v 0) (v 1) (v 4) (v 5))
     (move s (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 8) (v 11) (v 12)) (v 9);
   eqT (cellT s (v 0) (v 1) (v 6) (v 7))
     (move s (v 0) (v 1) (v 2) (v 3) (v 6) (v 7) (v 8) (v 13) (v 14)) (v 10)].
Local Definition template s :=
  cylinder_evaluation_span_type s (v 16) (v 15) (v 14) (v 13) (v 12) (v 11) (v 10) (v 9)
    (v 7) (v 6) (v 5) (v 4) (v 3) (v 2).
Definition cylinder_evaluation_span s W X a b A B C D z w u l r L R h k :=
  coh (tel_ctx (params s)) (template s) [k;h;R;L;r;l;u;w;z;D;C;B;A;b;a;X;W].

Local Lemma empty_context : derivable [] (j_ctx []).
Proof. eapply derive; [apply r_empty|constructor]. Qed.
Local Lemma template_formed s : derivable [] (j_ty (tel_ctx (params s)) (template s)).
Proof.
  apply (run_sound [] 55 [] _ empty_context).
  destruct s.
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
Qed.

Theorem cylinder_evaluation_span_typed Σ Γ s W X a b A B C D z w u l r L R h k :
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ a (mapT W X)) -> derivable Σ (j_tm Γ b (mapT W X)) ->
  derivable Σ (j_tm Γ A (mapT W X)) -> derivable Σ (j_tm Γ B (mapT W X)) ->
  derivable Σ (j_tm Γ C (mapT W X)) -> derivable Σ (j_tm Γ D (mapT W X)) ->
  derivable Σ (j_tm Γ z (cellT s W X a b)) -> derivable Σ (j_tm Γ w (cellT s W X A B)) ->
  derivable Σ (j_tm Γ u (cellT s W X C D)) ->
  derivable Σ (j_tm Γ l (eqm W X a A)) -> derivable Σ (j_tm Γ r (eqm W X b B)) ->
  derivable Σ (j_tm Γ L (eqm W X a C)) -> derivable Σ (j_tm Γ R (eqm W X b D)) ->
  derivable Σ (j_tm Γ h (eqT (cellT s W X A B) (move s W X a b A B z l r) w)) ->
  derivable Σ (j_tm Γ k (eqT (cellT s W X C D) (move s W X a b C D z L R) u)) ->
  derivable Σ (j_tm Γ (cylinder_evaluation_span s W X a b A B C D z w u l r L R h k)
    (cylinder_evaluation_span_type s W X a b A B C D w u l r L R)).
Proof.
  intros Wt Xt atype btype At Bt Ct Dt zt wt ut lt rt Lt Rt ht kt.
  pose proof (derivable_registry_extension [] Σ _ (template_formed s)) as formed.
  replace (cylinder_evaluation_span_type s W X a b A B C D w u l r L R)
    with ((template s)[^ [k;h;R;L;r;l;u;w;z;D;C;B;A;b;a;X;W]]) by (destruct s; reflexivity).
  apply reflexivity_apply_coherence; [exact formed| |].
  - apply (coherent_b_sound 50). destruct s; vm_compute; reflexivity.
  - apply substitution_iff. split; [exact (type_context _ _ _ formed)|].
    destruct s; repeat (apply arguments_ext_iff; split; [|assumption]);
      apply arguments_empty_iff; exact (term_context _ _ _ _ Wt).
Qed.
