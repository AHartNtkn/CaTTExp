(* Push the unit of the restricted inverse return inside the forward whiskering. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CoherenceSound ContractionReflexivityTyping CylinderEvaluationPostcomposition
  Presupposition RunSound SubstitutionJudgment TermFormation UnaryArrowTransport.
Import ListNotations.
Local Abbreviation v := var.
Local Definition chain := cylinder_endpoint_chain.

Section Return.
Context (A B D f q pK start final h u alpha : tm).
Local Definition I := id_ob D.
Local Definition f_q := thenm A B D f q.
Local Definition q_I := thenm B D D q I.
Local Definition f_qI := thenm A B D f q_I.
Local Definition fq_I := thenm A D D f_q I.
Local Definition f_pK := thenm A B D f pK.
Local Definition as_read :=
  chain A D start fq_I final
    (chain A D start f_qI fq_I
      (chain A D start f_pK f_qI h (wh A B D f pK q_I u))
      (reverse_map_equality A D fq_I f_qI (assoc3 A B D D f q I)))
    (chain A D fq_I f_q final (unit_r A D f_q) alpha).
Definition prefixed_projected_inverse_unit_route :=
  chain A D start f_q final
    (chain A D start f_pK f_q h (wh A B D f pK q (chain B D pK q_I q u (unit_r B D q)))) alpha.
Definition prefixed_projected_inverse_unit_type :=
  eqq A D start final as_read prefixed_projected_inverse_unit_route.
End Return.

Local Definition parameters :=
  [star;star;star;mapT (v 0) (v 1);mapT (v 1) (v 2);mapT (v 1) (v 2);
    mapT (v 0) (v 2);mapT (v 0) (v 2);
    eqm (v 0) (v 2) (v 6) (thenm (v 0) (v 1) (v 2) (v 3) (v 5));
    eqm (v 1) (v 2) (v 5) (thenm (v 1) (v 2) (v 2) (v 4) (id_ob (v 2)));
    eqm (v 0) (v 2) (thenm (v 0) (v 1) (v 2) (v 3) (v 4)) (v 7)].
Definition prefixed_projected_inverse_unit A B D f q pK start final h u alpha :=
  gencoh parameters
    (prefixed_projected_inverse_unit_type (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) (v 9) (v 10))
    [A;B;D;f;q;pK;start;final;h;u;alpha].

Theorem prefixed_projected_inverse_unit_typed Σ Γ A B D f q pK start final h u alpha :
  derivable Σ (j_tm Γ A star) -> derivable Σ (j_tm Γ B star) -> derivable Σ (j_tm Γ D star) ->
  derivable Σ (j_tm Γ f (mapT A B)) -> derivable Σ (j_tm Γ q (mapT B D)) ->
  derivable Σ (j_tm Γ pK (mapT B D)) ->
  derivable Σ (j_tm Γ start (mapT A D)) -> derivable Σ (j_tm Γ final (mapT A D)) ->
  derivable Σ (j_tm Γ h (eqm A D start (thenm A B D f pK))) ->
  derivable Σ (j_tm Γ u (eqm B D pK (thenm B D D q (id_ob D)))) ->
  derivable Σ (j_tm Γ alpha (eqm A D (thenm A B D f q) final)) ->
  derivable Σ (j_tm Γ (prefixed_projected_inverse_unit A B D f q pK start final h u alpha)
    (prefixed_projected_inverse_unit_type A B D f q pK start final h u alpha)).
Proof.
  intros At Bt Dt ft qt pKt start_t final_t ht ut alphat.
  set (D0 := tel_ctx parameters).
  set (C0 := prefixed_projected_inverse_unit_type (v 10) (v 9) (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0)).
  set (args := [alpha;u;h;final;start;pK;q;f;D;B;A]).
  assert (formed : derivable Σ (j_ty D0 C0)).
  { change Σ with ([] ++ Σ). apply derivable_registry_extension.
    apply (run_sound [] 45 []); [eapply derive; [apply r_empty|apply Forall_nil]|].
    vm_compute. reflexivity. }
  let goal_type := lazymatch goal with |- ?goal_type => goal_type end in
  replace goal_type with (derivable Σ (j_tm Γ (coh D0 C0 args) (C0[^ args]))) by (lazy; reflexivity).
  apply reflexivity_apply_coherence; [exact formed|apply (coherent_b_sound 38); vm_compute; reflexivity|].
  apply substitution_iff; split; [exact (type_context _ _ _ formed)|].
  repeat (apply arguments_ext_iff; split; [|assumption]).
  apply arguments_empty_iff. exact (term_context _ _ _ _ At).
Qed.
