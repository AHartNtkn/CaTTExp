(* Reassociate the actual inverse projected return into the whiskered restricted return. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CoherenceSound ContractionReflexivityTyping CylinderEvaluationPostcomposition
  InverseReadback Presupposition RunSound SubstitutionJudgment TermFormation.
Import ListNotations.
Local Abbreviation v := var.
Local Definition chain := cylinder_endpoint_chain.
Local Definition post W X B a b p h := term (postc (Cel (Hm W X a b) h) B p).

Section Return.
Context (W H Q J X projected into back f k target align beta : tm).
Local Definition projected_into := thenm W H Q projected into.
Local Definition inverse := thenm W Q J projected_into back.
Local Definition restricted := thenm H Q J into back.
Local Definition associated := thenm W H J projected restricted.
Local Definition restricted_comp := thenm H J X restricted f.
Local Definition first := thenm W J X inverse f.
Local Definition second := thenm W J X associated f.
Local Definition third := thenm W H X projected restricted_comp.
Local Definition fourth := thenm W H X projected k.
Local Definition from_restricted :=
  chain H X restricted_comp (thenm H Q X into (thenm Q J X back f)) k (assoc3 H Q J X into back f) align.
Local Definition prefix :=
  chain W X first second third
    (post W J X inverse associated f (assoc3 W H Q J projected into back))
    (assoc3 W H J X projected restricted f).
Local Definition suffix :=
  chain W X third fourth target (wh W H X projected restricted_comp k from_restricted) beta.
Definition inverse_projected_restricted_return := chain W X first third target prefix suffix.
Definition inverse_projected_return_coherence_type :=
  eqq W X first target
    (inverse_projected_readback W H Q J X projected into back f k target align beta)
    inverse_projected_restricted_return.
End Return.

Local Definition parameters :=
  [star; star; star; star; star; mapT (v 0) (v 1); mapT (v 1) (v 2);
    mapT (v 2) (v 3); mapT (v 3) (v 4); mapT (v 1) (v 4); mapT (v 0) (v 4);
    eqm (v 1) (v 4) (thenm (v 1) (v 2) (v 4) (v 6) (thenm (v 2) (v 3) (v 4) (v 7) (v 8))) (v 9);
    eqm (v 0) (v 4) (thenm (v 0) (v 1) (v 4) (v 5) (v 9)) (v 10)].

Definition inverse_projected_return_coherence W H Q J X projected into back f k target align beta :=
  gencoh parameters
    (inverse_projected_return_coherence_type (v 0) (v 1) (v 2) (v 3) (v 4) (v 5)
      (v 6) (v 7) (v 8) (v 9) (v 10) (v 11) (v 12))
    [W;H;Q;J;X;projected;into;back;f;k;target;align;beta].

Theorem inverse_projected_return_coherence_typed Σ Γ W H Q J X projected into back f k target align beta :
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ H star) -> derivable Σ (j_tm Γ Q star) ->
  derivable Σ (j_tm Γ J star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ projected (mapT W H)) -> derivable Σ (j_tm Γ into (mapT H Q)) ->
  derivable Σ (j_tm Γ back (mapT Q J)) -> derivable Σ (j_tm Γ f (mapT J X)) ->
  derivable Σ (j_tm Γ k (mapT H X)) -> derivable Σ (j_tm Γ target (mapT W X)) ->
  derivable Σ (j_tm Γ align (eqm H X (thenm H Q X into (thenm Q J X back f)) k)) ->
  derivable Σ (j_tm Γ beta (eqm W X (thenm W H X projected k) target)) ->
  derivable Σ (j_tm Γ (inverse_projected_return_coherence W H Q J X projected into back f k target align beta)
    (inverse_projected_return_coherence_type W H Q J X projected into back f k target align beta)).
Proof.
  intros Wt Ht Qt Jt Xt projected_t into_t back_t ft kt target_t align_t beta_t.
  set (D := tel_ctx parameters).
  set (C := inverse_projected_return_coherence_type (v 12) (v 11) (v 10) (v 9) (v 8) (v 7)
    (v 6) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0)).
  set (args := [beta;align;target;k;f;back;into;projected;X;J;Q;H;W]).
  assert (formed : derivable Σ (j_ty D C)).
  { change Σ with ([] ++ Σ). apply derivable_registry_extension.
    apply (run_sound [] 40 []); [eapply derive; [apply r_empty|apply Forall_nil]|].
    vm_compute. reflexivity. }
  change (derivable Σ (j_tm Γ (coh D C args) (C[^ args]))).
  apply reflexivity_apply_coherence; [exact formed|apply (coherent_b_sound 32); vm_compute; reflexivity|].
  apply substitution_iff. split; [exact (type_context _ _ _ formed)|].
  repeat (apply arguments_ext_iff; split; [|assumption]).
  apply arguments_empty_iff. exact (term_context _ _ _ _ Wt).
Qed.
