(* Read the inverse-left square in the same right base cone used by the inverse arrow agreement. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CoherenceSound ContractionReflexivityTyping CylinderEvaluationPostcomposition
  InverseReadback Presupposition RunSound SubstitutionJudgment TermFormation UnaryArrowTransport.
Import ListNotations.
Local Abbreviation v := var.
Local Definition chain := cylinder_endpoint_chain.
Local Definition reverse := reverse_map_equality.
Local Definition post W X Y a b f h := term (postc (Cel (Hm W X a b) h) Y f).
Section Base.
Context (W J H B a b f projection base at_left at_right square triangle lb rb : tm).
Local Definition af := thenm W J H a f.
Local Definition bf := thenm W J H b f.
Local Definition a_left := thenm W J B a at_left.
Local Definition b_left := thenm W J B b at_left.
Local Definition fbase := thenm J H B f base.
Local Definition nested := thenm W J B a fbase.
Local Definition af_base := thenm W H B af base.
Local Definition projection_base := thenm W H B projection base.
Local Definition projected_return := chain W H af bf projection (post W J H a b f square) triangle.
Definition inverse_base_return_from_projected :=
  chain W B a_left af_base at_right
    (chain W B a_left nested af_base
      (reverse W B nested a_left (wh W J B a fbase at_left lb))
      (reverse W B af_base nested (assoc3 W J H B a f base)))
    (chain W B af_base projection_base at_right (post W H B af projection base projected_return) rb).
Definition inverse_base_return_from_agreement :=
  chain W B a_left b_left at_right (post W J B a b at_left square)
    (chi_base_triangle_pasting W J H B b f projection base at_left at_right triangle lb rb).
Definition inverse_base_return_pasting_type :=
  eqq W B a_left at_right inverse_base_return_from_projected inverse_base_return_from_agreement.
End Base.
Local Definition parameters :=
  [star;star;star;star; mapT (v 0) (v 1); mapT (v 0) (v 1); mapT (v 1) (v 2); mapT (v 0) (v 2);
    mapT (v 2) (v 3); mapT (v 1) (v 3); mapT (v 0) (v 3);
    eqm (v 0) (v 1) (v 4) (v 5);
    eqm (v 0) (v 2) (thenm (v 0) (v 1) (v 2) (v 5) (v 6)) (v 7);
    eqm (v 1) (v 3) (thenm (v 1) (v 2) (v 3) (v 6) (v 8)) (v 9);
    eqm (v 0) (v 3) (thenm (v 0) (v 2) (v 3) (v 7) (v 8)) (v 10)].
Definition inverse_base_return_pasting W J H B a b f projection base at_left at_right square triangle lb rb :=
  gencoh parameters (inverse_base_return_pasting_type (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7)
    (v 8) (v 9) (v 10) (v 11) (v 12) (v 13) (v 14))
    [W;J;H;B;a;b;f;projection;base;at_left;at_right;square;triangle;lb;rb].

Theorem inverse_base_return_pasting_typed Σ Γ W J H B a b f projection base at_left at_right square triangle lb rb :
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ J star) ->
  derivable Σ (j_tm Γ H star) -> derivable Σ (j_tm Γ B star) ->
  derivable Σ (j_tm Γ a (mapT W J)) -> derivable Σ (j_tm Γ b (mapT W J)) ->
  derivable Σ (j_tm Γ f (mapT J H)) -> derivable Σ (j_tm Γ projection (mapT W H)) ->
  derivable Σ (j_tm Γ base (mapT H B)) -> derivable Σ (j_tm Γ at_left (mapT J B)) ->
  derivable Σ (j_tm Γ at_right (mapT W B)) ->
  derivable Σ (j_tm Γ square (eqm W J a b)) ->
  derivable Σ (j_tm Γ triangle (eqm W H (thenm W J H b f) projection)) ->
  derivable Σ (j_tm Γ lb (eqm J B (thenm J H B f base) at_left)) ->
  derivable Σ (j_tm Γ rb (eqm W B (thenm W H B projection base) at_right)) ->
  derivable Σ (j_tm Γ (inverse_base_return_pasting W J H B a b f projection base at_left at_right square triangle lb rb)
    (inverse_base_return_pasting_type W J H B a b f projection base at_left at_right square triangle lb rb)).
Proof.
  intros Wt Jt Ht Bt atype btype ft projection_t base_t left_t right_t square_t triangle_t lbt rbt.
  set (D0 := tel_ctx parameters).
  set (C0 := inverse_base_return_pasting_type (v 14) (v 13) (v 12) (v 11) (v 10) (v 9) (v 8) (v 7)
    (v 6) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0)).
  set (args := [rb;lb;triangle;square;at_right;at_left;base;projection;f;b;a;B;H;J;W]).
  assert (formed : derivable Σ (j_ty D0 C0)).
  { change Σ with ([] ++ Σ). apply derivable_registry_extension.
    apply (run_sound [] 45 []); [eapply derive; [apply r_empty|apply Forall_nil]|].
    vm_compute. reflexivity. }
  let goal_type := lazymatch goal with |- ?goal_type => goal_type end in
  replace goal_type with (derivable Σ (j_tm Γ (coh D0 C0 args) (C0[^ args]))) by (lazy; reflexivity).
  apply reflexivity_apply_coherence; [exact formed|apply (coherent_b_sound 38); vm_compute; reflexivity|].
  apply substitution_iff; split; [exact (type_context _ _ _ formed)|].
  repeat (apply arguments_ext_iff; split; [|assumption]).
  apply arguments_empty_iff. exact (term_context _ _ _ _ Wt).
Qed.
