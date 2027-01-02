(* Recover a unary path from a square by cancelling its source normalization. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CanonicalCylinderPostcomposition CylinderEvaluationPostcomposition PullbackConeComparison
  CoherenceSound ContractionReflexivityTyping Presupposition RunSound SubstitutionJudgment TermFormation UnaryArrowTransport UnaryPathAlgebra.
Import ListNotations.
Local Abbreviation v := var.
Local Definition chain := cylinder_endpoint_chain.

Local Definition cancel_inverse_prefix_parameters :=
  [star; star; mapT (v 0) (v 1); mapT (v 0) (v 1); mapT (v 0) (v 1);
    eqm (v 0) (v 1) (v 2) (v 3); eqm (v 0) (v 1) (v 3) (v 4)].
Local Definition cancel_inverse_prefix W X a b c p q :=
  gencoh cancel_inverse_prefix_parameters
    (eqq (v 0) (v 1) (v 3) (v 4)
      (chain (v 0) (v 1) (v 3) (v 2) (v 4) (reverse_map_equality (v 0) (v 1) (v 2) (v 3) (v 5))
        (chain (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6))) (v 6))
    [W;X;a;b;c;p;q].
Local Lemma cancel_inverse_prefix_typed Σ Γ W X a b c p q :
  derivable Σ (j_tm Γ W star) ->
  derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ a (mapT W X)) ->
  derivable Σ (j_tm Γ b (mapT W X)) ->
  derivable Σ (j_tm Γ c (mapT W X)) ->
  derivable Σ (j_tm Γ p (eqm W X a b)) ->
  derivable Σ (j_tm Γ q (eqm W X b c)) ->
  derivable Σ (j_tm Γ (cancel_inverse_prefix W X a b c p q)
    (eqq W X b c (chain W X b a c (reverse_map_equality W X a b p) (chain W X a b c p q)) q)).
Proof.
  intros typed_W typed_X typed_a typed_b typed_c typed_p typed_q.
  set (D := tel_ctx cancel_inverse_prefix_parameters).
  set (C := eqq (v 6) (v 5) (v 3) (v 2)
    (chain (v 6) (v 5) (v 3) (v 4) (v 2) (reverse_map_equality (v 6) (v 5) (v 4) (v 3) (v 1))
      (chain (v 6) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0))) (v 0)).
  set (args := [q;p;c;b;a;X;W]).
  assert (formed : derivable Σ (j_ty D C)).
  { change Σ with ([] ++ Σ). apply derivable_registry_extension.
    apply (run_sound [] 35 []); [eapply derive; [apply r_empty|apply Forall_nil]|].
    vm_compute. reflexivity. }
  let goal_type := lazymatch goal with |- ?goal_type => goal_type end in
  replace goal_type with (derivable Σ (j_tm Γ (coh D C args) (C[^ args]))) by (lazy; reflexivity).
  apply reflexivity_apply_coherence; [exact formed|apply (coherent_b_sound 27); vm_compute; reflexivity|].
  apply substitution_iff. split; [exact (type_context _ _ _ formed)|].
  repeat (apply arguments_ext_iff; split; [|assumption]).
  apply arguments_empty_iff. exact (term_context _ _ _ _ typed_W).
Qed.

Definition unary_path_unrebase_route W X n a b d first other last :=
  chain W X a n d (reverse_map_equality W X n a first)
    (chain W X n b d other last).

Definition unary_path_unrebase_type W X n a b d first original other last :=
  eqq W X a d original (unary_path_unrebase_route W X n a b d first other last).

Definition unary_path_unrebase W X n a b d first original other last comparison :=
  let from := chain W X n a d first original in
  let into := chain W X n b d other last in
  let reverse := reverse_map_equality W X n a first in
  let loop := chain W X a n d reverse from in
  let target := chain W X a n d reverse into in
  PullbackConeComparison.square_chain W X a d original loop target
    (unary_path_comparison_reverse W X a d loop original (cancel_inverse_prefix W X n a d first original))
    (unary_path_tail_congruence W X a n d reverse from into comparison).

Theorem unary_path_unrebase_typed Σ Γ W X n a b d first original other last comparison :
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ n (mapT W X)) -> derivable Σ (j_tm Γ a (mapT W X)) ->
  derivable Σ (j_tm Γ b (mapT W X)) -> derivable Σ (j_tm Γ d (mapT W X)) ->
  derivable Σ (j_tm Γ first (eqm W X n a)) -> derivable Σ (j_tm Γ original (eqm W X a d)) ->
  derivable Σ (j_tm Γ other (eqm W X n b)) -> derivable Σ (j_tm Γ last (eqm W X b d)) ->
  derivable Σ (j_tm Γ comparison (eqq W X n d (chain W X n a d first original) (chain W X n b d other last))) ->
  derivable Σ (j_tm Γ (unary_path_unrebase W X n a b d first original other last comparison)
    (unary_path_unrebase_type W X n a b d first original other last)).
Proof.
  intros Wt Xt nt atype bt dt ft ot yt lt ht.
  pose proof (cylinder_endpoint_chain_typed Σ Γ W X _ _ _ _ _ Wt Xt nt atype dt ft ot) as from_t.
  pose proof (cylinder_endpoint_chain_typed Σ Γ W X _ _ _ _ _ Wt Xt nt bt dt yt lt) as into_t.
  pose proof (reverse_map_equality_typed Σ Γ W X n a first Wt Xt nt atype ft) as reverse_t.
  pose proof (cylinder_endpoint_chain_typed Σ Γ W X _ _ _ _ _ Wt Xt atype nt dt reverse_t from_t) as loop_t.
  pose proof (cylinder_endpoint_chain_typed Σ Γ W X _ _ _ _ _ Wt Xt atype nt dt reverse_t into_t) as target_t.
  pose proof (cancel_inverse_prefix_typed Σ Γ W X n a d first original Wt Xt nt atype dt ft ot) as cancel_t.
  pose proof (unary_path_comparison_reverse_typed Σ Γ W X a d _ _ _ Wt Xt atype dt loop_t ot cancel_t) as insert_t.
  pose proof (unary_path_tail_congruence_typed Σ Γ W X _ _ _ _ _ _ _ Wt Xt atype nt dt
    reverse_t from_t into_t ht) as change_t.
  exact (PullbackConeComparison.square_chain_typed Σ Γ W X a d _ _ _ _ _
    Wt Xt atype dt ot loop_t target_t insert_t change_t).
Qed.

Definition unary_path_compare_suffix W X n a d first p q comparison :=
  let route := unary_path_unrebase_route W X n a a d first first q in
  PullbackConeComparison.square_chain W X a d p route q
    (unary_path_unrebase W X n a a d first p first q comparison)
    (cancel_inverse_prefix W X n a d first q).

Theorem unary_path_compare_suffix_typed Σ Γ W X n a d first p q comparison :
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ n (mapT W X)) -> derivable Σ (j_tm Γ a (mapT W X)) ->
  derivable Σ (j_tm Γ d (mapT W X)) ->
  derivable Σ (j_tm Γ first (eqm W X n a)) ->
  derivable Σ (j_tm Γ p (eqm W X a d)) -> derivable Σ (j_tm Γ q (eqm W X a d)) ->
  derivable Σ (j_tm Γ comparison (eqq W X n d (chain W X n a d first p) (chain W X n a d first q))) ->
  derivable Σ (j_tm Γ (unary_path_compare_suffix W X n a d first p q comparison) (eqq W X a d p q)).
Proof.
  intros Wt Xt nt atype dt ft pt qt same_t.
  pose proof (unary_path_unrebase_typed Σ Γ W X n a a d first p first q comparison
    Wt Xt nt atype atype dt ft pt ft qt same_t) as remove_t.
  pose proof (cancel_inverse_prefix_typed Σ Γ W X n a d first q Wt Xt nt atype dt ft qt) as cancel_t.
  pose proof (reverse_map_equality_typed Σ Γ W X n a first Wt Xt nt atype ft) as reverse_t.
  pose proof (cylinder_endpoint_chain_typed _ _ _ _ _ _ _ _ _ Wt Xt nt atype dt ft qt) as fq_t.
  pose proof (cylinder_endpoint_chain_typed _ _ _ _ _ _ _ _ _ Wt Xt atype nt dt reverse_t fq_t) as route_t.
  exact (PullbackConeComparison.square_chain_typed _ _ _ _ _ _ _ _ _ _ _
    Wt Xt atype dt pt route_t qt remove_t cancel_t).
Qed.
