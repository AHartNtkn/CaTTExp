(* Pasting the projections of the two comparisons from a pullback cone's center. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CoherenceSound ContractionReflexivityTyping Presupposition PullbackConeComparison ResultTypeFormation RunSound
  SubstitutionJudgment TermFormation UnaryArrowTransport UnaryMapEquations.
Import ListNotations.
Local Abbreviation v := var.

Local Definition on W U S p k := thenm W U S k p.
Local Definition post_path W U S p k k' h := term (postc (Cel (Hm W U k k') h) S p).

Definition endpoint_projection_expected W S c u v' b k :=
  unary_map_span W S v' c u (reverse_map_equality W S c v' b) (reverse_map_equality W S u v' k).

Local Definition post_parameters :=
  [star; star; star; mapT (v 1) (v 2); mapT (v 0) (v 1); mapT (v 0) (v 1); mapT (v 0) (v 1);
   eqm (v 0) (v 1) (v 4) (v 5); eqm (v 0) (v 1) (v 4) (v 6)].

Local Definition post_span W U S p c u v' h l :=
  unary_map_span W S (on W U S p c) (on W U S p u) (on W U S p v')
    (post_path W U S p c u h) (post_path W U S p c v' l).

Local Definition post_span_type W U S p c u v' h l :=
  eqq W S (on W U S p u) (on W U S p v')
    (post_path W U S p u v' (unary_map_span W U c u v' h l)) (post_span W U S p c u v' h l).

Local Definition post_span_comparison W U S p c u v' h l :=
  gencoh post_parameters
    (post_span_type (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8)) [W; U; S; p; c; u; v'; h; l].

Local Definition cancel_parameters :=
  [star; star; mapT (v 0) (v 1); mapT (v 0) (v 1); mapT (v 0) (v 1);
   eqm (v 0) (v 1) (v 2) (v 3); eqm (v 0) (v 1) (v 2) (v 4);
   eqm (v 0) (v 1) (v 2) (v 4); eqm (v 0) (v 1) (v 3) (v 4);
   eqq (v 0) (v 1) (v 2) (v 4) (v 6) (v 7);
   eqq (v 0) (v 1) (v 2) (v 3) (v 5) (endpoint_projection_expected (v 0) (v 1) (v 2) (v 3) (v 4) (v 7) (v 8))].

Local Definition cancel_type W S c u v' h l k := eqq W S u v' (unary_map_span W S c u v' h l) k.
Local Definition cancel_comparison W S c u v' h l b k l_eq h_eq :=
  gencoh cancel_parameters (cancel_type (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 8))
    [W; S; c; u; v'; h; l; b; k; l_eq; h_eq].

Local Lemma empty_context : derivable [] (j_ctx []).
Proof. eapply derive; [apply r_empty|constructor]. Qed.

Local Lemma post_span_comparison_typed Sigma Gamma W U S p c u v' h l :
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma U star) -> derivable Sigma (j_tm Gamma S star) ->
  derivable Sigma (j_tm Gamma p (mapT U S)) ->
  derivable Sigma (j_tm Gamma c (mapT W U)) -> derivable Sigma (j_tm Gamma u (mapT W U)) ->
  derivable Sigma (j_tm Gamma v' (mapT W U)) ->
  derivable Sigma (j_tm Gamma h (eqm W U c u)) -> derivable Sigma (j_tm Gamma l (eqm W U c v')) ->
  derivable Sigma (j_tm Gamma (post_span_comparison W U S p c u v' h l) (post_span_type W U S p c u v' h l)).
Proof.
  intros W_type U_type S_type p_type c_type u_type v_type h_type l_type.
  set (D := tel_ctx post_parameters).
  set (C := post_span_type (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0)).
  set (args := [l; h; v'; u; c; p; S; U; W]).
  assert (formed : derivable Sigma (j_ty D C)).
  { change Sigma with ([] ++ Sigma). apply derivable_registry_extension.
    apply (run_sound [] 36 [] _ empty_context). vm_compute. reflexivity. }
  unfold post_span_comparison.
  replace (post_span_type W U S p c u v' h l) with (C[^ args])
    by exact (eq_refl (C[^ args])).
  change (derivable Sigma (j_tm Gamma (coh D C args) (C[^ args]))).
  apply reflexivity_apply_coherence; [exact formed| |].
  - apply (coherent_b_sound 25). vm_compute. reflexivity.
  - apply substitution_iff. split; [exact (@type_context _ _ _ formed)|].
    repeat (apply arguments_ext_iff; split; [|assumption]).
    apply arguments_empty_iff. exact (@term_context _ _ _ _ W_type).
Qed.

Local Lemma cancel_comparison_typed Sigma Gamma W S c u v' h l b k l_eq h_eq :
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma S star) ->
  derivable Sigma (j_tm Gamma c (mapT W S)) -> derivable Sigma (j_tm Gamma u (mapT W S)) ->
  derivable Sigma (j_tm Gamma v' (mapT W S)) ->
  derivable Sigma (j_tm Gamma h (eqm W S c u)) -> derivable Sigma (j_tm Gamma l (eqm W S c v')) ->
  derivable Sigma (j_tm Gamma b (eqm W S c v')) -> derivable Sigma (j_tm Gamma k (eqm W S u v')) ->
  derivable Sigma (j_tm Gamma l_eq (eqq W S c v' l b)) ->
  derivable Sigma (j_tm Gamma h_eq (eqq W S c u h (endpoint_projection_expected W S c u v' b k))) ->
  derivable Sigma (j_tm Gamma (cancel_comparison W S c u v' h l b k l_eq h_eq) (cancel_type W S c u v' h l k)).
Proof.
  intros W_type S_type c_type u_type v_type h_type l_type b_type k_type l_eq_type h_eq_type.
  set (D := tel_ctx cancel_parameters).
  set (C := cancel_type (v 10) (v 9) (v 8) (v 7) (v 6) (v 5) (v 4) (v 2)).
  set (args := [h_eq; l_eq; k; b; l; h; v'; u; c; S; W]).
  assert (formed : derivable Sigma (j_ty D C)).
  { change Sigma with ([] ++ Sigma). apply derivable_registry_extension.
    apply (run_sound [] 36 [] _ empty_context). vm_compute. reflexivity. }
  unfold cancel_comparison.
  replace (cancel_type W S c u v' h l k) with (C[^ args])
    by exact (eq_refl (C[^ args])).
  change (derivable Sigma (j_tm Gamma (coh D C args) (C[^ args]))).
  apply reflexivity_apply_coherence; [exact formed| |].
  - apply (coherent_b_sound 25). vm_compute. reflexivity.
  - apply substitution_iff. split; [exact (@type_context _ _ _ formed)|].
    repeat (apply arguments_ext_iff; split; [|assumption]).
    apply arguments_empty_iff. exact (@term_context _ _ _ _ W_type).
Qed.

Definition endpoint_projection_pasting_type W U S p c u v' h l k :=
  eqq W S (on W U S p u) (on W U S p v')
    (post_path W U S p u v' (unary_map_span W U c u v' h l)) k.

Definition endpoint_projection_pasting W U S p c u v' h l b k l_eq h_eq :=
  PullbackConeComparison.square_chain W S (on W U S p u) (on W U S p v')
    (post_path W U S p u v' (unary_map_span W U c u v' h l)) (post_span W U S p c u v' h l) k
    (post_span_comparison W U S p c u v' h l)
    (cancel_comparison W S (on W U S p c) (on W U S p u) (on W U S p v')
      (post_path W U S p c u h) (post_path W U S p c v' l) b k l_eq h_eq).

Theorem endpoint_projection_pasting_typed Sigma Gamma W U S p c u v' h l b k l_eq h_eq :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma U star) -> derivable Sigma (j_tm Gamma S star) ->
  derivable Sigma (j_tm Gamma p (mapT U S)) ->
  derivable Sigma (j_tm Gamma c (mapT W U)) -> derivable Sigma (j_tm Gamma u (mapT W U)) ->
  derivable Sigma (j_tm Gamma v' (mapT W U)) ->
  derivable Sigma (j_tm Gamma h (eqm W U c u)) -> derivable Sigma (j_tm Gamma l (eqm W U c v')) ->
  derivable Sigma (j_tm Gamma b (eqm W S (on W U S p c) (on W U S p v'))) ->
  derivable Sigma (j_tm Gamma k (eqm W S (on W U S p u) (on W U S p v'))) ->
  derivable Sigma (j_tm Gamma l_eq (eqq W S (on W U S p c) (on W U S p v') (post_path W U S p c v' l) b)) ->
  derivable Sigma (j_tm Gamma h_eq (eqq W S (on W U S p c) (on W U S p u) (post_path W U S p c u h)
    (endpoint_projection_expected W S (on W U S p c) (on W U S p u) (on W U S p v') b k))) ->
  derivable Sigma (j_tm Gamma (endpoint_projection_pasting W U S p c u v' h l b k l_eq h_eq)
    (endpoint_projection_pasting_type W U S p c u v' h l k)).
Proof.
  intros registry W_type U_type S_type p_type c_type u_type v_type h_type l_type b_type k_type l_eq_type h_eq_type.
  pose proof (ProductProjectionTyping.thenm_typed Sigma Gamma W U S c p W_type U_type S_type c_type p_type) as pc_type.
  pose proof (ProductProjectionTyping.thenm_typed Sigma Gamma W U S u p W_type U_type S_type u_type p_type) as pu_type.
  pose proof (ProductProjectionTyping.thenm_typed Sigma Gamma W U S v' p W_type U_type S_type v_type p_type) as pv_type.
  destruct (typed_cell_endpoints _ _ _ _ _ _ _ (Logic.proj2 (term_presupposition _ _ _ _ registry h_eq_type)))
    as [ph_type _].
  destruct (typed_cell_endpoints _ _ _ _ _ _ _ (Logic.proj2 (term_presupposition _ _ _ _ registry l_eq_type)))
    as [pl_type _].
  pose proof (post_span_comparison_typed Sigma Gamma W U S p c u v' h l W_type U_type S_type p_type
    c_type u_type v_type h_type l_type) as post_eq.
  pose proof (cancel_comparison_typed Sigma Gamma W S (on W U S p c) (on W U S p u) (on W U S p v')
    (post_path W U S p c u h) (post_path W U S p c v' l) b k l_eq h_eq
    W_type S_type pc_type pu_type pv_type ph_type pl_type b_type k_type l_eq_type h_eq_type) as canceled.
  destruct (typed_cell_endpoints _ _ _ _ _ _ _ (Logic.proj2 (term_presupposition _ _ _ _ registry post_eq)))
    as [before_type after_type].
  exact (PullbackConeComparison.square_chain_typed Sigma Gamma W S (on W U S p u) (on W U S p v') _ _ k _ _
    W_type S_type pu_type pv_type before_type after_type k_type post_eq canceled).
Qed.
