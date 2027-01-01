(* Invert the varying endpoint in a difference of two paths. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ContractionReflexivityTyping EqualityDifferenceReadback EqualityPathTransport
  EqualityTargetTransportLaws Presupposition ResultTypeFormation.

Section Inverse.
Context (g : nat) (A : ty) (u v w r : tm).
Local Definition source := cell Eq g A w v.
Local Definition target := cell Eq g A u w.
Local Definition factor s := equality_path_rebase false g A u v w r s.
Definition equality_path_difference_inverse f := fixed_endpoint_transport false true g A u w v f r.

Local Definition moved_same s := target_transport g A u w v (factor s) s.
Local Definition returning s := fixed_endpoint_transport false true g A u w v (factor s) (moved_same s).
Local Definition returned s := equality_path_difference_inverse (factor s).
Local Definition lifted_readback s :=
  fixed_endpoint_transport_congruence false true g A u w v (factor s) (moved_same s) r
    (equality_difference_readback g A u w v r s).
Local Definition reverse_readback s :=
  equality_path_rebase false g source (returned s) (returned s) (returning s)
    (reflT source (returned s)) (lifted_readback s).
Definition equality_path_difference_inverse_unit s :=
  equality_path_rebase true g source (returned s) (returning s) s (reverse_readback s)
    (fixed_endpoint_transport_roundtrip false false g A w v s u (factor s)).

Lemma equality_path_difference_inverse_unit_typed Sigma Gamma s :
  definitions_ok Sigma ->
  derivable Sigma (j_ty Gamma A) ->
  derivable Sigma (j_side (s_gap Eq g A)) ->
  derivable Sigma (j_tm Gamma u A) ->
  derivable Sigma (j_tm Gamma v A) ->
  derivable Sigma (j_tm Gamma w A) ->
  derivable Sigma (j_tm Gamma r (cell Eq g A u v)) ->
  derivable Sigma (j_tm Gamma s source) ->
  derivable Sigma (j_tm Gamma (equality_path_difference_inverse_unit s) (eqT source (returned s) s)).
Proof.
  intros checked A_type gap u_type v_type w_type r_type s_type.
  pose proof (equality_path_rebase_typed Sigma Gamma false g A u v w r s
    checked A_type gap u_type v_type w_type r_type s_type) as f_type.
  pose proof (target_transport_typed Sigma Gamma g A u w v (factor s) s
    checked A_type gap u_type w_type v_type f_type s_type) as calc.
  pose proof (equality_difference_readback_typed Sigma Gamma g A u w v r s
    checked A_type gap u_type w_type v_type r_type s_type) as readback.
  pose proof (fixed_endpoint_transport_typed Sigma Gamma false true g A u w v (factor s) r
    checked A_type gap u_type w_type v_type f_type r_type) as synthetic.
  pose proof (fixed_endpoint_transport_typed Sigma Gamma false true g A u w v (factor s) (moved_same s)
    checked A_type gap u_type w_type v_type f_type calc) as enlarged.
  pose proof (fixed_endpoint_transport_congruence_typed false true g A u w v (factor s) Sigma Gamma
    (moved_same s) r (equality_difference_readback g A u w v r s)
    checked A_type gap u_type w_type v_type f_type calc r_type readback) as lifted.
  pose proof (fixed_endpoint_transport_roundtrip_typed false false g A w v s Sigma Gamma u (factor s)
    checked A_type gap w_type u_type v_type f_type s_type) as roundtrip.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked s_type)) as S_type.
  assert (S_gap : derivable Sigma (j_side (s_gap Eq g source)))
    by (eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]).
  assert (shape : forall x y, eqT source x y = cell Eq g source x y).
  { intros. exact (formed_higher_equality_type Sigma Gamma g A w v _ _ S_type). }
  pose proof (formed_higher_reflexivity_typed _ _ _ _ _ _ _ S_type synthetic) as id.
  change (derivable Sigma (j_tm Gamma (lifted_readback s) (eqT source (returning s) (returned s)))) in lifted.
  change (derivable Sigma (j_tm Gamma (fixed_endpoint_transport_roundtrip false false g A w v s u (factor s))
    (eqT source (returning s) s))) in roundtrip.
  rewrite shape in id,lifted,roundtrip |- *.
  unfold equality_path_difference_inverse_unit,reverse_readback.
  eapply equality_path_rebase_typed; try eassumption.
  eapply equality_path_rebase_typed; eassumption.
Qed.

Local Definition f_via f := target_transport g A u w v f (equality_path_difference_inverse f).
Local Definition factor_via f := target_transport g A u w v (factor (equality_path_difference_inverse f)) (equality_path_difference_inverse f).
Local Definition f_rebased f := equality_path_rebase true g A u w v f (equality_path_difference_inverse f).
Local Definition factor_rebased f := equality_path_rebase true g A u w v (factor (equality_path_difference_inverse f)) (equality_path_difference_inverse f).
Local Definition composition_span := cell Eq g A u v.
Local Definition factor_beta f :=
  equality_path_rebase true g composition_span (factor_rebased f) (factor_via f) r
    (equality_path_rebase false g composition_span (factor_rebased f) (factor_rebased f) (factor_via f)
      (reflT composition_span (factor_rebased f))
      (target_transport_agrees_rebase g A w v (equality_path_difference_inverse f) u (factor (equality_path_difference_inverse f))))
    (equality_difference_readback g A u w v r (equality_path_difference_inverse f)).
Local Definition f_beta f :=
  equality_path_rebase true g composition_span (f_rebased f) (f_via f) r
    (equality_path_rebase false g composition_span (f_rebased f) (f_rebased f) (f_via f)
      (reflT composition_span (f_rebased f))
      (target_transport_agrees_rebase g A w v (equality_path_difference_inverse f) u f))
    (fixed_endpoint_transport_roundtrip false true g A u v r w f).
Local Definition equal_composites f :=
  equality_path_rebase false g composition_span (factor_rebased f) r (f_rebased f) (factor_beta f) (f_beta f).
Definition equality_path_difference_inverse_counit f :=
  fixed_endpoint_transport_cancel true true g A w v u (equality_path_difference_inverse f)
    (factor (equality_path_difference_inverse f)) f (equal_composites f).

Lemma equality_path_difference_inverse_counit_typed Sigma Gamma f :
  definitions_ok Sigma ->
  derivable Sigma (j_ty Gamma A) ->
  derivable Sigma (j_side (s_gap Eq g A)) ->
  derivable Sigma (j_tm Gamma u A) ->
  derivable Sigma (j_tm Gamma v A) ->
  derivable Sigma (j_tm Gamma w A) ->
  derivable Sigma (j_tm Gamma r (cell Eq g A u v)) ->
  derivable Sigma (j_tm Gamma f target) ->
  derivable Sigma (j_tm Gamma (equality_path_difference_inverse_counit f)
    (eqT target (factor (equality_path_difference_inverse f)) f)).
Proof.
  intros checked A_type gap u_type v_type w_type r_type f_type.
  set (q := equality_path_difference_inverse f).
  set (ff := factor q).
  pose proof (fixed_endpoint_transport_typed Sigma Gamma false true g A u w v f r
    checked A_type gap u_type w_type v_type f_type r_type) as q_type.
  pose proof (equality_path_rebase_typed Sigma Gamma false g A u v w r q
    checked A_type gap u_type v_type w_type r_type q_type) as ff_type.
  assert (via_typed : forall t, derivable Sigma (j_tm Gamma t target) ->
    derivable Sigma (j_tm Gamma (target_transport g A u w v t q) composition_span)).
  { intros. eapply target_transport_typed; eassumption. }
  assert (rbs_typed : forall t, derivable Sigma (j_tm Gamma t target) ->
    derivable Sigma (j_tm Gamma (equality_path_rebase true g A u w v t q) composition_span)).
  { intros. eapply equality_path_rebase_typed; eassumption. }
  assert (route_cmp : forall t, derivable Sigma (j_tm Gamma t target) ->
    derivable Sigma (j_tm Gamma (target_transport_agrees_rebase g A w v q u t)
      (eqT composition_span (target_transport g A u w v t q) (equality_path_rebase true g A u w v t q)))).
  { intros. eapply target_transport_agrees_rebase_typed; eassumption. }
  pose proof (equality_difference_readback_typed Sigma Gamma g A u w v r q
    checked A_type gap u_type w_type v_type r_type q_type) as factor_round.
  pose proof (fixed_endpoint_transport_roundtrip_typed false true g A u v r Sigma Gamma w f
    checked A_type gap u_type w_type v_type f_type r_type) as f_round.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked r_type)) as O_type.
  assert (O_gap : derivable Sigma (j_side (s_gap Eq g composition_span)))
    by (eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]).
  assert (shape : forall t t', eqT composition_span t t' = cell Eq g composition_span t t')
    by (intros; exact (formed_higher_equality_type Sigma Gamma g A u v _ _ O_type)).
  assert (reverse_cmp : forall t, derivable Sigma (j_tm Gamma t target) ->
    derivable Sigma (j_tm Gamma (equality_path_rebase false g composition_span
      (equality_path_rebase true g A u w v t q) (equality_path_rebase true g A u w v t q) (target_transport g A u w v t q)
      (reflT composition_span (equality_path_rebase true g A u w v t q)) (target_transport_agrees_rebase g A w v q u t))
      (cell Eq g composition_span (equality_path_rebase true g A u w v t q) (target_transport g A u w v t q)))).
  { intros t t_type.
    pose proof (formed_higher_reflexivity_typed _ _ _ _ _ _ _ O_type (rbs_typed _ t_type)) as id.
    pose proof (route_cmp _ t_type) as cmp.
    rewrite shape in id,cmp.
    exact (equality_path_rebase_typed Sigma Gamma false g composition_span
      (equality_path_rebase true g A u w v t q) (equality_path_rebase true g A u w v t q) (target_transport g A u w v t q)
      _ _ checked O_type O_gap (rbs_typed _ t_type) (rbs_typed _ t_type) (via_typed _ t_type) id cmp). }
  change (derivable Sigma (j_tm Gamma (equality_difference_readback g A u w v r q)
    (eqT composition_span (factor_via f) r))) in factor_round.
  change (derivable Sigma (j_tm Gamma (fixed_endpoint_transport_roundtrip false true g A u v r w f)
    (eqT composition_span (f_via f) r))) in f_round.
  rewrite shape in factor_round,f_round.
  assert (factor_typing : derivable Sigma (j_tm Gamma (factor_beta f)
    (cell Eq g composition_span (factor_rebased f) r))).
  { unfold factor_beta. apply equality_path_rebase_typed; try eassumption.
    - exact (rbs_typed _ ff_type).
    - exact (via_typed _ ff_type).
    - exact (reverse_cmp _ ff_type). }
  assert (f_typing : derivable Sigma (j_tm Gamma (f_beta f)
    (cell Eq g composition_span (f_rebased f) r))).
  { unfold f_beta. apply equality_path_rebase_typed; try eassumption.
    - exact (rbs_typed _ f_type).
    - exact (via_typed _ f_type).
    - exact (reverse_cmp _ f_type). }
  pose proof (equality_path_rebase_typed Sigma Gamma false g composition_span (factor_rebased f) r (f_rebased f)
    (factor_beta f) (f_beta f) checked O_type O_gap (rbs_typed _ ff_type) r_type (rbs_typed _ f_type) factor_typing f_typing)
    as comp.
  rewrite <- shape in comp.
  exact (fixed_endpoint_transport_cancel_typed true true g A w v u q Sigma Gamma ff f (equal_composites f)
    checked A_type gap w_type v_type u_type q_type ff_type f_type comp).
Qed.
End Inverse.
