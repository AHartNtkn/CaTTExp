(* Compare fixed-endpoint transports along a change in their path argument. *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ContractionReflexivityTyping EqualityPathTransport
  EqualityPointElimination EqualityTargetTransportLaws Presupposition RenamingInduction
  RenamingSound RenamingSyntax ResultTypeFormation SourceSubstitution SquareResultCongruence TypedRenaming.
Import ListNotations.

Section Action.
Context (fixed_start left : bool) (g : nat) (A : ty) (u v w r : tm).
Local Definition before := if left then cell Eq g A u v else cell Eq g A v u.
Local Definition after := fixed_endpoint_at fixed_start g A w v.
Local Definition body :=
  fixed_endpoint_transport fixed_start left g (wk_ty 1 A) (wk 1 u) (wk 1 v) (wk 1 w) (var 0) (wk 1 r).

Definition fixed_endpoint_path_change p q c :=
  square_result_congruence g before after body p q c.

Local Lemma body_at t : body[! [t]] = fixed_endpoint_transport fixed_start left g A u v w t r.
Proof.
  unfold body. rewrite fixed_endpoint_transport_substitution, EqualityPointElimination.substitute_at_one_weakening.
  now rewrite !(SourceSubstitution.subst_args_cancel_wk [t]).
Qed.

Theorem fixed_endpoint_path_change_typed Sigma Gamma p q c :
  definitions_ok Sigma ->
  derivable Sigma (j_ty Gamma A) ->
  derivable Sigma (j_side (s_gap Eq g A)) ->
  derivable Sigma (j_tm Gamma u A) ->
  derivable Sigma (j_tm Gamma v A) ->
  derivable Sigma (j_tm Gamma w A) ->
  derivable Sigma (j_tm Gamma r (fixed_endpoint_at fixed_start g A w u)) ->
  derivable Sigma (j_tm Gamma p before) ->
  derivable Sigma (j_tm Gamma q before) ->
  derivable Sigma (j_tm Gamma c (eqT before p q)) ->
  derivable Sigma (j_tm Gamma (fixed_endpoint_path_change p q c)
    (eqT after (fixed_endpoint_transport fixed_start left g A u v w p r)
      (fixed_endpoint_transport fixed_start left g A u v w q r))).
Proof.
  intros checked A_type gap u_type v_type w_type r_type p_type q_type c_type.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked p_type)) as before_t.
  pose proof (fixed_endpoint_transport_typed Sigma Gamma fixed_start left g A u v w p r
    checked A_type gap u_type v_type w_type p_type r_type) as after_p.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked after_p)) as after_t.
  pose proof (reflexivity_context_extend _ _ _ before_t) as frame.
  pose proof (fun t T typed => weaken_typed_term_aligned Sigma Gamma [before] t T checked frame typed) as shift.
  pose proof (shift _ _ u_type) as u'.
  pose proof (shift _ _ v_type) as v'.
  pose proof (shift _ _ w_type) as w'.
  pose proof (shift _ _ r_type) as r'.
  pose proof (variable_derivable Sigma (before :: Gamma) 0 before frame eq_refl) as edge.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked u')) as A'.
  assert (gap' : derivable Sigma (j_side (s_gap Eq g (wk_ty 1 A)))).
  { eapply derive; [apply r_side|constructor]. unfold wk_ty. apply rename_gap.
    exact (derivable_side_holds _ _ gap). }
  assert (before_gap : derivable Sigma (j_side (s_gap Eq g before))).
  { unfold before. destruct left.
    all: eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]. }
  assert (body_t : derivable Sigma (j_tm (before :: Gamma) body (wk_ty 1 after))).
  { unfold body, after, fixed_endpoint_at in *.
    unfold before in *.
    assert (weak_cell : forall l r,
      wk_ty 1 (cell Eq g A l r) = cell Eq g (wk_ty 1 A) (wk 1 l) (wk 1 r)).
    { intros. unfold wk_ty. rewrite !ren_ty_as_sub, !wk_as_sub. reflexivity. }
    destruct left, fixed_start; cbn [length] in r'.
    all: rewrite weak_cell in edge, r' |- *.
    all: eapply fixed_endpoint_transport_typed; eassumption. }
  assert (shape : eqT before p q = cell Eq g before p q).
  { unfold before in *. destruct left; exact (formed_higher_equality_type _ _ _ _ _ _ _ _ before_t). }
  rewrite shape in c_type.
  pose proof (constant_result_congruence_typed Sigma Gamma g before after body p q c
    checked before_t after_t before_gap ltac:(unfold after, fixed_endpoint_at in *; destruct fixed_start; intros t; exact (formed_higher_reflexivity_typed _ _ _ _ _ _ t after_t))
    body_t p_type q_type c_type) as result.
  now rewrite !body_at in result.
Qed.
End Action.
