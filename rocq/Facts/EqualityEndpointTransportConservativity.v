(* The right change is determined by the left change and the transported path. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import EqualityDifferenceReadback EqualityEndpointTransport EqualityPathTransport
  EqualityTargetTransportLaws Presupposition ResultTypeFormation.

Section RecoverRight.
Context (g : nat) (A : ty) (u v x y path l l' r r' lc rc : tm).
Local Definition shifted_left := target_transport g A x u v l path.
Local Definition shifted_left' := target_transport g A x u v l' path.
Local Definition moved := equality_endpoint_transport g A u v x y path l r.
Local Definition moved' := equality_endpoint_transport g A u v x y path l' r'.
Local Definition span := cell Eq g A x v.
Local Definition via_r := target_transport g A x y v moved r.
Local Definition via_r' := target_transport g A x y v moved r'.
Local Definition via_r'_new := target_transport g A x y v moved' r'.
Local Definition compare_left := target_transport_path_change g A x u v path l l' lc.
Local Definition read_back := equality_difference_readback g A x y v shifted_left r.
Local Definition read_back' := equality_difference_readback g A x y v shifted_left' r'.
Local Definition move_right := target_transport_path_change g A x y v r' moved moved' rc.
Local Definition left_rebased :=
  equality_path_rebase true g span via_r shifted_left shifted_left' read_back compare_left.
Local Definition right_rebased :=
  equality_path_rebase true g span via_r' via_r'_new shifted_left' move_right read_back'.
Local Definition transported_match :=
  equality_path_rebase false g span via_r shifted_left' via_r' left_rebased right_rebased.
Definition equality_endpoint_transport_recovers_right :=
  fixed_endpoint_transport_cancel false false g A y x v moved r r' transported_match.

Theorem equality_endpoint_transport_recovers_right_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_ty Gamma A) ->
  derivable Sigma (j_side (s_gap Eq g A)) ->
  derivable Sigma (j_tm Gamma u A) ->
  derivable Sigma (j_tm Gamma v A) ->
  derivable Sigma (j_tm Gamma x A) ->
  derivable Sigma (j_tm Gamma y A) ->
  derivable Sigma (j_tm Gamma path (cell Eq g A u v)) ->
  derivable Sigma (j_tm Gamma l (cell Eq g A x u)) ->
  derivable Sigma (j_tm Gamma l' (cell Eq g A x u)) ->
  derivable Sigma (j_tm Gamma r (cell Eq g A y v)) ->
  derivable Sigma (j_tm Gamma r' (cell Eq g A y v)) ->
  derivable Sigma (j_tm Gamma lc (eqT (cell Eq g A x u) l l')) ->
  derivable Sigma (j_tm Gamma rc (eqT (cell Eq g A x y) moved moved')) ->
  derivable Sigma (j_tm Gamma equality_endpoint_transport_recovers_right
    (eqT (cell Eq g A y v) r r')).
Proof.
  intros checked A_type gap u_type v_type x_type y_type path_type l_type l'_type r_type r'_type lc_type rc_type.
  pose proof (target_transport_typed Sigma Gamma g A x u v l path
    checked A_type gap x_type u_type v_type l_type path_type) as left_type.
  pose proof (target_transport_typed Sigma Gamma g A x u v l' path
    checked A_type gap x_type u_type v_type l'_type path_type) as left'_type.
  pose proof (equality_endpoint_transport_typed Sigma Gamma g A u v x y path l r
    checked A_type gap u_type v_type x_type y_type path_type l_type r_type) as moved_type.
  pose proof (equality_endpoint_transport_typed Sigma Gamma g A u v x y path l' r'
    checked A_type gap u_type v_type x_type y_type path_type l'_type r'_type) as moved'_type.
  pose proof (target_transport_typed Sigma Gamma g A x y v moved r
    checked A_type gap x_type y_type v_type moved_type r_type) as via_left.
  pose proof (target_transport_typed Sigma Gamma g A x y v moved r'
    checked A_type gap x_type y_type v_type moved_type r'_type) as via_right.
  pose proof (target_transport_typed Sigma Gamma g A x y v moved' r'
    checked A_type gap x_type y_type v_type moved'_type r'_type) as via_right_new.
  pose proof (target_transport_path_change_typed g A x u v path Sigma Gamma l l' lc
    checked A_type gap x_type u_type v_type path_type l_type l'_type lc_type) as left_change.
  pose proof (target_transport_path_change_typed g A x y v r' Sigma Gamma moved moved' rc
    checked A_type gap x_type y_type v_type r'_type moved_type moved'_type rc_type) as right_change.
  pose proof (equality_difference_readback_typed Sigma Gamma g A x y v shifted_left r
    checked A_type gap x_type y_type v_type left_type r_type) as left_readback.
  pose proof (equality_difference_readback_typed Sigma Gamma g A x y v shifted_left' r'
    checked A_type gap x_type y_type v_type left'_type r'_type) as right_readback.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked left_type)) as span_type.
  assert (span_gap : derivable Sigma (j_side (s_gap Eq g span)))
    by (eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]).
  assert (shape : forall x0 x1, eqT span x0 x1 = cell Eq g span x0 x1).
  { intros. exact (formed_higher_equality_type Sigma Gamma g A x v _ _ span_type). }
  change (derivable Sigma (j_tm Gamma compare_left (eqT span shifted_left shifted_left'))) in left_change.
  change (derivable Sigma (j_tm Gamma move_right (eqT span via_r' via_r'_new))) in right_change.
  change (derivable Sigma (j_tm Gamma read_back (eqT span via_r shifted_left))) in left_readback.
  change (derivable Sigma (j_tm Gamma read_back' (eqT span via_r'_new shifted_left'))) in right_readback.
  rewrite shape in left_change,right_change,left_readback,right_readback.
  pose proof (equality_path_rebase_typed Sigma Gamma true g span via_r shifted_left shifted_left' read_back compare_left
    checked span_type span_gap via_left left_type left'_type left_readback left_change) as first.
  pose proof (equality_path_rebase_typed Sigma Gamma true g span via_r' via_r'_new shifted_left' move_right read_back'
    checked span_type span_gap via_right via_right_new left'_type right_change right_readback) as second.
  pose proof (equality_path_rebase_typed Sigma Gamma false g span via_r shifted_left' via_r' left_rebased right_rebased
    checked span_type span_gap via_left left'_type via_right first second) as match_type.
  rewrite <- shape in match_type.
  exact (fixed_endpoint_transport_cancel_typed false false g A y x v moved Sigma Gamma r r' transported_match
    checked A_type gap y_type x_type v_type moved_type r_type r'_type match_type).
Qed.
End RecoverRight.
