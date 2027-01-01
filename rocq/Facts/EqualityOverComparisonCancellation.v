(* Compare dependent witnesses after aligning the two endpoint paths. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import EqualityDifferenceReadback EqualityPathTransport
  EqualityTargetTransportLaws Presupposition ResultTypeFormation.

Section Cancellation.
Context (g : nat) (A : ty) (x x' n n' h b : tm).
Context (L M c d C s w w' square left_over right_over : tm).
Local Definition path u v := cell Eq g A u v.
Local Definition T u v z p q := target_transport g A u v z p q.
Local Definition delta := equality_path_rebase false g A x h x' c d.
Local Definition LC := T x n n' L C.
Local Definition DM := T x x' n' delta M.
Local Definition left := T x h b c s.
Local Definition first := T x n b L w.
Local Definition right := T x' h b d s.
Local Definition second := T x' n' b M w'.
Local Definition aligned := T n n' b C w'.

Theorem equality_over_comparison_cancellation_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_ty Gamma A) ->
  derivable Sigma (j_side (s_gap Eq g A)) ->
  derivable Sigma (j_tm Gamma x A) ->
  derivable Sigma (j_tm Gamma x' A) ->
  derivable Sigma (j_tm Gamma n A) ->
  derivable Sigma (j_tm Gamma n' A) ->
  derivable Sigma (j_tm Gamma h A) ->
  derivable Sigma (j_tm Gamma b A) ->
  derivable Sigma (j_tm Gamma L (path x n)) ->
  derivable Sigma (j_tm Gamma M (path x' n')) ->
  derivable Sigma (j_tm Gamma c (path x h)) ->
  derivable Sigma (j_tm Gamma d (path x' h)) ->
  derivable Sigma (j_tm Gamma C (path n n')) ->
  derivable Sigma (j_tm Gamma s (path h b)) ->
  derivable Sigma (j_tm Gamma w (path n b)) ->
  derivable Sigma (j_tm Gamma w' (path n' b)) ->
  derivable Sigma (j_tm Gamma square (eqT (path x n') LC DM)) ->
  derivable Sigma (j_tm Gamma left_over (eqT (path x b) left first)) ->
  derivable Sigma (j_tm Gamma right_over (eqT (path x' b) right second)) ->
  exists agreement, derivable Sigma (j_tm Gamma agreement (eqT (path n b) aligned w)).
Proof.
  intros checked A_type gap x_type x'_type n_type n'_type h_type b_type
    L_type M_type c_type d_type C_type s_type w_type w'_type square_type left_over_type right_over_type.
  pose proof (equality_path_rebase_typed Sigma Gamma false g A x h x' c d checked A_type gap x_type h_type x'_type c_type d_type) as delta_type.
  pose proof (target_transport_typed Sigma Gamma g A _ _ _ _ _ checked A_type gap x_type n_type n'_type L_type C_type) as LC_type.
  pose proof (target_transport_typed Sigma Gamma g A _ _ _ _ _ checked A_type gap x_type x'_type n'_type delta_type M_type) as DM_type.
  pose proof (target_transport_typed Sigma Gamma g A _ _ _ _ _ checked A_type gap n_type n'_type b_type C_type w'_type) as aligned_type.
  pose proof (target_transport_typed Sigma Gamma g A _ _ _ _ _ checked A_type gap x_type h_type b_type c_type s_type) as left_type.
  pose proof (target_transport_typed Sigma Gamma g A _ _ _ _ _ checked A_type gap x_type n_type b_type L_type w_type) as first_type.
  pose proof (target_transport_typed Sigma Gamma g A _ _ _ _ _ checked A_type gap x'_type h_type b_type d_type s_type) as right_type.
  pose proof (target_transport_typed Sigma Gamma g A _ _ _ _ _ checked A_type gap x'_type n'_type b_type M_type w'_type) as second_type.
  pose proof (target_transport_associativity_typed g A n n' b C w' Sigma Gamma x L
    checked A_type gap x_type n_type n'_type b_type L_type C_type w'_type) as assoc_L.
  pose proof (target_transport_associativity_typed g A x' n' b M w' Sigma Gamma x delta
    checked A_type gap x_type x'_type n'_type b_type delta_type M_type w'_type) as assoc_D.
  pose proof (target_transport_path_change_typed g A x n' b w' Sigma Gamma LC DM square
    checked A_type gap x_type n'_type b_type w'_type LC_type DM_type square_type) as swap.
  pose proof (target_transport_witness_change_typed g A x x' b delta Sigma Gamma right second right_over
    checked A_type gap x_type x'_type b_type delta_type right_type second_type right_over_type) as move_right.
  pose proof (target_transport_cancels_difference_typed g A x x' h b c d s Sigma Gamma
    checked A_type gap x_type x'_type h_type b_type c_type d_type s_type) as cancel.
  pose proof (target_transport_typed Sigma Gamma g A _ _ _ _ _ checked A_type gap x_type n_type b_type L_type aligned_type) as a_type.
  pose proof (target_transport_typed Sigma Gamma g A _ _ _ _ _ checked A_type gap x_type n'_type b_type LC_type w'_type) as b_type'.
  pose proof (target_transport_typed Sigma Gamma g A _ _ _ _ _ checked A_type gap x_type n'_type b_type DM_type w'_type) as c_type'.
  pose proof (target_transport_typed Sigma Gamma g A _ _ _ _ _ checked A_type gap x_type x'_type b_type delta_type second_type) as q_type.
  pose proof (target_transport_typed Sigma Gamma g A _ _ _ _ _ checked A_type gap x_type x'_type b_type delta_type right_type) as r_type.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked left_type)) as span_type.
  assert (span_gap : derivable Sigma (j_side (s_gap Eq g (path x b))))
    by (eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]).
  assert (span_shape : forall u v, eqT (path x b) u v = cell Eq g (path x b) u v)
    by (intros; exact (formed_higher_equality_type _ _ _ _ _ _ _ _ span_type)).
  (* The routes are aligned by path associativity, then the two over fields. *)
  change (derivable Sigma (j_tm Gamma (target_transport_associativity g A n n' b C w' x L)
    (eqT (path x b) (T x n b L aligned) (T x n' b LC w')))) in assoc_L.
  change (derivable Sigma (j_tm Gamma (target_transport_associativity g A x' n' b M w' x delta)
    (eqT (path x b) (T x x' b delta second) (T x n' b DM w')))) in assoc_D.
  change (derivable Sigma (j_tm Gamma (target_transport_cancels_difference g A x x' h b c d s)
    (eqT (path x b) (T x x' b delta right) left))) in cancel.
  rewrite span_shape in assoc_L,assoc_D,swap,move_right,cancel,left_over_type.
  pose proof (equality_path_rebase_typed Sigma Gamma true g (path x b) _ _ _ _ _
    checked span_type span_gap a_type b_type' c_type' assoc_L swap) as head.
  pose proof (equality_path_rebase_typed Sigma Gamma false g (path x b) _ _ _ _ _
    checked span_type span_gap a_type c_type' q_type head assoc_D) as through_M.
  pose proof (equality_path_rebase_typed Sigma Gamma false g (path x b) _ _ _ _ _
    checked span_type span_gap a_type q_type r_type through_M move_right) as through_d.
  pose proof (equality_path_rebase_typed Sigma Gamma true g (path x b) _ _ _ _ _
    checked span_type span_gap a_type r_type left_type through_d cancel) as through_c.
  pose proof (equality_path_rebase_typed Sigma Gamma true g (path x b) _ _ _ _ _
    checked span_type span_gap a_type left_type first_type through_c left_over_type) as remove_L.
  rewrite <- span_shape in remove_L.
  eexists. exact (fixed_endpoint_transport_cancel_typed false false g A n x b L Sigma Gamma aligned w _
    checked A_type gap n_type x_type b_type L_type aligned_type w_type remove_L).
Qed.
End Cancellation.

Section Tail.
Context (g : nat) (A : ty) (n n' x x' b K L M C s s' square over : tm).
Local Definition tail_path := cell Eq g A.
Local Definition tail_transport := target_transport g A.
Local Definition transported := tail_transport x x' b C s'.
Local Definition square_left := tail_transport n n' x' K M.
Local Definition square_right := tail_transport n x x' L C.
Local Definition over_left := tail_transport n n' b K (tail_transport n' x' b M s').
Local Definition over_right := tail_transport n x b L s.
Local Definition tail_span := tail_path n b.

Theorem equality_over_comparison_tail_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_ty Gamma A) ->
  derivable Sigma (j_side (s_gap Eq g A)) ->
  derivable Sigma (j_tm Gamma n A) ->
  derivable Sigma (j_tm Gamma n' A) ->
  derivable Sigma (j_tm Gamma x A) ->
  derivable Sigma (j_tm Gamma x' A) ->
  derivable Sigma (j_tm Gamma b A) ->
  derivable Sigma (j_tm Gamma K (tail_path n n')) ->
  derivable Sigma (j_tm Gamma L (tail_path n x)) ->
  derivable Sigma (j_tm Gamma M (tail_path n' x')) ->
  derivable Sigma (j_tm Gamma C (tail_path x x')) ->
  derivable Sigma (j_tm Gamma s (tail_path x b)) ->
  derivable Sigma (j_tm Gamma s' (tail_path x' b)) ->
  derivable Sigma (j_tm Gamma square (eqT (tail_path n x') square_left square_right)) ->
  derivable Sigma (j_tm Gamma over (eqT tail_span over_left over_right)) ->
  exists agreement, derivable Sigma (j_tm Gamma agreement (eqT (tail_path x b) transported s)).
Proof.
  intros checked A_type gap nt nt' xt xt' bt kt lt mt ct st st' square_t over_t.
  pose proof (target_transport_typed Sigma Gamma g A _ _ _ _ _
    checked A_type gap nt nt' xt' kt mt) as left_t.
  pose proof (target_transport_typed Sigma Gamma g A _ _ _ _ _
    checked A_type gap nt xt xt' lt ct) as right_t.
  pose proof (target_transport_typed Sigma Gamma g A _ _ _ _ _
    checked A_type gap xt xt' bt ct st') as transported_t.
  pose proof (target_transport_typed Sigma Gamma g A _ _ _ _ _
    checked A_type gap nt' xt' bt mt st') as inner_t.
  pose proof (target_transport_typed Sigma Gamma g A _ _ _ _ _
    checked A_type gap nt nt' bt kt inner_t) as over_l.
  pose proof (target_transport_typed Sigma Gamma g A _ _ _ _ _
    checked A_type gap nt xt bt lt st) as over_r.
  pose proof (target_transport_typed Sigma Gamma g A _ _ _ _ _
    checked A_type gap nt xt bt lt transported_t) as over_comp.
  pose proof (target_transport_typed Sigma Gamma g A _ _ _ _ _
    checked A_type gap nt xt' bt left_t st') as after_left.
  pose proof (target_transport_typed Sigma Gamma g A _ _ _ _ _
    checked A_type gap nt xt' bt right_t st') as after_right.
  pose proof (target_transport_associativity_typed g A n' x' b M s' Sigma Gamma n K
    checked A_type gap nt nt' xt' bt kt mt st') as assoc_left.
  pose proof (target_transport_associativity_typed g A x x' b C s' Sigma Gamma n L
    checked A_type gap nt xt xt' bt lt ct st') as assoc_right.
  pose proof (target_transport_path_change_typed g A n x' b s' Sigma Gamma square_left square_right square
    checked A_type gap nt xt' bt st' left_t right_t square_t) as shift.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked over_l)) as span_type.
  assert (span_gap : derivable Sigma (j_side (s_gap Eq g tail_span)))
    by (eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]).
  assert (shape : forall x y, eqT tail_span x y = cell Eq g tail_span x y)
    by (intros; exact (formed_higher_equality_type _ _ _ _ _ _ _ _ span_type)).
  change (derivable Sigma (j_tm Gamma (target_transport_associativity g A n' x' b M s' n K)
    (eqT tail_span over_left (tail_transport n x' b square_left s')))) in assoc_left.
  change (derivable Sigma (j_tm Gamma (target_transport_associativity g A x x' b C s' n L)
    (eqT tail_span (tail_transport n x b L transported) (tail_transport n x' b square_right s')))) in assoc_right.
  rewrite shape in assoc_left,assoc_right,shift,over_t.
  pose proof (equality_path_rebase_typed Sigma Gamma true g tail_span _ _ _ _ _
    checked span_type span_gap over_l after_left after_right assoc_left shift) as square_after.
  pose proof (equality_path_rebase_typed Sigma Gamma false g tail_span _ _ _ _ _
    checked span_type span_gap (target_transport_typed Sigma Gamma g A _ _ _ _ _
      checked A_type gap nt xt bt lt transported_t) after_right over_l assoc_right square_after) as to_over.
  pose proof (equality_path_rebase_typed Sigma Gamma true g tail_span _ _ _ _ _
    checked span_type span_gap over_comp over_l over_r to_over over_t) as at_L.
  rewrite <- shape in at_L.
  eexists. exact (fixed_endpoint_transport_cancel_typed false false g A x n b L Sigma Gamma transported s _
    checked A_type gap xt nt bt lt transported_t st at_L).
Qed.
End Tail.
