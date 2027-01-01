(* Moving a fixed witness along two paths reflects equality of those paths. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import EqualityPathDifferenceInverse EqualityPathDifferenceOpen EqualityPathTransport
  EqualityTargetTransportLaws Presupposition ResultTypeFormation SquareResultCongruence.

Section Reflection.
Context (g : nat) (A : ty) (u v w r f h cap : tm).
Local Definition S := cell Eq g A u w.
Local Definition T := cell Eq g A w v.
Local Definition move := equality_path_difference_inverse g A u v w r.
Local Definition difference t := equality_path_rebase false g A u v w r (move t).
Local Definition beta := equality_path_difference_inverse_counit g A u v w r.
Local Definition comparison := square_result_congruence g T S (difference_body g A u v w r) (move f) (move h) cap.
Local Definition finish := equality_path_rebase true g S (difference f) (difference h) h comparison (beta h).
Definition equality_path_difference_inverse_reflect :=
  equality_path_rebase true g S f (difference f) h
    (equality_path_rebase false g S f f (difference f) (reflT S f) (beta f)) finish.

Theorem equality_path_difference_inverse_reflect_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_ty Gamma A) ->
  derivable Sigma (j_side (s_gap Eq g A)) ->
  derivable Sigma (j_tm Gamma u A) ->
  derivable Sigma (j_tm Gamma v A) ->
  derivable Sigma (j_tm Gamma w A) ->
  derivable Sigma (j_tm Gamma r (cell Eq g A u v)) ->
  derivable Sigma (j_tm Gamma f S) ->
  derivable Sigma (j_tm Gamma h S) ->
  derivable Sigma (j_tm Gamma cap (eqT T (move f) (move h))) ->
  derivable Sigma (j_tm Gamma equality_path_difference_inverse_reflect (eqT S f h)).
Proof.
  intros checked At gap ut vt wt rt ft ht capt.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked ft)) as St.
  assert (move_t : forall t, derivable Sigma (j_tm Gamma t S) -> derivable Sigma (j_tm Gamma (move t) T)).
  { intros t tt. exact (fixed_endpoint_transport_typed Sigma Gamma false true g A u w v t r
      checked At gap ut wt vt tt rt). }
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked (move_t _ ft))) as Tt.
  assert (gap_T : derivable Sigma (j_side (s_gap Eq g T)))
    by (eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]).
  assert (gap_S : derivable Sigma (j_side (s_gap Eq g S)))
    by (eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]).
  assert (T_shape : forall t s, eqT T t s = cell Eq g T t s).
  { intros. exact (formed_higher_equality_type _ _ _ _ _ _ _ _ Tt). }
  assert (S_shape : forall t s, eqT S t s = cell Eq g S t s).
  { intros. exact (formed_higher_equality_type _ _ _ _ _ _ _ _ St). }
  rewrite T_shape in capt.
  destruct (difference_open_functions_typed g A u v w r Sigma Gamma checked At gap ut vt wt rt)
    as [difference_open _].
  pose proof (constant_result_congruence_typed Sigma Gamma g T S (difference_body g A u v w r)
    (move f) (move h) cap checked Tt St gap_T (fun t => formed_higher_reflexivity_typed _ _ _ _ _ _ t St)
    difference_open (move_t _ ft) (move_t _ ht) capt) as eq_t.
  rewrite !difference_body_at in eq_t. fold difference comparison in eq_t.
  pose proof (equality_path_difference_inverse_counit_typed g A u v w r Sigma Gamma f
    checked At gap ut vt wt rt ft) as betaf.
  pose proof (equality_path_difference_inverse_counit_typed g A u v w r Sigma Gamma h
    checked At gap ut vt wt rt ht) as betah.
  unfold EqualityPathDifferenceInverse.factor in betaf, betah.
  fold move difference beta in betaf, betah.
  assert (difference_t : forall t, derivable Sigma (j_tm Gamma t S) ->
    derivable Sigma (j_tm Gamma (difference t) S)).
  { intros t tt. exact (equality_path_rebase_typed Sigma Gamma false g A u v w r (move t)
      checked At gap ut vt wt rt (move_t _ tt)). }
  pose proof (formed_higher_reflexivity_typed _ _ _ _ _ _ _ St ft) as refl_f.
  rewrite S_shape in eq_t, betaf, betah, refl_f |- *.
  pose proof (equality_path_rebase_typed Sigma Gamma false g S f f (difference f) (reflT S f) (beta f)
    checked St gap_S ft ft (difference_t _ ft) refl_f betaf) as before.
  pose proof (equality_path_rebase_typed Sigma Gamma true g S (difference f) (difference h) h comparison (beta h)
    checked St gap_S (difference_t _ ft) (difference_t _ ht) ht eq_t betah) as after.
  exact (equality_path_rebase_typed Sigma Gamma true g S f (difference f) h _ finish
    checked St gap_S ft (difference_t _ ft) ht before after).
Qed.
End Reflection.
