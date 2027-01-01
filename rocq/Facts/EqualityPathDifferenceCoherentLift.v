(* A comparison of right differences lifts with its exact image. *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ConstantResultCoherentLift EqualityPathDifferenceOpen EqualityPathTransport
  Presupposition ResultTypeFormation SquareResultCongruence.
Import ListNotations.

Section Lift.
Context (g : nat) (A0 : ty) (a b u v w r s t c : tm).
Local Definition A := cell Eq g A0 a b.
Local Definition S := cell Eq g A w v.
Local Definition T := cell Eq g A u w.
Local Definition F := difference_body g A u v w r.
Local Definition G := difference_inverse_body g A u v w r.
Local Definition source_unit := difference_normalize_source_body g A u v w r.
Local Definition target_counit := difference_normalize_target_body g A u v w r.
Local Definition diff x := equality_path_rebase false g A u v w r x.

Definition equality_path_difference_coherent_lift :=
  constant_result_coherent_lift g A A w v u w F G source_unit target_counit s t c.

Theorem equality_path_difference_coherent_lift_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_ty Gamma A) ->
  derivable Sigma (j_tm Gamma u A) ->
  derivable Sigma (j_tm Gamma v A) ->
  derivable Sigma (j_tm Gamma w A) ->
  derivable Sigma (j_tm Gamma r (cell Eq g A u v)) ->
  derivable Sigma (j_tm Gamma s S) ->
  derivable Sigma (j_tm Gamma t S) ->
  derivable Sigma (j_tm Gamma c (cell Eq g T (diff s) (diff t))) ->
  derivable Sigma (j_tm Gamma equality_path_difference_coherent_lift (cell Eq g S s t)) /\
  exists agreement, derivable Sigma (j_tm Gamma agreement
    (eqT (cell Eq g T (diff s) (diff t))
      (square_result_congruence g S T F s t equality_path_difference_coherent_lift) c)).
Proof.
  intros checked A_type u_type v_type w_type r_type s_type t_type c_type.
  assert (gap : derivable Sigma (j_side (s_gap Eq g A)))
    by (eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]).
  destruct (difference_open_functions_typed g A u v w r Sigma Gamma
    checked A_type gap u_type v_type w_type r_type) as (F_type & G_type & unit_type & counit_type).
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked s_type)) as S_type.
  pose proof (equality_path_rebase_typed Sigma Gamma false g A u v w r s
    checked A_type gap u_type v_type w_type r_type s_type) as diff_s.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked diff_s)) as T_type.
  assert (c_aligned : derivable Sigma (j_tm Gamma c (cell Eq g T (F[! [s]]) (F[! [t]])))).
  { unfold F. now rewrite !difference_body_at. }
  destruct (constant_result_coherent_lift_typed g A A w v u w F G source_unit target_counit s t c Sigma Gamma
    checked S_type T_type F_type G_type unit_type counit_type s_type t_type c_aligned) as [lift [cap cap_type]].
  split; [exact lift|].
  exists cap. unfold diff. rewrite <- (difference_body_at g A u v w r s), <- (difference_body_at g A u v w r t). exact cap_type.
Qed.
End Lift.
