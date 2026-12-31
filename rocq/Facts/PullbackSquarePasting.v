(* Restricting the universal square to a cone gives its pasted comparison. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import Presupposition ProductProjectionTyping PullbackFormation PullbackSquareComponent
  PullbackSquareNaturality ResultTypeFormation SelfPullCellCoherences.
Import ListNotations.

Section Square.
Context (E S X p t W e x z : tm).
Local Definition P := pull_sg E S X p t.
Local Definition args := [z; x; e; W].
Local Definition U := gen P 0.
Local Definition a := gen P 1.
Local Definition b := gen P 2.
Local Definition k := lft P args 0.
Local Definition i := lft P args 1.
Local Definition j := lft P args 2.
Local Definition left := thenm U E X a p.
Local Definition right := thenm U S X b t.
Local Definition A := thenm W U X k left.
Local Definition B := thenm W U X k right.
Local Definition carried := pullback_square_carried E S X p t W e x z.
Local Definition restricted := wh W U X k left right (gen P 3).
Local Definition pasted := pullback_square_paste E S X p t W e x z U a b k i j.

Definition pullback_restricted_square_type := eqq W X A B restricted pasted.
Definition pullback_restricted_square :=
  glue (Hm W X A B) [restricted; carried; pasted]
    [(1, 0, lft P args 3); (1, 2, pullback_square_naturality E S X p t W e x z U a b k i j)] 0 2.

Theorem pullback_restricted_square_typed Σ Γ :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ E star) -> derivable Σ (j_tm Γ S star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ p (mapT E X)) -> derivable Σ (j_tm Γ t (mapT S X)) ->
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ e (mapT W E)) ->
  derivable Σ (j_tm Γ x (mapT W S)) ->
  derivable Σ (j_tm Γ z (eqm W X (thenm W E X e p) (thenm W S X x t))) ->
  derivable Σ (j_tm Γ pullback_restricted_square pullback_restricted_square_type).
Proof.
  intros registry E_type S_type X_type p_type t_type W_type e_type x_type z_type.
  pose proof (pull_typed Σ Γ E S X p t registry E_type S_type X_type p_type t_type) as U_type.
  pose proof (pull_first_projection_typed Σ Γ E S X p t registry E_type S_type X_type p_type t_type) as a_type.
  destruct (pull_second_projection_and_cell_typed Σ Γ E S X p t registry E_type S_type X_type p_type t_type)
    as [b_type _].
  pose proof (into_pull_typed Σ Γ E S X p t W e x z registry E_type S_type X_type p_type t_type
    W_type e_type x_type z_type) as k_type.
  destruct (pullback_map_components_typed E S X p t W e x z Σ Γ k_type) as [i_type j_type].
  pose proof (pullback_square_component_typed E S X p t W e x z Σ Γ k_type) as component.
  pose proof (pullback_square_naturality_typed Σ Γ E S X p t W e x z U a b k i j
    registry E_type S_type X_type p_type t_type W_type e_type x_type z_type U_type a_type b_type k_type i_type j_type)
    as natural.
  assert (left_type : derivable Σ (j_tm Γ left (mapT U X))).
  { exact (thenm_typed Σ Γ U E X a p U_type E_type X_type a_type p_type). }
  assert (right_type : derivable Σ (j_tm Γ right (mapT U X))).
  { exact (thenm_typed Σ Γ U S X b t U_type S_type X_type b_type t_type). }
  pose proof (thenm_typed Σ Γ W U X k left W_type U_type X_type k_type left_type) as A_type.
  pose proof (thenm_typed Σ Γ W U X k right W_type U_type X_type k_type right_type) as B_type.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry component)) as component_formed.
  apply typed_cell_endpoints in component_formed as [carried_type restricted_type].
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry natural)) as natural_formed.
  apply typed_cell_endpoints in natural_formed as [_ pasted_type].
  unfold pullback_restricted_square, pullback_restricted_square_type.
  exact (equality_span_typed Σ Γ W X A B restricted carried pasted _ _
    W_type X_type A_type B_type restricted_type carried_type pasted_type component natural).
Qed.
End Square.
