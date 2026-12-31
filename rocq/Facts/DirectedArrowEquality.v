(* Reflexivity, reversal, and composition of equalities of unary arrows. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ContractionReflexivity EqualityTelescopeFormation LaxCommaProjectionTransport
  ResultTypeFormation.

Definition directed_arrow_equality_reverse variance side W X a b z w h :=
  LaxCommaProjectionTransport.chain variance side W X a b z w z h (reflT (arrv variance side W X a b) z).

Definition directed_arrow_equality_chain variance side W X a b z w u h k :=
  LaxCommaProjectionTransport.chain variance side W X a b w z u
    (directed_arrow_equality_reverse variance side W X a b z w h) k.

Lemma directed_arrow_refl_typed Σ Γ variance side W X a b z :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ z (arrv variance side W X a b)) ->
  derivable Σ (j_tm Γ (reflT (arrv variance side W X a b) z) (eqT (arrv variance side W X a b) z z)).
Proof.
  intros registry typed.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry typed)) as formed.
  assert (term_shape : reflT (arrv variance side W X a b) z =
    refl_at (gap_at side) (arrv variance side W X a b) z) by (destruct variance, side; reflexivity).
  assert (type_shape : eqT (arrv variance side W X a b) z z =
    cell Eq (gap_at side) (arrv variance side W X a b) z z) by (destruct variance, side; reflexivity).
  rewrite term_shape, type_shape.
  apply (refl_at_typed Σ Γ (gap_at side) (arrv variance side W X a b) z z).
  rewrite <- type_shape. apply equality_type_formation_at_last_gap; assumption.
Qed.

Theorem directed_arrow_equality_chain_typed Σ Γ variance side W X a b z w u h k :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ a (mapT W X)) -> derivable Σ (j_tm Γ b (mapT W X)) ->
  derivable Σ (j_tm Γ z (arrv variance side W X a b)) ->
  derivable Σ (j_tm Γ w (arrv variance side W X a b)) ->
  derivable Σ (j_tm Γ u (arrv variance side W X a b)) ->
  derivable Σ (j_tm Γ h (eqT (arrv variance side W X a b) z w)) ->
  derivable Σ (j_tm Γ k (eqT (arrv variance side W X a b) w u)) ->
  derivable Σ (j_tm Γ (directed_arrow_equality_chain variance side W X a b z w u h k)
    (eqT (arrv variance side W X a b) z u)).
Proof.
  intros registry W_type X_type a_type b_type z_type w_type u_type h_type k_type.
  pose proof (directed_arrow_refl_typed Σ Γ variance side W X a b z registry z_type) as zz_type.
  pose proof (LaxCommaProjectionTransport.chain_typed Σ Γ variance side W X a b z w z h _
    W_type X_type a_type b_type z_type w_type z_type h_type zz_type) as reverse_type.
  exact (LaxCommaProjectionTransport.chain_typed Σ Γ variance side W X a b w z u _ k
    W_type X_type a_type b_type w_type z_type u_type reverse_type k_type).
Qed.
