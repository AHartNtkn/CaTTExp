(* Composing paths of family maps by equality elimination (Def 19, §8). *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import DependentPairPaths DependentPairPathTyping EqualityPathTransport InverseResidualSubstitution ConeSubstitution
  EqualityPointElimination FamilyMapPastingTyping ResultTypeFormation Substitution.
Import ListNotations.

Lemma composed_family_map_path_typed Σ Γ W E x y z p q :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ x (mapT W E)) -> derivable Σ (j_tm Γ y (mapT W E)) ->
  derivable Σ (j_tm Γ z (mapT W E)) -> derivable Σ (j_tm Γ p (eqm W E x y)) ->
  derivable Σ (j_tm Γ q (eqm W E y z)) ->
  derivable Σ (j_tm Γ (composed_path (mapT W E) x y z p q) (eqm W E x z)).
Proof.
  intros checked x_type y_type z_type p_type q_type.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked x_type)) as A_type.
  pose proof (equality_path_rebase_typed Σ Γ true 1 (mapT W E) x y z p q checked A_type
    (DependentPairPathTyping.unary_equality_gap Σ W E) x_type y_type z_type p_type q_type) as path.
  unfold equality_path_rebase, equality_point_transport in path.
  rewrite FamilyMapPastingTyping.path_composition_motive in path. exact path.
Qed.

Lemma composed_family_map_path_beta_typed Σ Γ W E x y p :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ x (mapT W E)) -> derivable Σ (j_tm Γ y (mapT W E)) ->
  derivable Σ (j_tm Γ p (eqm W E x y)) ->
  derivable Σ (j_tm Γ (composed_path_beta (mapT W E) x y p)
    (eqq W E x y (composed_path (mapT W E) x y y p (reflT (mapT W E) y)) p)).
Proof.
  intros checked x_type y_type p_type.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked x_type)) as A_type.
  pose proof (DependentPairPathTyping.unary_equality_gap Σ W E) as gap.
  pose proof (equality_point_type_formed Σ Γ true 1 (mapT W E) x checked A_type gap x_type) as family.
  assert (cells : derivable Σ (j_side (s_cells (wk_ty 1 (eq_point_type true 1 (mapT W E) x))))).
  { eapply derive; [apply r_side|constructor]. discriminate. }
  assert (seed : derivable Σ (j_tm Γ p ((eq_point_type true 1 (mapT W E) x)[^ [y]]))).
  { now rewrite EqualityPointElimination.point_argument_type. }
  pose proof (equality_point_transport_beta_typed Σ Γ true 1 (mapT W E) y (eq_point_type true 1 (mapT W E) x) p
    checked A_type y_type gap family cells seed) as beta.
  unfold equality_point_transport_beta, equality_point_transport in beta.
  rewrite FamilyMapPastingTyping.path_composition_motive, EqualityPointElimination.point_argument_type in beta.
  exact beta.
Qed.

Lemma composed_family_map_path_substitution f W E x y z p q :
  sub f (composed_path (mapT W E) x y z p q) =
  composed_path (mapT (sub f W) (sub f E)) (sub f x) (sub f y) (sub f z) (sub f p) (sub f q).
Proof.
  assert (path_shape : forall W E x y z p q,
    equality_path_rebase true 1 (mapT W E) x y z p q = composed_path (mapT W E) x y z p q).
  { intros. unfold equality_path_rebase, equality_point_transport.
    now rewrite FamilyMapPastingTyping.path_composition_motive. }
  rewrite <- (path_shape W E x y z p q), equality_path_rebase_substitution.
  replace (sub_ty f (mapT W E)) with (mapT (sub f W) (sub f E)) by (unfold mapT; reflexivity).
  exact (path_shape (sub f W) (sub f E) (sub f x) (sub f y) (sub f z) (sub f p) (sub f q)).
Qed.
