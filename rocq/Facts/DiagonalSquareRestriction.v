(* The diagonal's pullback square has the reflected compatibility after any restriction. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ContractionReflexivity ContractionReflexivityTyping Presupposition EqualityTelescopeFormation
  ProductProjectionTyping PullbackFormation PullbackSquareProjectionRestriction ResidualFormation.
Import ListNotations.

Definition diagonal_square_seed X B p :=
  reflT (maps [X] B) (thenm X X B (id_ob X) p).

Theorem diagonal_square_seed_typed Σ Γ X B p :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ X star) -> derivable Σ (j_tm Γ B star) ->
  derivable Σ (j_tm Γ p (maps [X] B)) ->
  derivable Σ (j_tm Γ (diagonal_square_seed X B p)
    (eqm X B (thenm X X B (id_ob X) p) (thenm X X B (id_ob X) p))).
Proof.
  intros checked X_typed B_typed p_typed.
  pose proof (object_identity_typed _ _ _ X_typed) as id_typed.
  assert (map_formed : derivable Σ (j_ty Γ (maps [X] B))).
  { apply maps_formation_iff. split.
    - eapply Presupposition.term_context. exact X_typed.
    - split; [exact B_typed|now constructor]. }
  pose proof (thenm_typed _ _ _ _ _ _ _ X_typed X_typed B_typed id_typed p_typed) as posted.
  unfold diagonal_square_seed, reflT. eapply (refl_at_typed Σ Γ 1).
  exact (equality_type_formation_at_last_gap Σ Γ _ _ _ map_formed posted posted).
Qed.

Definition diagonal_square_restriction X B p W g :=
  pullback_square_projection_restriction X X B p p X (id_ob X) (id_ob X)
    (diagonal_square_seed X B p) W g.

Theorem diagonal_square_restriction_typed Σ Γ X B p W g :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ X star) -> derivable Σ (j_tm Γ B star) ->
  derivable Σ (j_tm Γ p (maps [X] B)) ->
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ g (maps [W] X)) ->
  derivable Σ (j_tm Γ (diagonal_square_restriction X B p W g)
    (pullback_square_projection_restriction_type X X B p p X (id_ob X) (id_ob X)
      (diagonal_square_seed X B p) W g)).
Proof.
  intros checked X_typed B_typed p_typed W_typed g_typed.
  pose proof (object_identity_typed _ _ _ X_typed) as id_typed.
  pose proof (diagonal_square_seed_typed Σ Γ X B p checked X_typed B_typed p_typed) as seed_typed.
  exact (pullback_square_projection_restriction_typed X X B p p X (id_ob X) (id_ob X)
    (diagonal_square_seed X B p) W g Σ Γ checked X_typed X_typed B_typed p_typed p_typed
    X_typed id_typed id_typed seed_typed W_typed g_typed).
Qed.
