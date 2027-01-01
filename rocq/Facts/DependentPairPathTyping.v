(* Moving the second component of a family map along an equality of maps (Def 19, §8). *)
From Stdlib Require Import List Lia.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ContractionReflexivityTyping
  EqualityPointElimination EqualityTelescopeFormation PasteSubstitution Presupposition ProductProjectionTyping
  PullbackPairProjection RenamingSound ResultTypeFormation ResidualFormation RenamingSyntax SourceSubstitution Substitution TermFormation.
From CaTTExp.Facts Require Import TypedRenaming.
Import ListNotations.

Local Lemma under1_is_weakening A : under1 A = wk_ty 1 A.
Proof. unfold under1, wk_ty. apply ren_ty_ext. intros [|i]; [reflexivity|lia]. Qed.

Local Lemma unary_equality_gap Σ W E :
  derivable Σ (j_side (s_gap Eq 1 (mapT W E))).
Proof. eapply derive; [apply r_side; cbn; split; [discriminate|lia]|constructor]. Qed.

Local Lemma nonstar_weakened_side Σ B :
  B <> star -> derivable Σ (j_side (s_cells (wk_ty 1 B))).
Proof.
  intro cells. eapply derive; [apply r_side|constructor].
  destruct B; cbn in *; congruence.
Qed.

Theorem moved_family_map_typed Σ Γ W E B x y s p :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ x (mapT W E)) -> derivable Σ (j_tm Γ y (mapT W E)) ->
  derivable Σ (j_tm Γ p (eqm W E x y)) ->
  derivable Σ (j_ty (mapT W E :: Γ) B) -> B <> star ->
  derivable Σ (j_tm Γ s (B[^ [x]])) ->
  derivable Σ (j_tm Γ (moved (mapT W E) B x s y p) (B[^ [y]])).
Proof.
  intros checked x_type y_type p_type family cells s_type.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked x_type)) as A_type.
  unfold moved. rewrite under1_is_weakening.
  exact (equality_point_transport_typed Σ Γ true 1 (mapT W E) x y p B s
    checked A_type x_type (unary_equality_gap Σ W E) family
    (nonstar_weakened_side Σ B cells) s_type y_type p_type).
Qed.

Lemma family_condition_instance W E X p z t :
  (PullbackPairProjection.family_condition W E X z p)[^ [t]] =
  eqm W X (thenm W E X t p) z.
Proof.
  unfold PullbackPairProjection.family_condition.
  change ((eqm (wk 1 W) (wk 1 X) (thenm (wk 1 W) (wk 1 E) (wk 1 X) (var 0) (wk 1 p)) (wk 1 z))[^ [t]] =
    eqm W X (thenm W E X t p) z).
  assert (cancel : forall u, sub (at_ [t]) (wk 1 u) = u).
  { intro u. exact (SourceSubstitution.subst_args_cancel_wk [t] u). }
  rewrite subst_eqm, subst_thenm, !cancel. reflexivity.
Qed.

Theorem family_condition_formed Σ Γ W E X p z :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ E star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ p (mapT E X)) -> derivable Σ (j_tm Γ z (mapT W X)) ->
  derivable Σ (j_ty (mapT W E :: Γ) (PullbackPairProjection.family_condition W E X z p)).
Proof.
  intros checked W_type E_type X_type p_type z_type.
  assert (A_type : derivable Σ (j_ty Γ (mapT W E))).
  { apply maps_formation_iff. repeat split; try assumption.
    - exact (term_context _ _ _ _ W_type).
    - now constructor. }
  set (A := mapT W E).
  pose proof (reflexivity_context_extend Σ Γ A A_type) as frame.
  pose proof (fun t B typed => weaken_typed_term_aligned Σ Γ [A] t B checked frame typed) as weaken.
  pose proof (weaken _ _ W_type) as W'.
  pose proof (weaken _ _ E_type) as E'.
  pose proof (weaken _ _ X_type) as X'.
  pose proof (weaken _ _ p_type) as p'.
  pose proof (weaken _ _ z_type) as z'.
  pose proof (variable_derivable Σ (A :: Γ) 0 A frame eq_refl) as arg.
  unfold PullbackPairProjection.family_condition.
  apply equality_type_formation_at_last_gap.
  - apply maps_formation_iff. repeat split; try assumption. now constructor.
  - exact (thenm_typed _ _ _ _ _ _ _ W' E' X' arg p').
  - exact z'.
Qed.
