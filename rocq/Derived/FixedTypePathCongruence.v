(* Apply equality of inputs to a term of constant result type. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ConeSubstitution EqualityCongruenceTyping EqualityTelescopeFormation
  Presupposition RenamingSound ResultTypeFormation SourceSubstitution.
From CaTTExp.Derived Require Import EqualityMapCongruence.
Import ListNotations.

Section Congruence.
Context (g : nat) (A B : ty) (F x : tm).
Local Definition image y := F[! [y]].
Local Definition family := eqT (wk_ty 1 B) (wk 1 (image x)) F.
Definition fixed_type_path_congruence y e identity :=
  equality_path_transport true g A family x identity y e.

Local Lemma family_at y : family[^ [y]] = eqT B (image x) (image y).
Proof.
  unfold family, image. rewrite subst_eqT.
  now rewrite EqualityCongruenceTyping.cancel_type_weakening, (SourceSubstitution.subst_args_cancel_wk [y]).
Qed.

Theorem fixed_type_path_congruence_typed Σ Γ y e identity :
  definitions_ok Σ ->
  derivable Σ (j_ty Γ A) -> derivable Σ (j_ty Γ B) ->
  side_holds (s_gap Eq g A) ->
  derivable Σ (j_tm Γ x A) -> derivable Σ (j_tm Γ y A) ->
  derivable Σ (j_tm Γ e (equality_path_type true g A x y)) ->
  derivable Σ (j_tm (A :: Γ) F (wk_ty 1 B)) ->
  derivable Σ (j_tm Γ identity (eqT B (image x) (image x))) ->
  side_holds (s_cells (wk_ty 1 family)) ->
  derivable Σ (j_tm Γ (fixed_type_path_congruence y e identity) (eqT B (image x) (image y))).
Proof.
  intros registry At Bt gap xt yt et Ft id valid.
  pose proof (term_context _ _ _ _ Ft) as frame.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry Ft)) as weak_B.
  pose proof (substitute_bound_term Σ Γ A (wk_ty 1 B) F x registry xt Ft) as source.
  rewrite EqualityCongruenceTyping.cancel_type_weakening in source.
  pose proof (weaken_typed_term_aligned Σ Γ [A] (image x) B registry frame source) as source_w.
  assert (family_formed : derivable Σ (j_ty (A :: Γ) family)).
  { unfold family. exact (equality_type_formation_at_last_gap _ _ _ _ _ weak_B source_w Ft). }
  assert (id_at : derivable Σ (j_tm Γ identity (family[^ [x]]))) by now rewrite family_at.
  pose proof (Logic.proj1 (equality_path_transport_typed Σ Γ true g A family x identity y e
    registry At xt gap family_formed valid id_at yt et)) as compared.
  now rewrite family_at in compared.
Qed.
End Congruence.
