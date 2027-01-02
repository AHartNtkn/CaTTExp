(* An equality contraction with a constant path motive returns its centre path. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ContractionReflexivityTyping EqualityTelescopeFormation PasteSubstitution
  Presupposition RecordedSourceActions RenamingSound RenamingSyntax ResultTypeFormation SourceSubstitution.
From CaTTExp.Derived Require Import EqualityMapCongruence OrdinaryContractionFrameComputation.
Import ListNotations.

Section Constant.
Context (g : nat) (W V a b : tm) (A : ty) (x h : tm).
Local Definition E := ePt true g A x.
Local Definition D := equality_path_frame true g A x.
Local Definition pt := equality_path_point g A x.
Local Definition base_type := eqm W V a b.
Local Definition action_type := eqm (wk 2 W) (wk 2 V) (wk 2 a) (wk 2 b).
Local Definition action y p := con (ordinary_motive E) action_type h [p;y].
Local Definition centre := conb (ordinary_motive E) action_type h.
Local Definition action_frame := ordinary_contraction_in_frame E action_type h.
Local Definition motive := eqq (wk 2 W) (wk 2 V) (wk 2 a) (wk 2 b) action_frame (wk 2 h).

Definition constant_map_path_contraction y p := con (ordinary_motive E) motive centre [p;y].

Local Lemma motive_at y p : motive[^ [p;y]] = eqq W V a b (action y p) h.
Proof.
  unfold motive. rewrite subst_eqq, !(SourceSubstitution.subst_args_cancel_wk [p;y]).
  unfold action_frame, action. now rewrite instantiate_ordinary_contraction_in_frame by reflexivity.
Qed.

Theorem constant_map_path_contraction_typed Σ Γ y p :
  definitions_ok Σ ->
  derivable Σ (j_ty Γ A) -> derivable Σ (j_tm Γ x A) -> derivable Σ (j_tm Γ y A) ->
  side_holds (s_gap Eq g A) -> derivable Σ (j_tm Γ p (equality_path_type true g A x y)) ->
  derivable Σ (j_tm Γ h base_type) ->
  derivable Σ (j_tm Γ (constant_map_path_contraction y p) (eqq W V a b (action y p) h)).
Proof.
  intros checked A_type x_type y_type gap p_type ht.
  pose proof (equality_path_contraction Σ Γ true g A x A_type x_type gap) as contract.
  destruct (equality_telescope_formation Σ Γ true g A x _ _ checked contract) as (frame & _).
  change (derivable Σ (j_ctx (D ++ Γ))) in frame.
  assert (length_D : length D = 2) by reflexivity.
  pose proof (weaken_typed_term_aligned Σ Γ D _ _ checked frame ht) as weakened.
  rewrite length_D in weakened.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked weakened)) as type_formed.
  assert (point_ht: derivable Σ (j_tm Γ h (action_type[^ pt]))).
  { unfold action_type, base_type, pt, equality_path_point.
    rewrite subst_eqm, !SourceSubstitution.subst_args_cancel_wk. exact ht. }
  pose proof (equality_path_beta_typed Σ Γ true g A x action_type h A_type x_type gap type_formed
    ltac:(unfold action_type, base_type; discriminate) point_ht) as beta_type.
  pose proof (ordinary_contraction_in_frame_typed Σ Γ E D pt action_type h checked contract frame beta_type) as framed.
  assert (formed : derivable Σ (j_ty (D ++ Γ) motive)).
  { unfold motive. exact (equality_type_formation_at_last_gap Σ (D ++ Γ) action_type action_frame (wk 2 h)
      type_formed framed weakened). }
  assert (pasted : derivable Σ (j_tm Γ centre (motive[^ pt]))).
  { unfold pt, equality_path_point. rewrite motive_at.
    change (derivable Σ (j_tm Γ centre
      (eqT (action_type[^ [refl_at g A x;x]]) (action x (refl_at g A x)) h))) in beta_type.
    unfold action_type, base_type in beta_type.
    now rewrite subst_eqm, !SourceSubstitution.subst_args_cancel_wk in beta_type. }
  rewrite <- motive_at. unfold constant_map_path_contraction, E.
  apply equality_path_eliminate_typed; try assumption. discriminate.
Qed.
End Constant.
