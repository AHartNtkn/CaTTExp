(* Compare a map-valued contraction with another path in the same equality frame. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ContractionReflexivityTyping EqualityTelescopeFormation PasteSubstitution
  Presupposition PullbackConeComparison ResidualFormation RecordedSourceActions RenamingSound RenamingSyntax
  ResultTypeFormation SourceSubstitution.
From CaTTExp.Derived Require Import EqualityMapCongruence OrdinaryContractionFrameComputation.
Import ListNotations.

Section Compare.
Context (g : nat) (W U z : tm) (A : ty) (x Z h given : tm).
Local Definition E := ePt true g A x.
Local Definition D := equality_path_frame true g A x.
Local Definition pt := equality_path_point g A x.
Local Definition action_type := eqm (wk 2 W) (wk 2 U) (wk 2 z) Z.
Local Definition action y p := con (ordinary_motive E) action_type h [p;y].
Local Definition centre := conb (ordinary_motive E) action_type h.
Local Definition action_frame := ordinary_contraction_in_frame E action_type h.
Local Definition motive := eqq (wk 2 W) (wk 2 U) (wk 2 z) Z action_frame given.
Local Definition point_given := given[! pt].
Local Definition Z_point := Z[! pt].
Local Definition centre_path e :=
  PullbackConeComparison.square_chain W U z Z_point
    (action x (refl_at g A x)) h point_given centre e.

Definition map_path_frame_comparison e y p := con (ordinary_motive E) motive (centre_path e) [p;y].

Local Lemma action_type_at y p : action_type[^ [p;y]] = eqm W U z (Z[! [p;y]]).
Proof.
  unfold action_type. rewrite subst_eqm. now rewrite !(SourceSubstitution.subst_args_cancel_wk [p;y]).
Qed.
Local Lemma motive_at y p : motive[^ [p;y]] = eqq W U z (Z[! [p;y]]) (action y p) (given[! [p;y]]).
Proof.
  unfold motive. rewrite subst_eqq, !(SourceSubstitution.subst_args_cancel_wk [p;y]).
  unfold action_frame, action. now rewrite instantiate_ordinary_contraction_in_frame by reflexivity.
Qed.

Theorem map_path_frame_comparison_typed Σ Γ e y p :
  definitions_ok Σ ->
  derivable Σ (j_ty Γ A) -> derivable Σ (j_tm Γ x A) -> derivable Σ (j_tm Γ y A) ->
  side_holds (s_gap Eq g A) -> derivable Σ (j_tm Γ p (equality_path_type true g A x y)) ->
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ U star) -> derivable Σ (j_tm Γ z (mapT W U)) ->
  derivable Σ (j_tm (D ++ Γ) Z (mapT (wk 2 W) (wk 2 U))) ->
  derivable Σ (j_tm (D ++ Γ) given action_type) ->
  derivable Σ (j_tm Γ h (eqm W U z Z_point)) ->
  derivable Σ (j_tm Γ e (eqq W U z Z_point h point_given)) ->
  derivable Σ (j_tm Γ (map_path_frame_comparison e y p) (eqq W U z (Z[! [p;y]]) (action y p) (given[! [p;y]]))).
Proof.
  intros checked A_type x_type y_type gap p_type Wt Ut zt Zt given_t ht et.
  pose proof (equality_path_contraction Σ Γ true g A x A_type x_type gap) as contract.
  pose proof (term_context _ _ _ _ Zt) as frame.
  pose proof (fun t B typed => weaken_typed_term_aligned Σ Γ D t B checked frame typed) as weak.
  change (length D) with 2 in weak.
  assert (formed : derivable Σ (j_ty (D ++ Γ) action_type)).
  { unfold action_type.
    apply equality_type_formation_at_last_gap; [|exact (weak _ _ zt)|exact Zt].
    apply maps_formation_iff. split; [exact frame|]. split; [exact (weak _ _ Ut)|].
    constructor; [exact (weak _ _ Wt)|constructor]. }
  assert (point_ht: derivable Σ (j_tm Γ h (action_type[^ pt]))).
  { unfold pt, equality_path_point. now rewrite action_type_at. }
  pose proof (equality_path_beta_typed Σ Γ true g A x action_type h A_type x_type gap formed
    ltac:(discriminate) point_ht) as beta_type.
  pose proof (ordinary_contraction_in_frame_typed Σ Γ E D pt action_type h checked contract frame beta_type) as framed.
  assert (motive_t : derivable Σ (j_ty (D ++ Γ) motive)).
  { unfold motive. exact (equality_type_formation_at_last_gap Σ (D ++ Γ) action_type action_frame given
      formed framed given_t). }
  unfold pt, equality_path_point in beta_type. rewrite action_type_at in beta_type.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked beta_type)) as beta_formed.
  apply typed_cell_endpoints in beta_formed as [at_point _].
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked et)) as e_formed.
  apply typed_cell_endpoints in e_formed as [_ point_given_t].
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked ht)) as h_formed.
  apply typed_cell_endpoints in h_formed as [_ Z_point_t].
  assert (pasted : derivable Σ (j_tm Γ (centre_path e) (motive[^ pt]))).
  { unfold pt, equality_path_point. rewrite motive_at.
    exact (PullbackConeComparison.square_chain_typed Σ Γ W U z Z_point _ _ _ _ _ Wt Ut zt Z_point_t
      at_point ht point_given_t beta_type et). }
  rewrite <- motive_at. unfold map_path_frame_comparison, E.
  apply equality_path_eliminate_typed; try assumption. discriminate.
Qed.
End Compare.
