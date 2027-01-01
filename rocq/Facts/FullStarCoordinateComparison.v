(* Projection normalization for the comma morphism (Def 19, §8). *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ConeSubstitution FullStarSourceSquareTyping PasteSubstitution
  Presupposition PullbackSquarePastingLaws SelfPullDataSubstitution SubstitutionJudgment
  TransportSourceCommaMorphism UnaryArrowTransport.
Import ListNotations.

Local Lemma projection_to_morphism_substitution f W X x u w d p :
  sub f (PullbackConeComparison.projection_to_morphism W X x u w d p) =
  PullbackConeComparison.projection_to_morphism
    (sub f W) (sub f X) (sub f x) (sub f u) (sub f w) (sub f d) (sub f p).
Proof. reflexivity. Qed.

Local Lemma total_coordinate_type_substitution f W U E X k u p e d drop beta :
  sub_ty f (TransportSourceCommaMorphism.source_coordinate_type W U E X k u p e d drop beta) =
  TransportSourceCommaMorphism.source_coordinate_type (sub f W) (sub f U) (sub f E) (sub f X)
    (sub f k) (sub f u) (sub f p) (sub f e) (sub f d) (sub f drop) (sub f beta).
Proof.
  unfold TransportSourceCommaMorphism.source_coordinate_type, TransportSourceCommaMorphism.coordinate_paste,
    eqq, eqm, mapT. cbn zeta.
  rewrite !subst_eqT, subst_Lc, FullStarSourceSquareTyping.source_square_total_beta_substitution,
    projection_to_morphism_substitution.
  now rewrite !subst_thenm.
Qed.

Lemma full_star_source_coordinate_typed Σ Γ W U E X k u p e d drop beta :
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ U star) ->
  derivable Σ (j_tm Γ E star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ k (mapT W U)) -> derivable Σ (j_tm Γ u (mapT U E)) ->
  derivable Σ (j_tm Γ p (mapT E X)) -> derivable Σ (j_tm Γ e (mapT W E)) ->
  derivable Σ (j_tm Γ d (mapT W E)) ->
  derivable Σ (j_tm Γ drop (eqm W E d e)) ->
  derivable Σ (j_tm Γ beta (eqm W E (thenm W U E k u) e)) ->
  derivable Σ (j_tm Γ (TransportSourceCommaMorphism.source_coordinate_check W U E X k u p e d drop beta)
    (TransportSourceCommaMorphism.source_coordinate_type W U E X k u p e d drop beta)).
Proof.
  intros W_type U_type E_type X_type k_type u_type p_type e_type d_type drop_type beta_type.
  set (D := tel_ctx TransportSourceCommaMorphism.total_parameters).
  set (T := TransportSourceCommaMorphism.source_coordinate_type (var 10) (var 9) (var 8) (var 7)
    (var 6) (var 5) (var 4) (var 3) (var 2) (var 1) (var 0)).
  set (args := [beta;drop;d;e;p;u;k;X;E;U;W]).
  assert (result : T[^args] = TransportSourceCommaMorphism.source_coordinate_type W U E X k u p e d drop beta).
  { unfold T. now rewrite total_coordinate_type_substitution. }
  rewrite <- result.
  change (derivable Σ (j_tm Γ (coh D T args) (T[^args]))).
  apply (checked_pasting_coherence _ _ _ _ _ 40 28).
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - unfold args, D, TransportSourceCommaMorphism.total_parameters.
    repeat (apply arguments_ext_iff; split; [|assumption]).
    apply arguments_empty_iff. exact (term_context _ _ _ _ W_type).
Qed.

Local Definition span_type W X u v_ w d p :=
  let q := PullbackConeComparison.projection_to_morphism W X w u v_ d p in
  eqq W X v_ w (span (mH W X) u v_ w q d) p.

Lemma full_star_target_coordinate_typed Σ Γ W X u v_ w d p :
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ u (mapT W X)) -> derivable Σ (j_tm Γ v_ (mapT W X)) ->
  derivable Σ (j_tm Γ w (mapT W X)) ->
  derivable Σ (j_tm Γ d (eqm W X u w)) -> derivable Σ (j_tm Γ p (eqm W X v_ w)) ->
  derivable Σ (j_tm Γ (TransportSourceCommaMorphism.coordinate_span_check W X u v_ w d p)
    (span_type W X u v_ w d p)).
Proof.
  intros W_type X_type u_type v_type w_type d_type p_type.
  set (D := tel_ctx [star; star; maps [var 0] (var 1); maps [var 0] (var 1); maps [var 0] (var 1);
    eqm (var 0) (var 1) (var 2) (var 4); eqm (var 0) (var 1) (var 3) (var 4)]).
  set (T := span_type (var 6) (var 5) (var 4) (var 3) (var 2) (var 1) (var 0)).
  set (args := [p;d;w;v_;u;X;W]).
  assert (result : T[^args] = span_type W X u v_ w d p).
  { unfold T, span_type, eqq, eqm, mapT. cbn zeta.
    now rewrite !subst_eqT, SelfPullDataSubstitution.subst_span, subst_mH, projection_to_morphism_substitution. }
  rewrite <- result.
  change (derivable Σ (j_tm Γ (coh D T args) (T[^args]))).
  apply (checked_pasting_coherence _ _ _ _ _ 30 22).
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - unfold args, D.
    repeat (apply arguments_ext_iff; split; [|assumption]).
    apply arguments_empty_iff. exact (term_context _ _ _ _ W_type).
Qed.
