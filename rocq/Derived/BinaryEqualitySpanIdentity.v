(* The native binary equality span of a path with itself is reflexive. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ContractionReflexivity ContractionReflexivityTyping EqualityCongruenceTyping
  EqualityTelescopeFormation InverseResidualSubstitution OrderedTensorDirectBeta OrderedTensorEtaEndpoint PasteSubstitution Presupposition
  ResultTypeFormation SourceSubstitution RenamingSound TypedRenaming TermFormation.
From CaTTExp.Derived Require Import EqualityMapCongruence.
Import ListNotations.

Section Identity.
Context (A B X u : tm).
Local Definition T := maps [A;B] X.
Local Definition F := equality_path_frame true 2 T u.
Local Definition id := reflT T u.
Local Definition span x path := equality_span_map [A;B] X u x x path path.
Local Definition motive :=
  let w := wk 2 in
  let point := var 1 in
  let path := var 0 in
  let carrier := maps [w A;w B] (w X) in
  eqT (eqT carrier point point)
    (equality_span_map [w A;w B] (w X) (w u) point point path path) (reflT carrier point).
Local Definition centre_motive := eqT (wk_ty 2 T) (var 1) (wk 2 u).
Local Definition centre_beta := conb (ordinary_motive (ePt true 2 T u)) centre_motive id.
Definition binary_equality_span_identity x path :=
  con (ordinary_motive (ePt true 2 T u)) motive centre_beta [path;x].

Local Lemma motive_at x h :
  motive[^ [h;x]] = eqT (eqT T x x) (span x h) (reflT T x).
Proof.
  unfold motive, span. cbv zeta.
  rewrite !ConeSubstitution.subst_eqT, ConeSubstitution.subst_reflT,
    OrderedTensorEtaEndpoint.equality_span_substitution.
  rewrite !InverseResidualSubstitution.subst_maps. cbn [sub_args map].
  repeat rewrite (SourceSubstitution.subst_args_cancel_wk [h;x]). reflexivity.
Qed.

Theorem binary_equality_span_identity_typed Σ Γ x h :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ A star) -> derivable Σ (j_tm Γ B star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ u T) -> derivable Σ (j_tm Γ x T) -> derivable Σ (j_tm Γ h (eqT T u x)) ->
  derivable Σ (j_tm Γ (binary_equality_span_identity x h) (eqT (eqT T x x) (span x h) (reflT T x))).
Proof.
  intros registry At Bt Xt ut xt ht.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry ut)) as base.
  assert (gap : side_holds (s_gap Eq 2 T)) by (split; [discriminate|apply Nat.le_refl]).
  pose proof (equality_path_contraction Σ Γ true 2 T u base ut gap) as contract.
  destruct (equality_telescope_formation Σ Γ true 2 T u _ _ registry contract) as [frame _].
  change (derivable Σ (j_ctx (F ++ Γ))) in frame.
  pose proof (fun x B typed => weaken_typed_term_aligned Σ Γ F x B registry frame typed) as weak.
  change (length F) with 2 in weak.
  pose proof (variable_derivable Σ (F ++ Γ) 1 T frame eq_refl) as var1_t.
  pose proof (variable_derivable Σ (F ++ Γ) 0
    (equality_path_type true 2 (wk_ty 1 T) (wk 1 u) (var 0)) frame eq_refl) as var0_t.
  change (derivable Σ (j_tm (F ++ Γ) (var 0) (cell Eq 2 (wk_ty 1 (wk_ty 1 T)) (wk 1 (wk 1 u)) (var 1)))) in var0_t.
  rewrite wk_ty_plus, wk_add in var0_t.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry var1_t)) as base_w.
  pose proof (equality_span_map_typed Σ (F ++ Γ) [wk 2 A;wk 2 B] (wk 2 X) (wk 2 u) (var 1) (var 1)
    (var 0) (var 0) registry base_w (weak _ _ ut) var1_t var1_t var0_t var0_t) as span_w.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry span_w)) as loop_w.
  pose proof (refl_at_typed Σ (F ++ Γ) 2 _ _ _ loop_w) as id_w.
  assert (motive_t : derivable Σ (j_ty (F ++ Γ) motive)).
  { unfold motive. exact (equality_type_formation_at_last_gap _ _ _ _ _ loop_w span_w id_w). }
  assert (centre_motive_t : derivable Σ (j_ty (F ++ Γ) centre_motive)).
  { unfold centre_motive.
    exact (equality_type_formation_at_last_gap _ _ _ _ _ base_w var1_t (weak _ _ ut)). }
  assert (centre_input : derivable Σ (j_tm Γ id (centre_motive[^ equality_path_point 2 T u]))).
  { unfold centre_motive, equality_path_point. rewrite ConeSubstitution.subst_eqT,
      EqualityCongruenceTyping.cancel_type_weakening, !(SourceSubstitution.subst_args_cancel_wk [_;u]).
    exact (refl_at_typed Σ Γ 2 T u u (equality_type_formation_at_last_gap _ _ _ _ _ base ut ut)). }
  pose proof (equality_path_beta_typed Σ Γ true 2 T u centre_motive id base ut gap centre_motive_t
    ltac:(discriminate) centre_input) as beta.
  assert (centre_t : derivable Σ (j_tm Γ centre_beta (motive[^ equality_path_point 2 T u]))).
  { unfold equality_path_point. rewrite motive_at.
    unfold equality_path_point, centre_motive in beta.
    rewrite ConeSubstitution.subst_eqT, EqualityCongruenceTyping.cancel_type_weakening,
      !(SourceSubstitution.subst_args_cancel_wk [_;u]) in beta.
    exact beta. }
  pose proof (equality_path_eliminate_typed Σ Γ true 2 T u motive centre_beta x h base ut gap motive_t
    ltac:(discriminate) centre_t xt ht) as typed.
  now rewrite motive_at in typed.
Qed.
End Identity.
