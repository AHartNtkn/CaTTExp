(* Equality elimination for composing two movements of a family equation (Def 19, §8). *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ContractionReflexivity ContractionReflexivityTyping DependentPairPaths DependentPairPathTyping
 EqualityCongruenceTyping EqualityPathTransport EqualityPointElimination EqualityTelescopeFormation
 FamilyMapPastingTyping FamilyPostedSquareTyping FamilyPairContextFormation FamilyPairMovementCongruence FamilyPairPathComposition
 PasteSubstitution Presupposition PullbackSquarePastingLaws SubstitutionJudgment PullbackPairProjection RenamingSound ResultTypeFormation SourceSubstitution
 ConeSubstitution StructurePairSubstitution TermFormation TypedRenaming.
Import ListNotations.

Local Definition motive W E X p z x y c h :=
  DependentPairPaths.moved_composed_motive (mapT W E) (PullbackPairProjection.family_condition W E X z p) x y c h.

Local Lemma motive_instance W E X p z x y t c h k :
  let A := mapT W E in let B := PullbackPairProjection.family_condition W E X z p in
  (motive W E X p z x y c h)[^ [k;t]] =
  eqT (B[^ [t]]) (moved A B x c t (DependentPairPaths.composed_path A x y t h k))
    (moved A B y (moved A B x c y h) t k).
Proof.
  intros A B. unfold motive, DependentPairPaths.moved_composed_motive. cbv zeta.
  rewrite family_condition_weaken, !family_condition_instance, subst_eqT, subst_eqm, subst_thenm,
    !moved_substitution, !family_condition_substitution.
  change (wk_ty 2 (mapT W E)) with (mapT (wk 2 W) (wk 2 E)).
  rewrite composed_family_map_path_substitution.
  assert (cancel : forall u, sub (at_ [k;t]) (wk 2 u) = u)
    by exact (SourceSubstitution.subst_args_cancel_wk [k;t]).
  change (mapT (wk 2 W) (wk 2 E)) with (wk_ty 2 A).
  assert (type_cancel : (wk_ty 2 A)[^ [k;t]] = A) by exact (EqualityCongruenceTyping.cancel_type_weakening A [k;t]).
  rewrite type_cancel, !cancel.
  unfold B. now rewrite family_condition_instance.
Qed.

Local Lemma motive_formed Σ Γ W E X p z x y c h :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ E star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ p (mapT E X)) -> derivable Σ (j_tm Γ z (mapT W X)) ->
  let A := mapT W E in let B := PullbackPairProjection.family_condition W E X z p in
  derivable Σ (j_tm Γ x A) -> derivable Σ (j_tm Γ y A) ->
  derivable Σ (j_tm Γ h (eqm W E x y)) ->
  derivable Σ (j_tm Γ c (B[^ [x]])) ->
  derivable Σ (j_ty (eq_point_type true 1 A y :: A :: Γ) (motive W E X p z x y c h)).
Proof.
  intros checked W_type E_type X_type p_type z_type A B x_type y_type h_type c_type.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked y_type)) as A_type.
  pose proof (family_condition_formed Σ Γ W E X p z checked W_type E_type X_type p_type z_type) as B_type.
  pose proof (moved_family_map_typed Σ Γ W E B x y c h checked x_type y_type h_type B_type
    ltac:(discriminate) c_type) as m_type.
  pose proof (EqualityPathTransport.equality_point_transport_motive_formed Σ Γ true 1 A y B checked A_type
    y_type (DependentPairPathTyping.unary_equality_gap Σ W E) B_type) as ambient.
  pose proof (type_context _ _ _ ambient) as frame.
  set (D := [eq_point_type true 1 A y; A]).
  pose proof (fun t C typed => weaken_typed_term_aligned Σ Γ D t C checked frame typed) as weaken.
  pose proof (variable_derivable Σ (D ++ Γ) 1 A frame eq_refl) as endpoint.
  pose proof (variable_derivable Σ (D ++ Γ) 0 (eq_point_type true 1 A y) frame eq_refl) as path.
  unfold A in path. rewrite FamilyMapPastingTyping.path_composition_motive in path.
  set (B' := PullbackPairProjection.family_condition (wk 2 W) (wk 2 E) (wk 2 X) (wk 2 z) (wk 2 p)).
  pose proof (family_condition_formed Σ (D ++ Γ) (wk 2 W) (wk 2 E) (wk 2 X) (wk 2 p) (wk 2 z)
    checked (weaken _ _ W_type) (weaken _ _ E_type) (weaken _ _ X_type)
    (weaken _ _ p_type) (weaken _ _ z_type)) as B'_type.
  pose proof (weaken _ _ c_type) as c'.
  pose proof (weaken _ _ m_type) as m'.
  unfold B in c', m'. rewrite family_condition_instance in c', m'.
  assert (c_at : derivable Σ (j_tm (D ++ Γ) (wk 2 c) (B'[^ [wk 2 x]]))).
  { unfold B'. now rewrite family_condition_instance. }
  assert (m_at : derivable Σ (j_tm (D ++ Γ) (wk 2 (moved A B x c y h)) (B'[^ [wk 2 y]]))).
  { unfold B'. now rewrite family_condition_instance. }
  pose proof (composed_family_map_path_typed Σ (D ++ Γ) (wk 2 W) (wk 2 E) (wk 2 x) (wk 2 y)
    (var 1) (wk 2 h) (var 0) checked (weaken _ _ x_type) (weaken _ _ y_type) endpoint (weaken _ _ h_type) path) as paste.
  pose proof (moved_family_map_typed Σ (D ++ Γ) (wk 2 W) (wk 2 E) B' (wk 2 x) (var 1) (wk 2 c) _
    checked (weaken _ _ x_type) endpoint paste B'_type ltac:(discriminate) c_at) as left.
  pose proof (moved_family_map_typed Σ (D ++ Γ) (wk 2 W) (wk 2 E) B' (wk 2 y) (var 1)
    (wk 2 (moved A B x c y h)) (var 0) checked (weaken _ _ y_type) endpoint path B'_type
    ltac:(discriminate) m_at) as right.
  unfold motive, DependentPairPaths.moved_composed_motive. cbv zeta.
  rewrite family_condition_weaken.
  exact (equality_type_formation_at_last_gap _ _ _ _ _
    (Logic.proj2 (term_presupposition _ _ _ _ checked left)) left right).
Qed.

Local Lemma square_span_typed Σ Γ W X a b l m r f g :
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ a (mapT W X)) -> derivable Σ (j_tm Γ b (mapT W X)) ->
  derivable Σ (j_tm Γ l (eqm W X a b)) -> derivable Σ (j_tm Γ m (eqm W X a b)) ->
  derivable Σ (j_tm Γ r (eqm W X a b)) ->
  derivable Σ (j_tm Γ f (eqq W X a b l m)) -> derivable Σ (j_tm Γ g (eqq W X a b r m)) ->
  derivable Σ (j_tm Γ (glue (view (eqm W X a b)) [l;m;r] [(0,1,f);(2,1,g)] 0 2) (eqq W X a b l r)).
Proof.
  intros W_type X_type a_type b_type l_type m_type r_type f_type g_type.
  set (v := var).
  set (D := tel_ctx [star;star;mapT (v 0) (v 1);mapT (v 0) (v 1);
    eqm (v 0) (v 1) (v 2) (v 3);eqm (v 0) (v 1) (v 2) (v 3);eqm (v 0) (v 1) (v 2) (v 3);
    eqq (v 0) (v 1) (v 2) (v 3) (v 4) (v 5);eqq (v 0) (v 1) (v 2) (v 3) (v 6) (v 5)]).
  set (C := eqq (v 8) (v 7) (v 6) (v 5) (v 4) (v 2)).
  set (args := [g;f;r;m;l;b;a;X;W]).
  change (derivable Σ (j_tm Γ (coh D C args) (C[^ args]))).
  apply (checked_pasting_coherence _ _ _ _ _ 30 24).
  1,2: vm_compute; reflexivity.
  unfold D, args. repeat (apply arguments_ext_iff; split; [|assumption]).
  apply arguments_empty_iff. exact (term_context _ _ _ _ W_type).
Qed.

Theorem moved_composed_family_path_typed Σ Γ W E X p z x y t c h k :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ E star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ p (mapT E X)) -> derivable Σ (j_tm Γ z (mapT W X)) ->
  let A := mapT W E in let B := PullbackPairProjection.family_condition W E X z p in
  derivable Σ (j_tm Γ x A) -> derivable Σ (j_tm Γ y A) -> derivable Σ (j_tm Γ t A) ->
  derivable Σ (j_tm Γ h (eqm W E x y)) -> derivable Σ (j_tm Γ k (eqm W E y t)) ->
  derivable Σ (j_tm Γ c (B[^ [x]])) ->
  derivable Σ (j_tm Γ (moved_composed_path A B x y t c h k)
    (eqT (B[^ [t]]) (moved A B x c t (DependentPairPaths.composed_path A x y t h k)) (moved A B y (moved A B x c y h) t k))).
Proof.
  intros checked W_type E_type X_type p_type z_type A B x_type y_type t_type h_type k_type c_type.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked y_type)) as A_type.
  pose proof (family_condition_formed Σ Γ W E X p z checked W_type E_type X_type p_type z_type) as B_type.
  set (y0 := reflT A y).
  assert (y0_type : derivable Σ (j_tm Γ y0 (eqm W E y y))).
  { apply (refl_at_typed Σ Γ 1 A y y).
    change (derivable Σ (j_ty Γ (eqT A y y))).
    apply equality_type_formation_at_last_gap; assumption. }
  pose proof (composed_family_map_path_typed Σ Γ W E x y y h y0 checked x_type y_type y_type h_type y0_type) as loop.
  pose proof (composed_family_map_path_beta_typed Σ Γ W E x y h checked x_type y_type h_type) as beta.
  pose proof (moved_family_path_change_typed Σ Γ W E X p z x y c _ h _ checked W_type E_type X_type
    p_type z_type x_type y_type c_type loop h_type beta) as left.
  set (m := moved A B x c y h).
  pose proof (moved_family_map_typed Σ Γ W E B x y c h checked x_type y_type h_type B_type
    ltac:(discriminate) c_type) as m_type.
  pose proof (FamilyMapPastingTyping.beta_moved_family_map_typed Σ Γ W E B y m
    checked y_type B_type ltac:(discriminate) m_type) as right.
  cbv zeta in left. fold A B y0 m in left, right.
  unfold B in left, right. rewrite family_condition_instance in left, right.
  destruct (reflexivity_cell_premises _ _ _ _ _ _ _
    (Logic.proj2 (term_presupposition _ _ _ _ checked left))) as (C_type & first & middle & _).
  destruct (reflexivity_cell_premises _ _ _ _ _ _ _
    (Logic.proj2 (term_presupposition _ _ _ _ checked right))) as (_ & last & _ & _).
  destruct (reflexivity_cell_premises _ _ _ _ _ _ _ C_type) as (_ & posted & _ & _).
  pose proof (square_span_typed _ _ _ _ _ _ _ _ _ _ _ W_type X_type posted z_type first middle last left right) as center.
  change (derivable Σ (j_tm Γ
    (con (path_from A y) (motive W E X p z x y c h)
      (DependentPairPaths.moved_composed_point A B x y c h) [k;t])
    (eqT (B[^ [t]]) (moved A B x c t (DependentPairPaths.composed_path A x y t h k))
      (moved A B y (moved A B x c y h) t k)))).
  pose proof (motive_instance W E X p z x y t c h k) as instance.
  cbv zeta in instance. fold A B in instance. rewrite <- instance.
  apply (equality_point_elimination_typed Σ Γ true 1 A y t k); try assumption.
  - apply DependentPairPathTyping.unary_equality_gap.
  - exact (motive_formed Σ Γ W E X p z x y c h checked W_type E_type X_type p_type z_type x_type y_type h_type c_type).
  - eapply derive; [apply r_side|constructor]. discriminate.
  - change (derivable Σ (j_tm Γ (DependentPairPaths.moved_composed_point A B x y c h)
      ((motive W E X p z x y c h)[^ [y0;y]]))).
    rewrite motive_instance. unfold DependentPairPaths.moved_composed_point, B.
    cbv zeta. rewrite family_condition_instance. exact center.
Qed.

Theorem compose_dependent_family_comparisons_typed Σ Γ W E X p z x y t c d e h k hc kc :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ E star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ p (mapT E X)) -> derivable Σ (j_tm Γ z (mapT W X)) ->
  let A := mapT W E in let B := PullbackPairProjection.family_condition W E X z p in
  derivable Σ (j_tm Γ x A) -> derivable Σ (j_tm Γ y A) -> derivable Σ (j_tm Γ t A) ->
  derivable Σ (j_tm Γ h (eqm W E x y)) -> derivable Σ (j_tm Γ k (eqm W E y t)) ->
  derivable Σ (j_tm Γ c (B[^ [x]])) -> derivable Σ (j_tm Γ d (B[^ [y]])) -> derivable Σ (j_tm Γ e (B[^ [t]])) ->
  derivable Σ (j_tm Γ hc (eqT (B[^ [y]]) (moved A B x c y h) d)) ->
  derivable Σ (j_tm Γ kc (eqT (B[^ [t]]) (moved A B y d t k) e)) ->
  derivable Σ (j_tm Γ (DependentPairPaths.compose_dependent_comparisons A B x y t c d e h k hc kc)
    (eqT (B[^ [t]]) (moved A B x c t (DependentPairPaths.composed_path A x y t h k)) e)).
Proof.
  intros checked W_type E_type X_type p_type z_type A B x_type y_type t_type h_type k_type c_type d_type e_type hc_type kc_type.
  pose proof (moved_composed_family_path_typed Σ Γ W E X p z x y t c h k checked W_type E_type X_type p_type z_type
    x_type y_type t_type h_type k_type c_type) as first.
  pose proof (family_condition_formed Σ Γ W E X p z checked W_type E_type X_type p_type z_type) as B_type.
  set (m := moved A B x c y h).
  pose proof (moved_family_map_typed Σ Γ W E B x y c h checked x_type y_type h_type B_type
    ltac:(discriminate) c_type) as m_type.
  pose proof (moved_family_equation_change_typed Σ Γ W E X p z y t k m d hc checked W_type E_type X_type
    p_type z_type y_type t_type k_type m_type d_type hc_type) as second.
  cbv zeta in second.
  unfold B in first, second, kc_type, e_type.
  rewrite family_condition_instance in first, kc_type, e_type.
  repeat rewrite family_condition_instance in second.
  destruct (reflexivity_cell_premises _ _ _ _ _ _ _
    (Logic.proj2 (term_presupposition _ _ _ _ checked first))) as (C_type & left & middle & _).
  destruct (reflexivity_cell_premises _ _ _ _ _ _ _
    (Logic.proj2 (term_presupposition _ _ _ _ checked kc_type))) as (_ & right & _ & _).
  destruct (reflexivity_cell_premises _ _ _ _ _ _ _ C_type) as (_ & posted & _ & _).
  unfold DependentPairPaths.compose_dependent_comparisons, B. cbv zeta.
  fold A m. rewrite !family_condition_instance.
  exact (FamilyPostedSquareTyping.pasted_equation_chain_typed _ _ _ _ _ _ _ _ _ _ _ _ _
    W_type X_type posted z_type left middle right e_type first second kc_type).
Qed.
