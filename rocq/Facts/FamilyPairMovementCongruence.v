(* Changing a path or an equation in the transport of a family map (Def 19, §8). *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ContractionReflexivity ContractionReflexivityTyping DependentPairPathTyping PasteSubstitution EqualityPointElimination EqualityTelescopeFormation
  FamilyPairContextFormation PullbackPairProjection RenamingSound ResultTypeFormation
  SourceSubstitution SquareResultCongruence StructurePairInstantiation StructurePairSubstitution Substitution TermFormation TypedRenaming.
Import ListNotations.

Local Lemma relative_map_equation_congruence_typed Σ Γ W E X V Z p z x a b l r body l0 r0 q :
  definitions_ok Σ ->
  let T := eqm V Z a b in
  let B := PullbackPairProjection.family_condition W E X z p in
  let C := B[^ [x]] in
  derivable Σ (j_ty Γ C) ->
  derivable Σ (j_tm (T :: Γ) body (wk_ty 1 C)) ->
  derivable Σ (j_tm Γ l T) -> derivable Σ (j_tm Γ r T) ->
  derivable Σ (j_tm Γ q (eqq V Z a b l r)) ->
  body[! [l]] = l0 -> body[! [r]] = r0 ->
  derivable Σ (j_tm Γ (projected_congruence T C l body r q) (eqT C l0 r0)).
Proof.
  intros checked T B C C_type body_type l_type r_type q_type l_eq r_eq.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked l_type)) as T_type.
  assert (gap : derivable Σ (j_side (s_gap Eq 1 T)))
    by (eapply derive; [apply r_side; cbn; auto|constructor]).
  assert (reflexive : forall t, derivable Σ (j_tm Γ t C) -> derivable Σ (j_tm Γ (reflT C t) (eqT C t t))).
  { intros t t_type. unfold C, B. rewrite family_condition_instance.
    unfold C, B in C_type, t_type. rewrite family_condition_instance in C_type, t_type.
    apply (refl_at_typed Σ Γ 1 (eqm W X (thenm W E X x p) z) t t).
    change (derivable Σ (j_ty Γ (eqT (eqm W X (thenm W E X x p) z) t t))).
    apply equality_type_formation_at_last_gap; assumption. }
  pose proof (constant_result_congruence_typed Σ Γ 1 T C body l r q checked T_type C_type
    gap reflexive body_type l_type r_type q_type) as change_.
  now rewrite l_eq, r_eq in change_.
Qed.

Local Lemma substitute_weakened_movement W E B x y c k input :
  let A := mapT W E in
  (moved (wk_ty 1 A) (ren_ty (wk_in 1 1) B) (wk 1 x) c (wk 1 y) k)[! [input]] =
  moved A B x (c[! [input]]) y (k[! [input]]).
Proof.
  intro A.
  pose proof (f_equal pS (substitute_weakened_pair_with_head input [] (Pair A B x c))) as cancel.
  change (sub_ty (up_sub 1 (at_ [input])) (ren_ty (wk_in 1 1) B) =
    sub_ty (up_sub 1 (at_ [])) B) in cancel.
  rewrite (sub_ty_identity B (up_sub 1 (at_ [])) ltac:(intros [|n]; [reflexivity|change (up_sub 1 (at_ []) (1+n) = var (S n)); rewrite up_sub_shift; destruct n; reflexivity])) in cancel.
  rewrite moved_substitution, EqualityPointElimination.substitute_at_one_weakening,
    cancel, !SourceSubstitution.subst_args_cancel_wk. reflexivity.
Qed.

Lemma moved_family_path_change_typed Σ Γ W E X p z x y c h k q :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ E star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ p (mapT E X)) -> derivable Σ (j_tm Γ z (mapT W X)) ->
  let A := mapT W E in let B := PullbackPairProjection.family_condition W E X z p in
  derivable Σ (j_tm Γ x A) -> derivable Σ (j_tm Γ y A) ->
  derivable Σ (j_tm Γ c (B[^ [x]])) ->
  derivable Σ (j_tm Γ h (eqm W E x y)) -> derivable Σ (j_tm Γ k (eqm W E x y)) ->
  derivable Σ (j_tm Γ q (eqq W E x y h k)) ->
  let C := B[^ [y]] in
  let body := moved (wk_ty 1 A) (ren_ty (wk_in 1 1) B) (wk 1 x) (wk 1 c) (wk 1 y) (var 0) in
  derivable Σ (j_tm Γ (projected_congruence (eqm W E x y) C h body k q)
    (eqT C (moved A B x c y h) (moved A B x c y k))).
Proof.
  intros checked W_type E_type X_type p_type z_type A B x_type y_type c_type h_type k_type q_type C body.
  set (T := eqm W E x y).
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked h_type)) as T_type.
  assert (frame : derivable Σ (j_ctx (T :: Γ))) by (eapply derive; [apply r_ext|now constructor]).
  pose proof (family_condition_formed Σ Γ W E X p z checked W_type E_type X_type p_type z_type) as B_type.
  pose proof (moved_family_map_typed Σ Γ W E B x y c h checked x_type y_type h_type B_type
    ltac:(discriminate) c_type) as moved_type.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked moved_type)) as C_type.
  assert (body_type : derivable Σ (j_tm (T :: Γ) body (wk_ty 1 C))).
  { pose proof (fun t D typed => weaken_typed_term_aligned Σ Γ [T] t D checked frame typed) as shift.
    pose proof (shift _ _ c_type) as c'.
    unfold B in c'. rewrite family_condition_instance in c'.
    unfold C, B. rewrite family_condition_instance.
    unfold body, B. rewrite family_condition_weaken.
    set (D := PullbackPairProjection.family_condition (wk 1 W) (wk 1 E) (wk 1 X) (wk 1 z) (wk 1 p)).
    pose proof (family_condition_formed Σ (T :: Γ) (wk 1 W) (wk 1 E) (wk 1 X) (wk 1 p) (wk 1 z)
      checked (shift _ _ W_type) (shift _ _ E_type) (shift _ _ X_type) (shift _ _ p_type) (shift _ _ z_type)) as D_type.
    assert (seed : derivable Σ (j_tm (T :: Γ) (wk 1 c) (D[^ [wk 1 x]]))).
    { unfold D. now rewrite family_condition_instance. }
    pose proof (moved_family_map_typed Σ (T :: Γ) (wk 1 W) (wk 1 E) D (wk 1 x) (wk 1 y) (wk 1 c) (var 0)
      checked (shift _ _ x_type) (shift _ _ y_type) (variable_derivable Σ _ 0 T frame eq_refl)
      D_type ltac:(discriminate) seed) as image.
    unfold D in image. now rewrite family_condition_instance in image. }
  refine (relative_map_equation_congruence_typed Σ Γ W E X W E p z y x y h k body _ _ q
    checked C_type body_type h_type k_type q_type _ _).
  all: unfold body, A; rewrite substitute_weakened_movement, SourceSubstitution.subst_args_cancel_wk; reflexivity.
Qed.

Lemma moved_family_equation_change_typed Σ Γ W E X p z x y k c d q :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ E star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ p (mapT E X)) -> derivable Σ (j_tm Γ z (mapT W X)) ->
  let A := mapT W E in let B := PullbackPairProjection.family_condition W E X z p in
  derivable Σ (j_tm Γ x A) -> derivable Σ (j_tm Γ y A) ->
  derivable Σ (j_tm Γ k (eqm W E x y)) ->
  let T := B[^ [x]] in let C := B[^ [y]] in
  derivable Σ (j_tm Γ c T) -> derivable Σ (j_tm Γ d T) ->
  derivable Σ (j_tm Γ q (eqT T c d)) ->
  let body := moved (wk_ty 1 A) (ren_ty (wk_in 1 1) B) (wk 1 x) (var 0) (wk 1 y) (wk 1 k) in
  derivable Σ (j_tm Γ (projected_congruence T C c body d q)
    (eqT C (moved A B x c y k) (moved A B x d y k))).
Proof.
  intros checked W_type E_type X_type p_type z_type A B x_type y_type k_type T C c_type d_type q_type body.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked c_type)) as T_type.
  assert (frame : derivable Σ (j_ctx (T :: Γ))) by (eapply derive; [apply r_ext|now constructor]).
  pose proof (family_condition_formed Σ Γ W E X p z checked W_type E_type X_type p_type z_type) as B_type.
  pose proof (moved_family_map_typed Σ Γ W E B x y c k checked x_type y_type k_type B_type
    ltac:(discriminate) c_type) as moved_type.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked moved_type)) as C_type.
  assert (body_type : derivable Σ (j_tm (T :: Γ) body (wk_ty 1 C))).
  { pose proof (fun t D typed => weaken_typed_term_aligned Σ Γ [T] t D checked frame typed) as shift.
    pose proof (variable_derivable Σ _ 0 T frame eq_refl) as seed.
    assert (shape : T = eqm W X (thenm W E X x p) z) by (unfold T, B; apply family_condition_instance).
    change (derivable Σ (j_tm (T :: Γ) (var 0) (wk_ty 1 T))) in seed.
    rewrite (f_equal (wk_ty 1) shape) in seed.
    unfold C, B. rewrite family_condition_instance.
    unfold body, B. rewrite family_condition_weaken.
    set (D := PullbackPairProjection.family_condition (wk 1 W) (wk 1 E) (wk 1 X) (wk 1 z) (wk 1 p)).
    pose proof (family_condition_formed Σ (T :: Γ) (wk 1 W) (wk 1 E) (wk 1 X) (wk 1 p) (wk 1 z)
      checked (shift _ _ W_type) (shift _ _ E_type) (shift _ _ X_type) (shift _ _ p_type) (shift _ _ z_type)) as D_type.
    assert (c' : derivable Σ (j_tm (T :: Γ) (var 0) (D[^ [wk 1 x]]))).
    { unfold D. rewrite family_condition_instance.
      unfold wk_ty in seed. rewrite ren_ty_as_sub, subst_eqm, subst_thenm, <- !wk_as_sub in seed. exact seed. }
    pose proof (moved_family_map_typed Σ (T :: Γ) (wk 1 W) (wk 1 E) D (wk 1 x) (wk 1 y) (var 0) (wk 1 k)
      checked (shift _ _ x_type) (shift _ _ y_type) (shift _ _ k_type) D_type ltac:(discriminate) c') as image.
    unfold D in image. now rewrite family_condition_instance in image. }
  assert (T_shape : T = eqm W X (thenm W E X x p) z) by (unfold T, B; apply family_condition_instance).
  rewrite T_shape in c_type, d_type, q_type, body_type |- *.
  refine (relative_map_equation_congruence_typed Σ Γ W E X W X p z y (thenm W E X x p) z c d body _ _ q
    checked C_type body_type c_type d_type q_type _ _).
  all: unfold body, A; rewrite substitute_weakened_movement, SourceSubstitution.subst_args_cancel_wk; reflexivity.
Qed.
