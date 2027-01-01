(* Pasting the relative equation of a family map after changing its map (Def 19, §8). *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ConeSubstitution ContractionReflexivity ContractionReflexivityTyping Def19FamilyBoundaryActions DependentPairPathTyping
  DependentPairPaths EqualityCongruenceTyping EqualityPathTransport EqualityPointElimination EqualityTelescopeFormation FamilyPairContextFormation
  PasteSubstitution PostPathReflexivity Presupposition ProductProjectionTyping PullbackConeBaseNaturality
  PullbackPairProjection PullbackSquarePastingLaws RenamingSound ResultTypeFormation SourceSubstitution SphereBridgeTyping
  SquareResultCongruence StructurePairSubstitution Substitution SubstitutionJudgment TermFormation.
From CaTTExp.Facts Require Import TypedRenaming.
Import ListNotations.

Local Lemma backwards_paste_typed Σ Γ W X a b z p q :
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ a (mapT W X)) -> derivable Σ (j_tm Γ b (mapT W X)) ->
  derivable Σ (j_tm Γ z (mapT W X)) ->
  derivable Σ (j_tm Γ p (eqm W X b a)) -> derivable Σ (j_tm Γ q (eqm W X b z)) ->
  derivable Σ (j_tm Γ (glue (H1 W X) [a;b;z] [(1,0,p);(1,2,q)] 0 2) (eqm W X a z)).
Proof.
  intros W_type X_type a_type b_type z_type p_type q_type.
  set (D := [eqm (var 5) (var 4) (var 2) (var 1);eqm (var 4) (var 3) (var 1) (var 2);
    mapT (var 3) (var 2);mapT (var 2) (var 1);mapT (var 1) (var 0);star;star]).
  set (A := eqm (var 6) (var 5) (var 4) (var 2)).
  set (args := [q;p;z;b;a;X;W]).
  change (derivable Σ (j_tm Γ (coh D A args) (A[^ args]))).
  apply (checked_pasting_coherence _ _ _ _ _ 24 20).
  1,2: vm_compute; reflexivity.
  unfold D, args. repeat (apply arguments_ext_iff; split; [|assumption]).
  apply arguments_empty_iff. exact (term_context _ _ _ _ W_type).
Qed.

Theorem moved_square_pasted_typed Σ Γ W E X p z m n c k :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ E star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ p (mapT E X)) -> derivable Σ (j_tm Γ z (mapT W X)) ->
  derivable Σ (j_tm Γ m (mapT W E)) -> derivable Σ (j_tm Γ n (mapT W E)) ->
  derivable Σ (j_tm Γ c (eqm W X (thenm W E X m p) z)) ->
  derivable Σ (j_tm Γ k (eqm W E m n)) ->
  derivable Σ (j_tm Γ (moved_square_pasted W E X p z m n c k)
    (eqm W X (thenm W E X n p) z)).
Proof.
  intros checked W_type E_type X_type p_type z_type m_type n_type c_type k_type.
  pose proof (sphere_post_equation_typed Σ Γ W E X m n k p checked
    W_type E_type X_type m_type n_type k_type p_type) as posted.
  unfold moved_square_pasted, DependentPairPaths.post_eq.
  exact (backwards_paste_typed Σ Γ W X (thenm W E X n p) (thenm W E X m p) z _ _
    W_type X_type (thenm_typed _ _ _ _ _ _ _ W_type E_type X_type n_type p_type)
    (thenm_typed _ _ _ _ _ _ _ W_type E_type X_type m_type p_type) z_type posted c_type).
Qed.

Local Lemma moved_square_pasted_substitution f W E X p z m n c k :
  sub f (moved_square_pasted W E X p z m n c k) =
  moved_square_pasted (sub f W) (sub f E) (sub f X) (sub f p) (sub f z) (sub f m) (sub f n) (sub f c) (sub f k).
Proof.
  unfold moved_square_pasted, DependentPairPaths.post_eq.
  rewrite subst_glue, Def19FamilyBoundaryActions.filler_h1_substitution.
  cbn [sub_args map].
  change (view (eqm W E m n)) with (Hm W E m n).
  now rewrite !subst_thenm, PullbackConeBaseNaturality.unary_post_path_substitution.
Qed.

Local Lemma moved_square_motive_instance W E X p z m n c k :
  let B := PullbackPairProjection.family_condition W E X z p in
  (DependentPairPaths.moved_square_motive W E X p z m c)[^ [k;n]] =
  eqT (B[^ [n]]) (moved (mapT W E) B m c n k) (moved_square_pasted W E X p z m n c k).
Proof.
  intro B. unfold DependentPairPaths.moved_square_motive. cbv zeta.
  change (eqm (wk 1 W) (wk 1 X)
    (thenm (wk 1 W) (wk 1 E) (wk 1 X) (var 0) (wk 1 p)) (wk 1 z)) with B.
  unfold B.
  rewrite family_condition_weaken, !family_condition_instance.
  rewrite subst_eqT, subst_eqm, subst_thenm, moved_substitution,
    moved_square_pasted_substitution, family_condition_substitution.
  assert (cancel : forall t, sub (at_ [k;n]) (wk 2 t) = t).
  { intro t. exact (SourceSubstitution.subst_args_cancel_wk [k;n] t). }
  assert (map_cancel : (wk_ty 2 (mapT W E))[^ [k;n]] = mapT W E).
  { exact (EqualityCongruenceTyping.cancel_type_weakening (mapT W E) [k;n]). }
  unfold mapT in map_cancel. rewrite map_cancel.
  rewrite !cancel. reflexivity.
Qed.

Local Lemma unary_family_map_gap Σ W E :
  derivable Σ (j_side (s_gap Eq 1 (mapT W E))).
Proof. eapply derive; [apply r_side; cbn; auto|constructor]. Qed.

Local Lemma beta_moved_family_map_typed Σ Γ W E B x s :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ x (mapT W E)) ->
  derivable Σ (j_ty (mapT W E :: Γ) B) -> B <> star ->
  derivable Σ (j_tm Γ s (B[^ [x]])) ->
  derivable Σ (j_tm Γ (beta_moved (mapT W E) B x s)
    (eqT (B[^ [x]]) (moved (mapT W E) B x s x (reflT (mapT W E) x)) s)).
Proof.
  intros checked x_type family cells s_type.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked x_type)) as A_type.
  unfold beta_moved, moved. rewrite DependentPairPathTyping.under1_is_weakening.
  exact (equality_point_transport_beta_typed Σ Γ true 1 (mapT W E) x B s
    checked A_type x_type (DependentPairPathTyping.unary_equality_gap Σ W E) family
    (DependentPairPathTyping.nonstar_weakened_side Σ B cells) s_type).
Qed.

Local Lemma path_composition_motive W E x :
  wk_ty 1 (eq_point_type true 1 (mapT W E) x) = DependentPairPaths.composed_path_motive (mapT W E) x.
Proof.
  unfold eq_point_type, DependentPairPaths.composed_path_motive.
  change (wk_ty 1 (eqm (wk 1 W) (wk 1 E) (wk 1 x) (var 0)) =
    eqm (wk 2 W) (wk 2 E) (wk 2 x) (var 1)).
  unfold wk_ty. rewrite ren_ty_as_sub, subst_eqm, <- !wk_as_sub, !wk_add. reflexivity.
Qed.

Local Lemma moved_square_motive_formed Σ Γ W E X p z m c :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ E star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ p (mapT E X)) -> derivable Σ (j_tm Γ z (mapT W X)) ->
  derivable Σ (j_tm Γ m (mapT W E)) ->
  derivable Σ (j_tm Γ c (eqm W X (thenm W E X m p) z)) ->
  let A := mapT W E in
  derivable Σ (j_ty (eq_point_type true 1 A m :: A :: Γ)
    (DependentPairPaths.moved_square_motive W E X p z m c)).
Proof.
  intros checked W_type E_type X_type p_type z_type m_type c_type A.
  set (B := PullbackPairProjection.family_condition W E X z p).
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked m_type)) as A_type.
  pose proof (family_condition_formed Σ Γ W E X p z checked W_type E_type X_type p_type z_type) as B_type.
  pose proof (EqualityPathTransport.equality_point_transport_motive_formed Σ Γ true 1 A m B checked A_type
    m_type (unary_family_map_gap Σ W E) B_type) as ambient.
  pose proof (type_context _ _ _ ambient) as frame.
  set (D := [eq_point_type true 1 A m; A]).
  pose proof (fun t C typed => weaken_typed_term_aligned Σ Γ D t C checked frame typed) as weaken.
  pose proof (weaken _ _ W_type) as W'.
  pose proof (weaken _ _ E_type) as E'.
  pose proof (weaken _ _ X_type) as X'.
  pose proof (weaken _ _ p_type) as p'.
  pose proof (weaken _ _ z_type) as z'.
  pose proof (weaken _ _ m_type) as m'.
  pose proof (weaken _ _ c_type) as c'.
  change (derivable Σ (j_tm (D ++ Γ) (wk 2 p) (mapT (wk 2 E) (wk 2 X)))) in p'.
  change (derivable Σ (j_tm (D ++ Γ) (wk 2 z) (mapT (wk 2 W) (wk 2 X)))) in z'.
  pose proof (variable_derivable Σ (D ++ Γ) 1 A frame eq_refl) as endpoint.
  pose proof (variable_derivable Σ (D ++ Γ) 0 (eq_point_type true 1 A m) frame eq_refl) as path.
  unfold A in path. rewrite path_composition_motive in path.
  pose proof (moved_square_pasted_typed Σ (D ++ Γ) (wk 2 W) (wk 2 E) (wk 2 X) (wk 2 p) (wk 2 z)
    (wk 2 m) (var 1) (wk 2 c) (var 0) checked W' E' X' p' z' m' endpoint c' path) as pasted.
  set (B' := PullbackPairProjection.family_condition (wk 2 W) (wk 2 E) (wk 2 X) (wk 2 z) (wk 2 p)).
  pose proof (family_condition_formed Σ (D ++ Γ) (wk 2 W) (wk 2 E) (wk 2 X) (wk 2 p) (wk 2 z)
    checked W' E' X' p' z') as B'_type.
  assert (source : derivable Σ (j_tm (D ++ Γ) (wk 2 c) (B'[^ [wk 2 m]]))).
  { unfold B'. now rewrite family_condition_instance. }
  pose proof (moved_family_map_typed Σ (D ++ Γ) (wk 2 W) (wk 2 E) B' (wk 2 m) (var 1) (wk 2 c) (var 0)
    checked m' endpoint path B'_type ltac:(discriminate) source) as moved_.
  unfold B' in moved_. rewrite family_condition_instance in moved_.
  unfold DependentPairPaths.moved_square_motive. cbv zeta.
  change (eqm (wk 1 W) (wk 1 X) (thenm (wk 1 W) (wk 1 E) (wk 1 X) (var 0) (wk 1 p)) (wk 1 z))
    with (PullbackPairProjection.family_condition W E X z p).
  rewrite family_condition_weaken, family_condition_instance.
  exact (equality_type_formation_at_last_gap _ _ _ _ _
    (Logic.proj2 (term_presupposition _ _ _ _ checked pasted)) moved_ pasted).
Qed.

Local Lemma relative_unit_paste_typed Σ Γ W X a z c :
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ a (mapT W X)) -> derivable Σ (j_tm Γ z (mapT W X)) ->
  derivable Σ (j_tm Γ c (eqm W X a z)) ->
  derivable Σ (j_tm Γ (DependentPairPaths.reflexive_paste_beta W X a z c)
    (eqq W X a z (DependentPairPaths.reflexive_paste W X a z c) c)).
Proof.
  intros W_type X_type a_type z_type c_type.
  set (D := [eqm (var 3) (var 2) (var 1) (var 0);mapT (var 2) (var 1);mapT (var 1) (var 0);star;star]).
  set (A := eqq (var 4) (var 3) (var 2) (var 1)
    (DependentPairPaths.reflexive_paste (var 4) (var 3) (var 2) (var 1) (var 0)) (var 0)).
  set (args := [c;z;a;X;W]).
  change (derivable Σ (j_tm Γ (coh D A args) (A[^ args]))).
  apply (checked_pasting_coherence _ _ _ _ _ 28 22).
  1,2: vm_compute; reflexivity.
  unfold D,args. repeat (apply arguments_ext_iff; split; [|assumption]).
  apply arguments_empty_iff. exact (term_context _ _ _ _ W_type).
Qed.

Local Lemma moved_point_chain_typed Σ Γ W X a z s t u v p q r :
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ a (mapT W X)) -> derivable Σ (j_tm Γ z (mapT W X)) ->
  derivable Σ (j_tm Γ s (eqm W X a z)) -> derivable Σ (j_tm Γ t (eqm W X a z)) ->
  derivable Σ (j_tm Γ u (eqm W X a z)) -> derivable Σ (j_tm Γ v (eqm W X a z)) ->
  derivable Σ (j_tm Γ p (eqq W X a z s t)) -> derivable Σ (j_tm Γ q (eqq W X a z u t)) ->
  derivable Σ (j_tm Γ r (eqq W X a z v u)) ->
  derivable Σ (j_tm Γ
    (glue (view (eqm W X a z)) [s;t;u;v] [(0,1,p);(2,1,q);(3,2,r)] 0 3) (eqq W X a z s v)).
Proof.
  intros W_type X_type a_type z_type s_type t_type u_type v_type p_type q_type r_type.
  set (D := tel_ctx [star;star;mapT (var 0) (var 1);mapT (var 0) (var 1);
    eqm (var 0) (var 1) (var 2) (var 3);eqm (var 0) (var 1) (var 2) (var 3);
    eqm (var 0) (var 1) (var 2) (var 3);eqm (var 0) (var 1) (var 2) (var 3);
    eqq (var 0) (var 1) (var 2) (var 3) (var 4) (var 5);
    eqq (var 0) (var 1) (var 2) (var 3) (var 6) (var 5);
    eqq (var 0) (var 1) (var 2) (var 3) (var 7) (var 6)]).
  set (A := eqq (var 10) (var 9) (var 8) (var 7) (var 6) (var 3)).
  set (args := [r;q;p;v;u;t;s;z;a;X;W]).
  change (derivable Σ (j_tm Γ (coh D A args) (A[^ args]))).
  apply (checked_pasting_coherence _ _ _ _ _ 35 25).
  1,2: vm_compute; reflexivity.
  unfold D,args. repeat (apply arguments_ext_iff; split; [|assumption]).
  apply arguments_empty_iff. exact (term_context _ _ _ _ W_type).
Qed.

Local Lemma pasted_post_at_identity_typed Σ Γ W E X p z m c :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ E star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ p (mapT E X)) -> derivable Σ (j_tm Γ z (mapT W X)) ->
  derivable Σ (j_tm Γ m (mapT W E)) ->
  derivable Σ (j_tm Γ c (eqm W X (thenm W E X m p) z)) ->
  let ml := thenm W E X m p in let unit := reflT (mapT W E) m in
  let ml0 := DependentPairPaths.post_eq W E X p m m unit in
  let rfl := reflT (mapT W X) ml in
  let A := eqm W X ml ml in let B := eqm W X ml z in
  let body := glue (H1 (wk 1 W) (wk 1 X)) [wk 1 ml;wk 1 ml;wk 1 z]
    [(1,0,var 0);(1,2,wk 1 c)] 0 2 in
  derivable Σ (j_tm Γ (projected_congruence A B ml0 body rfl
    (post_path_reflexivity W E X m p))
    (eqq W X ml z (moved_square_pasted W E X p z m m c unit) (DependentPairPaths.reflexive_paste W X ml z c))).
Proof.
  intros checked W_type E_type X_type p_type z_type m_type c_type ml unit ml0 rfl A B body.
  pose proof (thenm_typed Σ Γ W E X m p W_type E_type X_type m_type p_type) as ml_type.
  pose proof (post_path_reflexivity_typed Σ Γ W E X m p W_type E_type X_type m_type p_type) as beta.
  destruct (reflexivity_cell_premises _ _ _ _ _ _ _
    (Logic.proj2 (term_presupposition _ _ _ _ checked beta))) as (A_type & ml0_type & rfl_type & _).
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked c_type)) as B_type.
  pose proof (reflexivity_context_extend Σ Γ A A_type) as frame.
  pose proof (fun t C typed => weaken_typed_term_aligned Σ Γ [A] t C checked frame typed) as weaken.
  pose proof (weaken _ _ W_type) as W'.
  pose proof (weaken _ _ X_type) as X'.
  pose proof (weaken _ _ ml_type) as ml'.
  pose proof (weaken _ _ z_type) as z'.
  pose proof (weaken _ _ c_type) as c'.
  pose proof (variable_derivable Σ (A :: Γ) 0 A frame eq_refl) as path.
  assert (typed : derivable Σ (j_tm (A :: Γ) body (wk_ty 1 B))).
  { exact (backwards_paste_typed _ _ _ _ _ _ _ _ _ W' X' ml' ml' z' path c'). }
  assert (gap : derivable Σ (j_side (s_gap Eq 1 A))) by (eapply derive; [apply r_side; cbn; auto|constructor]).
  assert (reflect : forall t, derivable Σ (j_tm Γ t B) -> derivable Σ (j_tm Γ (reflT B t) (eqT B t t))).
  { intros t t_type. apply (refl_at_typed _ _ 1 B t t).
    exact (equality_type_formation_at_last_gap Σ Γ B t t B_type t_type t_type). }
  pose proof (constant_result_congruence_typed Σ Γ 1 A B body ml0 rfl _
    checked A_type B_type gap reflect typed ml0_type rfl_type beta) as change_paste.
  unfold body in change_paste. rewrite !subst_glue, !Def19FamilyBoundaryActions.filler_h1_substitution in change_paste.
  cbn [sub_args map] in change_paste.
  pose proof (SourceSubstitution.subst_args_cancel_wk [ml0]) as first.
  pose proof (SourceSubstitution.subst_args_cancel_wk [rfl]) as second.
  cbn [length] in first, second. rewrite !first, !second in change_paste.
  exact change_paste.
Qed.

Local Lemma moved_square_point_typed Σ Γ W E X p z m c :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ E star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ p (mapT E X)) -> derivable Σ (j_tm Γ z (mapT W X)) ->
  derivable Σ (j_tm Γ m (mapT W E)) ->
  derivable Σ (j_tm Γ c (eqm W X (thenm W E X m p) z)) ->
  let A := mapT W E in let B := PullbackPairProjection.family_condition W E X z p in
  let id := reflT A m in
  derivable Σ (j_tm Γ (DependentPairPaths.moved_square_point W E X p z m c)
    (eqT (B[^ [m]]) (moved A B m c m id) (moved_square_pasted W E X p z m m c id))).
Proof.
  intros checked W_type E_type X_type p_type z_type m_type c_type A B id.
  pose proof (family_condition_formed Σ Γ W E X p z checked W_type E_type X_type p_type z_type) as B_type.
  assert (c_at : derivable Σ (j_tm Γ c (B[^ [m]]))) by (unfold B; now rewrite family_condition_instance).
  pose proof (beta_moved_family_map_typed Σ Γ W E B m c checked m_type B_type ltac:(discriminate) c_at) as beta.
  unfold B in beta. rewrite family_condition_instance in beta.
  pose proof (thenm_typed Σ Γ W E X m p W_type E_type X_type m_type p_type) as ml_type.
  pose proof (relative_unit_paste_typed Σ Γ W X (thenm W E X m p) z c W_type X_type ml_type z_type c_type) as center.
  pose proof (pasted_post_at_identity_typed Σ Γ W E X p z m c checked W_type E_type X_type p_type
    z_type m_type c_type) as paste.
  destruct (reflexivity_cell_premises _ _ _ _ _ _ _
    (Logic.proj2 (term_presupposition _ _ _ _ checked beta))) as (_ & moved_type & _ & _).
  destruct (reflexivity_cell_premises _ _ _ _ _ _ _
    (Logic.proj2 (term_presupposition _ _ _ _ checked paste))) as (_ & pasted_type & short_type & _).
  unfold B. rewrite family_condition_instance.
  exact (moved_point_chain_typed _ _ _ _ _ _ _ _ _ _ _ _ _ W_type X_type ml_type z_type
    moved_type c_type short_type pasted_type beta center paste).
Qed.

Theorem moved_square_projection_typed Σ Γ W E X p z m n c k :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ E star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ p (mapT E X)) -> derivable Σ (j_tm Γ z (mapT W X)) ->
  derivable Σ (j_tm Γ m (mapT W E)) -> derivable Σ (j_tm Γ n (mapT W E)) ->
  derivable Σ (j_tm Γ c (eqm W X (thenm W E X m p) z)) ->
  derivable Σ (j_tm Γ k (eqm W E m n)) ->
  let B := PullbackPairProjection.family_condition W E X z p in
  derivable Σ (j_tm Γ (moved_square_projection W E X p z m n c k)
    (eqT (B[^ [n]]) (moved (mapT W E) B m c n k) (moved_square_pasted W E X p z m n c k))).
Proof.
  intros checked W_type E_type X_type p_type z_type m_type n_type c_type k_type B.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked m_type)) as A_type.
  pose proof (moved_square_motive_formed Σ Γ W E X p z m c checked W_type E_type X_type p_type z_type
    m_type c_type) as motive.
  pose proof (moved_square_point_typed Σ Γ W E X p z m c checked W_type E_type X_type p_type z_type
    m_type c_type) as point.
  assert (guard : derivable Σ (j_side (s_cells (DependentPairPaths.moved_square_motive W E X p z m c)))).
  { eapply derive; [apply r_side; cbn; discriminate|constructor]. }
  unfold moved_square_projection, path_from, B.
  rewrite <- moved_square_motive_instance.
  apply (equality_point_elimination_typed Σ Γ true 1 (mapT W E) m n k); try assumption.
  - apply unary_family_map_gap.
  - change (derivable Σ (j_tm Γ (DependentPairPaths.moved_square_point W E X p z m c)
      ((DependentPairPaths.moved_square_motive W E X p z m c)[^ [reflT (mapT W E) m;m]]))).
    now rewrite moved_square_motive_instance.
Qed.
