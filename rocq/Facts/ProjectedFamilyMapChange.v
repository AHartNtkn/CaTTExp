(* Projecting the movement of a family equation along a pullback map path (Def 19, §8). *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ContractionReflexivity ContractionReflexivityTyping ConeSubstitution Def19FamilyBoundaryActions DependentPairPathTyping
 EqualityCongruenceTyping EqualityPathTransport EqualityPointElimination EqualityTelescopeFormation
 FamilyMapPastingTyping FamilyPairContextFormation FamilyPairMovementCongruence FamilyPostedSquareTyping
 PasteSubstitution PullbackSquarePastingLaws SubstitutionJudgment PostPathReflexivity Presupposition ProductProjectionTyping ProjectedFamilyEquationChange
 ProjectedFamilyMapTyping PullbackFormation PullbackPairProjection
 RenamingSound ResultTypeFormation SourceSubstitution SphereBridgeTyping StructurePairSubstitution TermFormation TypedRenaming.
Import ListNotations.
Local Abbreviation v := var.

Local Lemma map_change_motive_instance E S_ X p a W z m c n k :
  let P := gen (pull_sg E S_ X p a) in let U := P 0 in let l := P 1 in let r := P 2 in
  let A := mapT W U in let A' := mapT W E in
  let B := PullbackPairProjection.family_condition W U S_ z r in
  let B' := PullbackPairProjection.family_condition W E X (thenm W S_ X z a) p in
  let source := projected_family_map E S_ X p a W z m c in
  let nf := thenm W U E n l in
  let nk := PullbackPairProjection.pair_projection_post W U E l m n k in
  let nc := moved A B m c n k in
  (PullbackPairProjection.projected_family_map_change_motive E S_ X p a W z m c)[^ [k;n]] =
  eqT (B'[^ [nf]]) (moved A' B' (fst source) (snd source) nf nk)
    (snd (projected_family_map E S_ X p a W z n nc)).
Proof.
  intros P U l r A A' B B' source nf nk nc.
  unfold PullbackPairProjection.projected_family_map_change_motive. cbv zeta.
  fold P U l r A A' B B'.
  unfold PullbackPairProjection.projected_family_map at 1. cbv zeta iota.
  unfold B, B'.
  rewrite !family_condition_weaken.
  rewrite subst_eqT, family_condition_instance, subst_eqm, !subst_thenm, !moved_substitution, !family_condition_substitution.
  unfold PullbackPairProjection.pair_projection_post.
  rewrite filler_post_eqT_substitution.
  pose proof (f_equal snd (projected_family_map_substitution (at_ [k;n]) (wk 2 E) (wk 2 S_) (wk 2 X)
    (wk 2 p) (wk 2 a) (wk 2 W) (wk 2 z) (var 1)
    (moved (wk_ty 2 A) (ren_ty (wk_in 1 2) B) (wk 2 m) (wk 2 c) (var 1) (var 0)))) as instance.
  cbn [fst snd] in instance. unfold A, B, mapT in instance. rewrite family_condition_weaken, moved_substitution, family_condition_substitution in instance.
  rewrite instance.
  assert (cancel : forall u, sub (at_ [k;n]) (wk 2 u) = u) by exact (SourceSubstitution.subst_args_cancel_wk [k;n]).
  assert (cancel_ty : forall T, (wk_ty 2 T)[^ [k;n]] = T) by
    exact (fun T => EqualityCongruenceTyping.cancel_type_weakening T [k;n]).
  rewrite !subst_thenm, !cancel_ty, !cancel.
  unfold B', nf, nk, nc. rewrite family_condition_instance. reflexivity.
Qed.

Local Lemma projection_motive_formed Σ Γ E S_ X p a W z m c :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ E star) -> derivable Σ (j_tm Γ S_ star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ p (mapT E X)) ->
  derivable Σ (j_tm Γ a (mapT S_ X)) -> derivable Σ (j_tm Γ z (mapT W S_)) ->
  let P := gen (pull_sg E S_ X p a) in let U := P 0 in let A := mapT W U in
  derivable Σ (j_tm Γ m A) ->
  derivable Σ (j_tm Γ c (eqm W S_ (thenm W U S_ m (P 2)) z)) ->
  derivable Σ (j_ty (eq_point_type true 1 A m :: A :: Γ)
    (PullbackPairProjection.projected_family_map_change_motive E S_ X p a W z m c)).
Proof.
  intros checked E_type S_type X_type W_type p_type a_type z_type P U A m_type c_type.
  set (B := PullbackPairProjection.family_condition W U S_ z (P 2)).
  set (g := thenm W S_ X z a).
  set (B' := PullbackPairProjection.family_condition W E X g p).
  pose proof (pull_typed _ _ _ _ _ _ _ checked E_type S_type X_type p_type a_type) as U_type.
  pose proof (pull_first_projection_typed _ _ _ _ _ _ _ checked E_type S_type X_type p_type a_type) as l_type.
  destruct (pull_second_projection_and_cell_typed _ _ _ _ _ _ _ checked E_type S_type X_type p_type a_type)
    as [r_type _].
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked m_type)) as A_type.
  pose proof (family_condition_formed Σ Γ W U S_ (P 2) z checked W_type U_type S_type r_type z_type) as B_type.
  pose proof (EqualityPathTransport.equality_point_transport_motive_formed Σ Γ true 1 A m B checked A_type
    m_type (DependentPairPathTyping.unary_equality_gap Σ W U) B_type) as ambient.
  pose proof (type_context _ _ _ ambient) as frame.
  set (D := [eq_point_type true 1 A m; A]).
  pose proof (fun t C typed => weaken_typed_term_aligned Σ Γ D t C checked frame typed) as shift.
  pose proof (variable_derivable Σ (D ++ Γ) 1 A frame eq_refl) as endpoint.
  pose proof (variable_derivable Σ (D ++ Γ) 0 (eq_point_type true 1 A m) frame eq_refl) as path.
  unfold A in path. rewrite FamilyMapPastingTyping.path_composition_motive in path.
  pose proof (family_condition_formed Σ (D ++ Γ) (wk 2 W) (wk 2 U) (wk 2 S_) (wk 2 (P 2)) (wk 2 z)
    checked (shift _ _ W_type) (shift _ _ U_type) (shift _ _ S_type)
    (shift _ _ r_type) (shift _ _ z_type)) as B2.
  set (B2_syntax := PullbackPairProjection.family_condition (wk 2 W) (wk 2 U) (wk 2 S_) (wk 2 z) (wk 2 (P 2))).
  assert (c2 : derivable Σ (j_tm (D ++ Γ) (wk 2 c) (B2_syntax[^ [wk 2 m]]))).
  { unfold B2_syntax. rewrite family_condition_instance. exact (shift _ _ c_type). }
  pose proof (moved_family_map_typed Σ (D ++ Γ) (wk 2 W) (wk 2 U) B2_syntax (wk 2 m) (var 1)
    (wk 2 c) (var 0) checked (shift _ _ m_type) endpoint path B2 ltac:(discriminate) c2) as moved2.
  unfold B2_syntax in moved2. rewrite family_condition_instance in moved2.
  assert (shiftP : forall i, wk 2 (P i) =
    gen (pull_sg (wk 2 E) (wk 2 S_) (wk 2 X) (wk 2 p) (wk 2 a)) i).
  { intro i. unfold P. rewrite wk_as_sub, subst_pull_part, <- !wk_as_sub. reflexivity. }
  pose proof endpoint as endpoint_shifted.
  change (derivable Σ (j_tm (D ++ Γ) (var 1) (mapT (wk 2 W) (wk 2 U)))) in endpoint_shifted.
  unfold U in endpoint_shifted, moved2. rewrite (shiftP 0) in endpoint_shifted, moved2. rewrite (shiftP 2) in moved2.
  destruct (projected_family_map_typed Σ (D ++ Γ) (wk 2 E) (wk 2 S_) (wk 2 X) (wk 2 p) (wk 2 a)
    (wk 2 W) (wk 2 z) (var 1) _ checked (shift _ _ E_type) (shift _ _ S_type) (shift _ _ X_type)
    (shift _ _ W_type) (shift _ _ p_type) (shift _ _ a_type) (shift _ _ z_type) endpoint_shifted moved2)
    as [nf_type right].
  destruct (projected_family_map_typed Σ Γ E S_ X p a W z m c checked E_type S_type X_type W_type
    p_type a_type z_type m_type c_type) as [f_type b_type].
  set (source := projected_family_map E S_ X p a W z m c).
  set (nf := thenm (wk 2 W) (wk 2 U) (wk 2 E) (var 1) (wk 2 (P 1))).
  pose proof (sphere_post_equation_typed Σ (D ++ Γ) (wk 2 W) (wk 2 U) (wk 2 E) (wk 2 m) (var 1) (var 0)
    (wk 2 (P 1)) checked (shift _ _ W_type) (shift _ _ U_type) (shift _ _ E_type)
    (shift _ _ m_type) (variable_derivable Σ (D ++ Γ) 1 A frame eq_refl) path (shift _ _ l_type)) as post.
  pose proof (thenm_typed _ _ _ _ _ _ _ W_type S_type X_type z_type a_type) as g_type.
  set (B'2 := PullbackPairProjection.family_condition (wk 2 W) (wk 2 E) (wk 2 X) (wk 2 g) (wk 2 p)).
  pose proof (family_condition_formed Σ (D ++ Γ) (wk 2 W) (wk 2 E) (wk 2 X) (wk 2 p) (wk 2 g)
    checked (shift _ _ W_type) (shift _ _ E_type) (shift _ _ X_type) (shift _ _ p_type) (shift _ _ g_type)) as B'2_type.
  assert (b2 : derivable Σ (j_tm (D ++ Γ) (wk 2 (snd source)) (B'2[^ [wk 2 (fst source)]]))).
  { unfold B'2. rewrite family_condition_instance. exact (shift _ _ b_type). }
  assert (nf_typed : derivable Σ (j_tm (D ++ Γ) nf (mapT (wk 2 W) (wk 2 E)))).
  { unfold nf, U. rewrite !shiftP. exact nf_type. }
  pose proof (moved_family_map_typed Σ (D ++ Γ) (wk 2 W) (wk 2 E) B'2 (wk 2 (fst source)) nf
    (wk 2 (snd source)) _ checked (shift _ _ f_type) nf_typed post B'2_type ltac:(discriminate) b2) as left.
  unfold PullbackPairProjection.projected_family_map_change_motive. cbv zeta.
  fold P U B B' nf.
  unfold PullbackPairProjection.projected_family_map at 1. cbv zeta iota.
  unfold B, B'. rewrite !family_condition_weaken.
  unfold B'2 in left. rewrite family_condition_instance in left.
  rewrite family_condition_instance.
  assert (g_shift : wk 2 g = thenm (wk 2 W) (wk 2 S_) (wk 2 X) (wk 2 z) (wk 2 a)).
  { unfold g. rewrite wk_as_sub, subst_thenm, <- !wk_as_sub. reflexivity. }
  rewrite <- g_shift in right.
  apply equality_type_formation_at_last_gap.
  - exact (Logic.proj2 (term_presupposition _ _ _ _ checked left)).
  - exact left.
  - unfold nf, U. change (wk_ty 2 (maps [W] (P 0))) with (mapT (wk 2 W) (wk 2 (P 0))).
    rewrite !shiftP. exact right.
Qed.

Local Lemma square_chain_last_backward_typed Σ Γ W X a z s t u v' p q r :
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ a (mapT W X)) -> derivable Σ (j_tm Γ z (mapT W X)) ->
  derivable Σ (j_tm Γ s (eqm W X a z)) -> derivable Σ (j_tm Γ t (eqm W X a z)) ->
  derivable Σ (j_tm Γ u (eqm W X a z)) -> derivable Σ (j_tm Γ v' (eqm W X a z)) ->
  derivable Σ (j_tm Γ p (eqq W X a z s t)) -> derivable Σ (j_tm Γ q (eqq W X a z t u)) ->
  derivable Σ (j_tm Γ r (eqq W X a z v' u)) ->
  derivable Σ (j_tm Γ
    (glue (view (eqm W X a z)) [s;t;u;v'] [(0,1,p);(1,2,q);(3,2,r)] 0 3) (eqq W X a z s v')).
Proof.
  intros W_type X_type a_type z_type s_type t_type u_type v_type p_type q_type r_type.
  set (D := tel_ctx [star;star;mapT (v 0) (v 1);mapT (v 0) (v 1);
    eqm (v 0) (v 1) (v 2) (v 3);eqm (v 0) (v 1) (v 2) (v 3);
    eqm (v 0) (v 1) (v 2) (v 3);eqm (v 0) (v 1) (v 2) (v 3);
    eqq (v 0) (v 1) (v 2) (v 3) (v 4) (v 5);
    eqq (v 0) (v 1) (v 2) (v 3) (v 5) (v 6);
    eqq (v 0) (v 1) (v 2) (v 3) (v 7) (v 6)]).
  set (A := eqq (v 10) (v 9) (v 8) (v 7) (v 6) (v 3)).
  set (args := [r;q;p;v';u;t;s;z;a;X;W]).
  change (derivable Σ (j_tm Γ (coh D A args) (A[^ args]))).
  apply (checked_pasting_coherence _ _ _ _ _ 35 25).
  1,2: vm_compute; reflexivity.
  unfold D,args. repeat (apply arguments_ext_iff; split; [|assumption]).
  apply arguments_empty_iff. exact (term_context _ _ _ _ W_type).
Qed.

Local Lemma projection_change_point_typed Σ Γ E S_ X p a W z m c :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ E star) -> derivable Σ (j_tm Γ S_ star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ p (mapT E X)) ->
  derivable Σ (j_tm Γ a (mapT S_ X)) -> derivable Σ (j_tm Γ z (mapT W S_)) ->
  let P := gen (pull_sg E S_ X p a) in let U := P 0 in let A := mapT W U in
  derivable Σ (j_tm Γ m A) ->
  derivable Σ (j_tm Γ c (eqm W S_ (thenm W U S_ m (P 2)) z)) ->
  derivable Σ (j_tm Γ (PullbackPairProjection.projected_family_map_change_point E S_ X p a W z m c)
    ((PullbackPairProjection.projected_family_map_change_motive E S_ X p a W z m c)[^ [reflT A m; m]])).
Proof.
  intros checked E_type S_type X_type W_type p_type a_type z_type P U A m_type c_type.
  set (A' := mapT W E). set (g := thenm W S_ X z a).
  set (B := PullbackPairProjection.family_condition W U S_ z (P 2)).
  set (B' := PullbackPairProjection.family_condition W E X g p).
  set (source := projected_family_map E S_ X p a W z m c).
  set (f := fst source). set (b := snd source).
  set (m0 := reflT A m). set (f0 := reflT A' f).
  set (fm := PullbackPairProjection.pair_projection_post W U E (P 1) m m m0).
  set (cm := moved A B m c m m0).
  pose proof (pull_typed _ _ _ _ _ _ _ checked E_type S_type X_type p_type a_type) as U_type.
  pose proof (pull_first_projection_typed _ _ _ _ _ _ _ checked E_type S_type X_type p_type a_type) as l_type.
  destruct (pull_second_projection_and_cell_typed _ _ _ _ _ _ _ checked E_type S_type X_type p_type a_type)
    as [r_type _].
  destruct (projected_family_map_typed Σ Γ E S_ X p a W z m c checked E_type S_type X_type W_type
    p_type a_type z_type m_type c_type) as [f_type b_type].
  fold source f b in f_type, b_type.
  pose proof (thenm_typed _ _ _ _ _ _ _ W_type S_type X_type z_type a_type) as g_type.
  pose proof (family_condition_formed Σ Γ W U S_ (P 2) z checked W_type U_type S_type r_type z_type) as B_type.
  pose proof (family_condition_formed Σ Γ W E X p g checked W_type E_type X_type p_type g_type) as B'_type.
  assert (c_at : derivable Σ (j_tm Γ c (B[^ [m]]))) by (unfold B; now rewrite family_condition_instance).
  assert (b_at : derivable Σ (j_tm Γ b (B'[^ [f]]))) by (unfold B'; now rewrite family_condition_instance).
  assert (m0_type : derivable Σ (j_tm Γ m0 (eqm W U m m))).
  { apply (refl_at_typed Σ Γ 1 A m m). change (derivable Σ (j_ty Γ (eqT A m m))).
    exact (equality_type_formation_at_last_gap _ _ _ _ _ (Logic.proj2 (term_presupposition _ _ _ _ checked m_type)) m_type m_type). }
  assert (f0_type : derivable Σ (j_tm Γ f0 (eqm W E f f))).
  { apply (refl_at_typed Σ Γ 1 A' f f). change (derivable Σ (j_ty Γ (eqT A' f f))).
    exact (equality_type_formation_at_last_gap _ _ _ _ _ (Logic.proj2 (term_presupposition _ _ _ _ checked f_type)) f_type f_type). }
  pose proof (PostPathReflexivity.post_path_reflexivity_typed Σ Γ W U E m (P 1)
    W_type U_type E_type m_type l_type) as beta_post.
  pose proof (sphere_post_equation_typed Σ Γ W U E m m m0 (P 1) checked W_type U_type E_type
    m_type m_type m0_type l_type) as fm_type.
  pose proof (moved_family_path_change_typed Σ Γ W E X p g f f b fm f0 _
    checked W_type E_type X_type p_type g_type f_type f_type b_at fm_type f0_type beta_post) as first.
  pose proof (FamilyMapPastingTyping.beta_moved_family_map_typed Σ Γ W E B' f b
    checked f_type B'_type ltac:(discriminate) b_at) as second.
  pose proof (FamilyMapPastingTyping.beta_moved_family_map_typed Σ Γ W U B m c
    checked m_type B_type ltac:(discriminate) c_at) as beta_source.
  pose proof (moved_family_map_typed Σ Γ W U B m m c m0 checked m_type m_type m0_type
    B_type ltac:(discriminate) c_at) as cm_type.
  unfold B in cm_type, beta_source. rewrite family_condition_instance in cm_type, beta_source.
  pose proof (projected_family_equation_change_typed Σ Γ E S_ X p a W z m cm c _
    checked E_type S_type X_type W_type p_type a_type z_type m_type cm_type c_type beta_source) as third.
  cbv zeta in first, second, third. fold A A' B B' f b fm m0 f0 cm in first, second, third.
  unfold B' in first, second, third.
  rewrite family_condition_instance in first, second.
  repeat rewrite family_condition_instance in third.
  destruct (reflexivity_cell_premises _ _ _ _ _ _ _
    (Logic.proj2 (term_presupposition _ _ _ _ checked first))) as (C_type & left & middle & _).
  destruct (reflexivity_cell_premises _ _ _ _ _ _ _
    (Logic.proj2 (term_presupposition _ _ _ _ checked third))) as (_ & right & _ & _).
  destruct (reflexivity_cell_premises _ _ _ _ _ _ _ C_type) as (_ & posted & _ & _).
  rewrite map_change_motive_instance.
  unfold PullbackPairProjection.projected_family_map_change_point. cbv zeta.
  unfold PullbackPairProjection.projected_family_map at 1. cbv zeta iota.
  fold P U A A' g. fold B f b m0 f0 fm cm.
  unfold B.
  rewrite !family_condition_instance.
  exact (square_chain_last_backward_typed _ _ _ _ _ _ _ _ _ _ _ _ _
    W_type X_type posted g_type left middle b_type right first second third).
Qed.

Theorem projected_family_map_change_typed Σ Γ E S_ X p a W z m c n k :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ E star) -> derivable Σ (j_tm Γ S_ star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ p (mapT E X)) ->
  derivable Σ (j_tm Γ a (mapT S_ X)) -> derivable Σ (j_tm Γ z (mapT W S_)) ->
  let P := gen (pull_sg E S_ X p a) in let U := P 0 in let A := mapT W U in
  derivable Σ (j_tm Γ m A) -> derivable Σ (j_tm Γ n A) ->
  derivable Σ (j_tm Γ k (eqm W U m n)) ->
  derivable Σ (j_tm Γ c (eqm W S_ (thenm W U S_ m (P 2)) z)) ->
  let B := PullbackPairProjection.family_condition W U S_ z (P 2) in
  let A' := mapT W E in let B' := PullbackPairProjection.family_condition W E X (thenm W S_ X z a) p in
  let source := projected_family_map E S_ X p a W z m c in
  let nf := thenm W U E n (P 1) in
  let nk := PullbackPairProjection.pair_projection_post W U E (P 1) m n k in
  let nc := moved A B m c n k in
  derivable Σ (j_tm Γ (PullbackPairProjection.projected_family_map_change E S_ X p a W z m c n k)
    (eqT (B'[^ [nf]]) (moved A' B' (fst source) (snd source) nf nk)
      (snd (projected_family_map E S_ X p a W z n nc)))).
Proof.
  intros checked E_type S_type X_type W_type p_type a_type z_type P U A m_type n_type k_type c_type
    B A' B' source nf nk nc.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked m_type)) as A_type.
  unfold PullbackPairProjection.projected_family_map_change.
  cbv zeta. fold P U A.
  pose proof (map_change_motive_instance E S_ X p a W z m c n k) as instance.
  cbv zeta in instance. fold P U A B A' B' source nf nk nc in instance.
  rewrite <- instance.
  apply (equality_point_elimination_typed Σ Γ true 1 A m n k); try assumption.
  - apply DependentPairPathTyping.unary_equality_gap.
  - exact (projection_motive_formed Σ Γ E S_ X p a W z m c checked E_type S_type X_type W_type
      p_type a_type z_type m_type c_type).
  - eapply derive; [apply r_side|constructor].
    unfold PullbackPairProjection.projected_family_map_change_motive.
    destruct (PullbackPairProjection.projected_family_map E S_ X p a W z m c); discriminate.
  - exact (projection_change_point_typed Σ Γ E S_ X p a W z m c checked E_type S_type X_type W_type
      p_type a_type z_type m_type c_type).
Qed.
