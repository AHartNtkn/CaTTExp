(* Reconstruct a map path to the diagonal by comparing two cone presentations. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CoherenceSound RunSound SubstitutionJudgment TermFormation RenamingSound RenamingSubstitution ResultTypeFormation CanonicalCylinderPostcomposition ContractionReflexivity ContractionReflexivityTyping
  CylinderEvaluationPostcomposition DiagonalIdentityComparison DiagonalRestrictedLegs DiagonalReadbackConeMacro DiagonalPathSubstitution DiagonalCommutationSubstitution
  DiagonalSquareRestriction EqualityPointElimination EqualityTelescopeFormation Presupposition
  ProductProjectionTyping PullbackFormation PullbackProjectionComparison UnaryArrowTransport ConeSubstitution PasteSubstitution SourceSubstitution TypedRenaming.
Import ListNotations.
Local Opaque thenm postc glue pull_sg cone_beta.

Section Readback.
Context (W X B p b : tm).
Local Definition P := pull_sg X X B p p.
Local Definition D := gen P 0.
Local Definition d := diagonal X B p.
Local Definition g := thenm W X D b d.
Local Definition on_base := thenm W X B b p.
Local Definition seed := reflT (mapT W B) on_base.
Local Definition center := into_pull X X B p p W b b seed.

Definition diagonal_path_readback_leg f z :=
  diagonal_readback_cone W X B p b f
    (diagonal_restricted_first X B p W b f z)
    (diagonal_restricted_second X B p W b f z)
    (diagonal_restricted_legs_commute X B p W b f z).

Theorem diagonal_path_readback_leg_typed Sigma Gamma f z :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) ->
  derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma B star) ->
  derivable Sigma (j_tm Gamma p (mapT X B)) ->
  derivable Sigma (j_tm Gamma b (mapT W X)) ->
  derivable Sigma (j_tm Gamma f (mapT W D)) ->
  derivable Sigma (j_tm Gamma z (eqm W D f g)) ->
  derivable Sigma (j_tm Gamma (diagonal_path_readback_leg f z) (eqm W D center f)).
Proof.
  intros checked W_type X_type B_type p_type b_type f_type z_type.
  destruct (diagonal_restricted_legs_typed X B p W b f z Sigma Gamma
    checked X_type B_type p_type W_type b_type f_type z_type) as [l [r commute]].
  exact (diagonal_readback_cone_typed Sigma Gamma W X B p b f _ _ _
    checked W_type X_type B_type p_type b_type f_type l r commute).
Qed.

Definition diagonal_path_readback f z :=
  let initial := diagonal_path_readback_leg f z in
  let final := diagonal_path_readback_leg g (reflT (mapT W D) g) in
  cylinder_endpoint_chain W D f center g
    (reverse_map_equality W D center f initial) final.

Theorem diagonal_path_readback_typed Sigma Gamma f z :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) ->
  derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma B star) ->
  derivable Sigma (j_tm Gamma p (mapT X B)) ->
  derivable Sigma (j_tm Gamma b (mapT W X)) ->
  derivable Sigma (j_tm Gamma f (mapT W D)) ->
  derivable Sigma (j_tm Gamma z (eqm W D f g)) ->
  derivable Sigma (j_tm Gamma (diagonal_path_readback f z) (eqm W D f g)).
Proof.
  intros checked W_type X_type B_type p_type b_type f_type z_type.
  pose proof (pull_typed _ _ _ _ _ _ _ checked X_type X_type B_type p_type p_type) as D_type.
  pose proof (diagonal_typed _ _ _ _ _ checked X_type B_type p_type) as d_type.
  pose proof (thenm_typed _ _ _ _ _ _ _ W_type X_type D_type b_type d_type) as g_type.
  pose proof (reflexive_unary_map_typed _ _ _ _ _ W_type D_type g_type) as refl_type.
  pose proof (thenm_typed _ _ _ _ _ _ _ W_type X_type B_type b_type p_type) as base_type.
  pose proof (reflexive_unary_map_typed _ _ _ _ _ W_type B_type base_type) as seed_type.
  pose proof (into_pull_typed _ _ _ _ _ _ _ _ _ _ _ checked X_type X_type B_type p_type p_type
    W_type b_type b_type seed_type) as center_type.
  pose proof (diagonal_path_readback_leg_typed _ _ _ _ checked W_type X_type B_type p_type b_type
    f_type z_type) as initial_type.
  pose proof (diagonal_path_readback_leg_typed _ _ _ _ checked W_type X_type B_type p_type b_type
    g_type refl_type) as final_type.
  pose proof (reverse_map_equality_typed _ _ _ _ _ _ _ W_type D_type center_type f_type initial_type)
    as reverse_type.
  exact (cylinder_endpoint_chain_typed _ _ _ _ _ _ _ _ _ W_type D_type f_type center_type g_type
    reverse_type final_type).
Qed.
End Readback.

Lemma diagonal_path_readback_leg_substitution rho W X B p b f z :
  sub rho (diagonal_path_readback_leg W X B p b f z) =
  diagonal_path_readback_leg (sub rho W) (sub rho X) (sub rho B) (sub rho p)
    (sub rho b) (sub rho f) (sub rho z).
Proof.
  unfold diagonal_path_readback_leg.
  now rewrite diagonal_readback_cone_substitution, diagonal_restricted_first_substitution,
    diagonal_restricted_second_substitution, diagonal_restricted_legs_commute_substitution.
Qed.

Lemma diagonal_path_readback_substitution rho W X B p b f z :
  sub rho (diagonal_path_readback W X B p b f z) =
  diagonal_path_readback (sub rho W) (sub rho X) (sub rho B) (sub rho p)
    (sub rho b) (sub rho f) (sub rho z).
Proof.
  unfold diagonal_path_readback. cbv zeta.
  rewrite DiagonalCommutationSubstitution.sub_chain, reverse_map_equality_substitution,
    !diagonal_path_readback_leg_substitution, subst_reflT.
  cbv [center g D d P seed on_base].
  change (sub_ty rho (mapT W (gen (pull_sg X X B p p) 0))) with
    (mapT (sub rho W) (sub rho (gen (pull_sg X X B p p) 0))).
  unfold into_pull.
  rewrite PullbackSquareSubstitution.sub_pull_lift. cbn [sub_args map].
  rewrite subst_reflT, !subst_thenm, !subst_pull_part, !diagonal_substitution.
  reflexivity.
Qed.

Local Abbreviation v := var.
Local Definition cancel_inputs :=
  [star;star;mapT (v 0) (v 1);mapT (v 0) (v 1);eqm (v 0) (v 1) (v 2) (v 3)].
Local Definition cancel_type W X a b e :=
  eqq W X b b (cylinder_endpoint_chain W X b a b (reverse_map_equality W X a b e) e)
    (reflT (mapT W X) b).
Local Definition cancel W X a b e :=
  gencoh cancel_inputs (cancel_type (v 0) (v 1) (v 2) (v 3) (v 4)) [W;X;a;b;e].
Local Lemma cancel_typed Sigma Gamma W X a b e :
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma a (mapT W X)) -> derivable Sigma (j_tm Gamma b (mapT W X)) ->
  derivable Sigma (j_tm Gamma e (eqm W X a b)) ->
  derivable Sigma (j_tm Gamma (cancel W X a b e) (cancel_type W X a b e)).
Proof.
  intros W_type X_type a_type b_type e_type.
  set (D := tel_ctx cancel_inputs).
  set (C := cancel_type (v 4) (v 3) (v 2) (v 1) (v 0)).
  set (args := [e;b;a;X;W]).
  assert (empty : derivable [] (j_ctx [])) by (eapply derive; [apply r_empty|constructor]).
  assert (formed : derivable Sigma (j_ty D C)).
  { change Sigma with ([] ++ Sigma). apply derivable_registry_extension.
    apply (run_sound [] 24 [] _ empty). vm_compute. reflexivity. }
  change (derivable Sigma (j_tm Gamma (coh D C args) (C[^ args]))).
  apply reflexivity_apply_coherence; [exact formed|apply (coherent_b_sound 24); vm_compute; reflexivity|].
  apply substitution_iff. split; [exact (type_context _ _ _ formed)|].
  repeat (apply arguments_ext_iff; split; [|assumption]).
  apply arguments_empty_iff. exact (term_context _ _ _ _ W_type).
Qed.

Section Agreement.
Context (W X B p b : tm).
Local Definition D0 := pull X X B p p.
Local Definition g0 := thenm W X D0 b (diagonal X B p).
Local Definition A := mapT W D0.
Local Definition D2 := pull (wk 2 X) (wk 2 X) (wk 2 B) (wk 2 p) (wk 2 p).
Local Definition g2 := thenm (wk 2 W) (wk 2 X) D2 (wk 2 b) (diagonal (wk 2 X) (wk 2 B) (wk 2 p)).
Local Definition Q :=
  eqq (wk 2 W) D2 (var 1) g2
    (diagonal_path_readback (wk 2 W) (wk 2 X) (wk 2 B) (wk 2 p) (wk 2 b) (var 1) (var 0)) (var 0).

Local Lemma specialize_Q f z :
  Q[^ [z;f]] = eqq W D0 f g0 (diagonal_path_readback W X B p b f z) z.
Proof.
  unfold Q, g2, D2, g0, D0.
  rewrite subst_eqq, diagonal_path_readback_substitution, !subst_thenm,
    !pull_substitution, !diagonal_substitution.
  now rewrite !(SourceSubstitution.subst_args_cancel_wk [z;f]).
Qed.

Theorem diagonal_path_readback_agrees Sigma Gamma f z :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) ->
  derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma B star) ->
  derivable Sigma (j_tm Gamma p (mapT X B)) ->
  derivable Sigma (j_tm Gamma b (mapT W X)) ->
  derivable Sigma (j_tm Gamma f A) ->
  derivable Sigma (j_tm Gamma z (eqm W D0 f g0)) ->
  exists c, derivable Sigma (j_tm Gamma c (eqq W D0 f g0 (diagonal_path_readback W X B p b f z) z)).
Proof.
  intros checked W_type X_type B_type p_type b_type f_type z_type.
  pose proof (pull_typed _ _ _ _ _ _ _ checked X_type X_type B_type p_type p_type) as D_type.
  pose proof (diagonal_typed _ _ _ _ _ checked X_type B_type p_type) as d_type.
  fold D0 in D_type, d_type.
  pose proof (thenm_typed _ _ _ _ _ _ _ W_type X_type D_type b_type d_type) as g_type.
  fold g0 in g_type.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked g_type)) as A_type.
  fold A in A_type.
  pose proof (reflexive_unary_map_typed _ _ _ _ _ W_type D_type g_type) as one_type.
  pose proof (diagonal_path_readback_leg_typed W X B p b Sigma Gamma g0 (reflT A g0)
    checked W_type X_type B_type p_type b_type g_type one_type) as initial.
  destruct (typed_cell_endpoints _ _ _ _ _ _ _
    (Logic.proj2 (term_presupposition _ _ _ _ checked initial))) as [center_type _].
  pose proof (cancel_typed _ _ _ _ _ _ _ W_type D_type center_type g_type initial) as base.
  assert (gap : derivable Sigma (j_side (s_gap Eq 1 A))).
  { eapply derive; [apply r_side|constructor]. split; [discriminate|apply Nat.le_refl]. }
  pose proof (equality_point_argument_action Sigma Gamma false 1 A g0 f z
    checked A_type g_type gap f_type z_type) as action.
  destruct action as [frame _].
  set (F := [eq_point_type false 1 A g0;A]) in *.
  pose proof (weaken_typed_term_aligned _ _ F _ _ checked frame W_type) as W'.
  pose proof (weaken_typed_term_aligned _ _ F _ _ checked frame X_type) as X'.
  pose proof (weaken_typed_term_aligned _ _ F _ _ checked frame B_type) as B'.
  pose proof (weaken_typed_term_aligned _ _ F _ _ checked frame p_type) as p'.
  pose proof (weaken_typed_term_aligned _ _ F _ _ checked frame b_type) as b'.
  pose proof (variable_derivable Sigma (F ++ Gamma) 1 A frame eq_refl) as local_f.
  pose proof (variable_derivable Sigma (F ++ Gamma) 0 (eq_point_type false 1 A g0) frame eq_refl) as local_z.
  change (derivable Sigma (j_tm (F ++ Gamma) (var 0)
    (cell Eq 1 (wk_ty 1 (wk_ty 1 A)) (var 1) (wk 1 (wk 1 g0))))) in local_z.
  rewrite wk_ty_plus, wk_add in local_z.
  assert (A_shift : wk_ty 2 A = mapT (wk 2 W) D2).
  { unfold A, D0, D2, mapT, wk_ty. rewrite ren_ty_as_sub.
    change (maps [sub (fun i => var (2 + i)) W] (sub (fun i => var (2 + i)) (pull X X B p p)) = maps [wk 2 W] (pull (wk 2 X) (wk 2 X) (wk 2 B) (wk 2 p) (wk 2 p))).
    now rewrite pull_substitution, <- !wk_as_sub. }
  assert (g_shift : wk 2 g0 = g2).
  { unfold g0, g2, D0, D2. rewrite wk_as_sub, subst_thenm, pull_substitution, diagonal_substitution.
    now rewrite <- !wk_as_sub. }
  change (derivable Sigma (j_tm (F ++ Gamma) (v 0) (cell Eq 1 (wk_ty 2 A) (v 1) (wk 2 g0)))) in local_z.
  rewrite A_shift in local_f. rewrite A_shift, g_shift in local_z.
  pose proof (diagonal_path_readback_typed (wk 2 W) (wk 2 X) (wk 2 B) (wk 2 p)
    (wk 2 b) Sigma (F ++ Gamma) (var 1) (var 0) checked W' X' B' p' b' local_f local_z) as readback.
  assert (Q_type : derivable Sigma (j_ty (F ++ Gamma) Q)).
  { unfold Q. eapply equality_type_formation_at_last_gap.
    - exact (Logic.proj2 (term_presupposition _ _ _ _ checked readback)).
    - exact readback.
    - exact local_z. }
  rewrite <- specialize_Q.
  eexists. apply (equality_point_elimination_typed Sigma Gamma false 1 A g0 f z Q); try assumption.
  - eapply derive; [apply r_side|constructor]. discriminate.
  - unfold eq_point_data. rewrite specialize_Q. exact base.
Qed.
End Agreement.
