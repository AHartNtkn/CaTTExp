(* Applying a dependent two-field body respects transport of the second
   field along a comparison of its first field. *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ConeSubstitution DependentPairApplication EqualityCongruenceTyping EqualityPathTransport
  EqualityPointElimination EqualityPointPairs EqualityTelescopeFormation Presupposition RenamingInduction RenamingSound
  RenamingSyntax ResultTypeFormation SimultaneousWhiskDiskTyping SignatureContextSubstitution SourceSubstitution TypedRenaming.
Import ListNotations.

Section Change.
Context (g : nat) (C R K : ty) (F f s : tm).
Local Definition E := [eq_point_type false g C f;C].
Local Definition shift i := var (2+i).
Local Definition input := wk_ty 1 R.
Local Definition moved e c := equality_point_transport false g C f e c R s.
Local Definition open_r := equality_point_open_first false g C f input s.
Local Definition lift := sub (up_sub 2 shift) F.
Local Definition actual := lift[! [open_r;var 1]].
Local Definition fixed := F[! [s;f]].
Local Definition motive := eqT (wk_ty 2 K) actual (wk 2 fixed).
Local Definition path_type e c := eqT K (F[! [moved e c;e]]) fixed.
Local Definition result e c center :=
  con (ordinary_motive (ePt false g C f)) motive center [c;e].
Local Definition center_edge := refl (inverse_hom g C) f.
Local Definition center_beta := equality_point_transport_beta false g C f R s.

Local Lemma motive_at e c : motive[^ [c;e]] = path_type e c.
Proof.
  unfold motive, path_type, actual, lift, shift, moved.
  rewrite subst_eqT, !(SourceSubstitution.subst_args_cancel_wk [c;e]).
  rewrite EqualityCongruenceTyping.cancel_type_weakening.
  rewrite subst_instantiated_source. cbn [sub_args length map].
  assert (drop : sub (up_sub 2 (at_ [c;e])) (sub (up_sub 2 (fun i => var (2+i))) F) = F).
  { transitivity (sub (up_sub 2 var) F).
    - apply sub_tm_comp, up_sub_comp. intro i. exact (SourceSubstitution.subst_args_cancel_wk [c;e] (var i)).
    - apply sub_tm_identity, up_sub_identity. intro i. reflexivity. }
  rewrite drop. unfold open_r, input. rewrite EqualityPointPairs.equality_point_open_first_instance.
  reflexivity.
Qed.

Local Lemma open_type : (sub_ty (up_sub 1 shift) R)[^ [var 1]] = input.
Proof.
  unfold input, wk_ty, shift. rewrite ren_ty_as_sub.
  apply sub_ty_comp. intros [|i]; [reflexivity|].
  rewrite up_sub_shift. exact (SourceSubstitution.subst_args_cancel_wk [var 1] (var (2+i))).
Qed.

Definition dependent_pair_first_transport e c :=
  result e c (dependent_pair_last_congruence g R K F f (moved f center_edge) s center_beta).

Theorem dependent_pair_first_transport_typed Sigma Gamma e c :
  definitions_ok Sigma ->
  derivable Sigma (j_ty Gamma C) ->
  derivable Sigma (j_ty (C :: Gamma) R) ->
  derivable Sigma (j_ty Gamma K) ->
  derivable Sigma (j_tm (R :: C :: Gamma) F (wk_ty 2 K)) ->
  derivable Sigma (j_tm Gamma f C) ->
  derivable Sigma (j_tm Gamma s (R[^ [f]])) ->
  derivable Sigma (j_tm Gamma e C) ->
  derivable Sigma (j_tm Gamma c (cell Eq g C e f)) ->
  derivable Sigma (j_side (s_gap Eq g C)) ->
  derivable Sigma (j_side (s_cells input)) ->
  derivable Sigma (j_side (s_gap Eq g (R[^ [f]]))) ->
  (forall t u, eqT (R[^ [f]]) t u = cell Eq g (R[^ [f]]) t u) ->
  (forall t, derivable Sigma (j_tm Gamma t K) -> derivable Sigma (j_tm Gamma (reflT K t) (eqT K t t))) ->
  derivable Sigma (j_tm Gamma (dependent_pair_first_transport e c) (path_type e c)).
Proof.
  intros checked Ct Rt Kt Ft ft st et ct C_gap R_guard R_gap R_shape K_refl.
  destruct (equality_point_argument_action Sigma Gamma false g C f e c checked Ct ft C_gap et ct)
    as [frame _].
  change (derivable Sigma (j_ctx (E ++ Gamma))) in frame.
  pose proof (SimultaneousWhiskDiskTyping.weaken_type_checked Sigma (C :: Gamma)
    [eq_point_type false g C f] R checked frame Rt) as input_t.
  assert (seed_r : derivable Sigma (j_tm Gamma s (input[^ eq_point_data g C f]))).
  { unfold input, eq_point_data. now rewrite EqualityPointElimination.substitute_over_equality_point. }
  pose proof (EqualityPointPairs.equality_point_open_first_typed false g C f input s Sigma Gamma
    checked Ct ft C_gap input_t R_guard seed_r) as open_r_t.
  pose proof (dependent_pair_map_weaken C R F Sigma Gamma E K checked frame Ft) as lift_t.
  cbn [E length DependentPairApplication.shift] in lift_t. fold shift lift in lift_t.
  pose proof (variable_derivable Sigma (E ++ Gamma) 1 C frame eq_refl) as open_e.
  change (derivable Sigma (j_tm (E ++ Gamma) (var 1) (wk_ty 2 C))) in open_e.
  unfold wk_ty in open_e. rewrite ren_ty_as_sub in open_e. fold shift in open_e.
  assert (open_r_action : derivable Sigma (j_tm (E ++ Gamma) open_r
    ((sub_ty (up_sub 1 shift) R)[^ [var 1]]))).
  { now rewrite open_type. }
  pose proof (dependent_pair_apply_typed (sub_ty shift C) (sub_ty (up_sub 1 shift) R) lift Sigma
    (E ++ Gamma) (wk_ty 2 K) (var 1) open_r checked lift_t open_e open_r_action) as live.
  pose proof (dependent_pair_apply_typed C R F Sigma Gamma K f s checked Ft ft st) as fixed_type.
  pose proof (weaken_typed_term_aligned Sigma Gamma E _ _ checked frame fixed_type) as fixed_open.
  cbn [E length] in fixed_open.
  assert (motive_t : derivable Sigma (j_ty (E ++ Gamma) motive)).
  { unfold motive, actual, fixed. exact (equality_type_formation_at_last_gap _ _ _ _ _
      (Logic.proj2 (term_presupposition _ _ _ _ checked live)) live fixed_open). }
  assert (guard : derivable Sigma (j_side (s_cells motive))).
  { unfold motive, eqT. eapply derive; [apply r_side|constructor]; discriminate. }
  set (center := dependent_pair_last_congruence g R K F f (moved f center_edge) s center_beta).
  assert (seed : derivable Sigma (j_tm Gamma center (motive[^ eq_point_data g C f]))).
  { pose proof (equality_point_transport_beta_typed Sigma Gamma false g C f R s
      checked Ct ft C_gap Rt R_guard st) as beta_t.
    fold center_beta moved center_edge in beta_t.
    rewrite R_shape in beta_t.
    destruct (typed_cell_endpoints _ _ _ _ _ _ _ (Logic.proj2 (term_presupposition _ _ _ _ checked beta_t)))
      as [transport_t _].
    pose proof (dependent_pair_last_congruence_typed g C R K F f Sigma Gamma (moved f center_edge) s center_beta
      checked Kt Ft ft transport_t st beta_t R_gap K_refl) as id_t.
    unfold eq_point_data. rewrite motive_at. exact id_t. }
  unfold dependent_pair_first_transport,result. fold center. rewrite <- motive_at.
  exact (equality_point_elimination_typed Sigma Gamma false g C f e c motive center
    Ct ft C_gap motive_t guard seed et ct).
Qed.
Theorem dependent_pair_first_transport_inhabited Sigma Gamma e c :
  definitions_ok Sigma ->
  derivable Sigma (j_ty Gamma C) ->
  derivable Sigma (j_ty (C :: Gamma) R) ->
  derivable Sigma (j_ty Gamma K) ->
  derivable Sigma (j_tm (R :: C :: Gamma) F (wk_ty 2 K)) ->
  derivable Sigma (j_tm Gamma f C) ->
  derivable Sigma (j_tm Gamma s (R[^ [f]])) ->
  derivable Sigma (j_tm Gamma e C) ->
  derivable Sigma (j_tm Gamma c (cell Eq g C e f)) ->
  derivable Sigma (j_side (s_gap Eq g C)) ->
  derivable Sigma (j_side (s_cells input)) ->
  derivable Sigma (j_side (s_gap Eq g (R[^ [f]]))) ->
  (forall t u, eqT (R[^ [f]]) t u = cell Eq g (R[^ [f]]) t u) ->
  (forall t, derivable Sigma (j_tm Gamma t K) -> derivable Sigma (j_tm Gamma (reflT K t) (eqT K t t))) ->
  exists path, derivable Sigma (j_tm Gamma path (path_type e c)).
Proof.
  intros checked Ct Rt Kt Ft ft st et ct C_gap R_guard R_gap R_shape K_refl.
  exists (dependent_pair_first_transport e c).
  exact (dependent_pair_first_transport_typed Sigma Gamma e c checked Ct Rt Kt Ft ft st et ct
    C_gap R_guard R_gap R_shape K_refl).
Qed.

Local Definition over_congruence e c r cap :=
  dependent_pair_last_congruence g R K F e (moved e c) r cap.
Local Definition over_comparison e c r cap :=
  equality_path_rebase false g K (F[! [r;e]]) (F[! [r;e]]) (F[! [moved e c;e]])
    (reflT K (F[! [r;e]])) (over_congruence e c r cap).
Definition dependent_pair_comparison e c r cap :=
  equality_path_rebase true g K (F[! [r;e]]) (F[! [moved e c;e]]) fixed
    (over_comparison e c r cap) (dependent_pair_first_transport e c).

Theorem dependent_pair_comparison_typed Sigma Gamma e c r cap :
  definitions_ok Sigma ->
  derivable Sigma (j_ty Gamma C) ->
  derivable Sigma (j_ty (C :: Gamma) R) ->
  derivable Sigma (j_ty Gamma K) ->
  derivable Sigma (j_tm (R :: C :: Gamma) F (wk_ty 2 K)) ->
  derivable Sigma (j_tm Gamma f C) ->
  derivable Sigma (j_tm Gamma s (R[^ [f]])) ->
  derivable Sigma (j_tm Gamma e C) ->
  derivable Sigma (j_tm Gamma r (R[^ [e]])) ->
  derivable Sigma (j_tm Gamma c (cell Eq g C e f)) ->
  derivable Sigma (j_tm Gamma cap (cell Eq g (R[^ [e]]) (moved e c) r)) ->
  derivable Sigma (j_side (s_gap Eq g C)) ->
  derivable Sigma (j_side (s_cells input)) ->
  derivable Sigma (j_side (s_gap Eq g (R[^ [f]]))) ->
  derivable Sigma (j_side (s_gap Eq g (R[^ [e]]))) ->
  derivable Sigma (j_side (s_gap Eq g K)) ->
  (forall t u, eqT (R[^ [f]]) t u = cell Eq g (R[^ [f]]) t u) ->
  (forall t u, eqT K t u = cell Eq g K t u) ->
  (forall t, derivable Sigma (j_tm Gamma t K) -> derivable Sigma (j_tm Gamma (reflT K t) (eqT K t t))) ->
  derivable Sigma (j_tm Gamma (dependent_pair_comparison e c r cap) (eqT K (F[! [r;e]]) fixed)).
Proof.
  intros checked Ct Rt Kt Ft ft st et rt ct cap_t C_gap R_guard R_gf R_ge K_gap R_shape K_shape K_refl.
  pose proof (dependent_pair_first_transport_typed Sigma Gamma e c checked Ct Rt Kt Ft ft st et ct
    C_gap R_guard R_gf R_shape K_refl) as path_t.
  destruct (typed_cell_endpoints _ _ _ _ _ _ _ (Logic.proj2 (term_presupposition _ _ _ _ checked cap_t)))
    as [moved_t _].
  pose proof (dependent_pair_last_congruence_typed g C R K F e Sigma Gamma (moved e c) r cap
    checked Kt Ft et moved_t rt cap_t R_ge K_refl) as cap_action.
  unfold path_type in path_t. rewrite K_shape in path_t, cap_action.
  destruct (typed_cell_endpoints _ _ _ _ _ _ _ (Logic.proj2 (term_presupposition _ _ _ _ checked path_t)))
    as [moved_value result_value].
  destruct (typed_cell_endpoints _ _ _ _ _ _ _ (Logic.proj2 (term_presupposition _ _ _ _ checked cap_action)))
    as [_ value].
  pose proof (K_refl _ value) as identity. rewrite K_shape in identity.
  pose proof (equality_path_rebase_typed Sigma Gamma false g K (F[! [r;e]]) (F[! [r;e]]) (F[! [moved e c;e]])
    (reflT K (F[! [r;e]])) (dependent_pair_last_congruence g R K F e (moved e c) r cap)
    checked Kt K_gap value value moved_value identity cap_action) as back.
  pose proof (equality_path_rebase_typed Sigma Gamma true g K (F[! [r;e]]) (F[! [moved e c;e]]) fixed
    _ (dependent_pair_first_transport e c) checked Kt K_gap value moved_value result_value back path_t) as result_t.
  rewrite <- K_shape in result_t. exact result_t.
Qed.
Theorem dependent_pair_comparison_inhabited Sigma Gamma e c r cap :
  definitions_ok Sigma ->
  derivable Sigma (j_ty Gamma C) ->
  derivable Sigma (j_ty (C :: Gamma) R) ->
  derivable Sigma (j_ty Gamma K) ->
  derivable Sigma (j_tm (R :: C :: Gamma) F (wk_ty 2 K)) ->
  derivable Sigma (j_tm Gamma f C) ->
  derivable Sigma (j_tm Gamma s (R[^ [f]])) ->
  derivable Sigma (j_tm Gamma e C) ->
  derivable Sigma (j_tm Gamma r (R[^ [e]])) ->
  derivable Sigma (j_tm Gamma c (cell Eq g C e f)) ->
  derivable Sigma (j_tm Gamma cap (cell Eq g (R[^ [e]]) (moved e c) r)) ->
  derivable Sigma (j_side (s_gap Eq g C)) ->
  derivable Sigma (j_side (s_cells input)) ->
  derivable Sigma (j_side (s_gap Eq g (R[^ [f]]))) ->
  derivable Sigma (j_side (s_gap Eq g (R[^ [e]]))) ->
  derivable Sigma (j_side (s_gap Eq g K)) ->
  (forall t u, eqT (R[^ [f]]) t u = cell Eq g (R[^ [f]]) t u) ->
  (forall t u, eqT K t u = cell Eq g K t u) ->
  (forall t, derivable Sigma (j_tm Gamma t K) -> derivable Sigma (j_tm Gamma (reflT K t) (eqT K t t))) ->
  exists path, derivable Sigma (j_tm Gamma path (eqT K (F[! [r;e]]) fixed)).
Proof.
  intros checked Ct Rt Kt Ft ft st et rt ct cap_t C_gap R_guard R_gf R_ge K_gap R_shape K_shape K_refl.
  exists (dependent_pair_comparison e c r cap).
  exact (dependent_pair_comparison_typed Sigma Gamma e c r cap checked Ct Rt Kt Ft ft st et rt ct cap_t
    C_gap R_guard R_gf R_ge K_gap R_shape K_shape K_refl).
Qed.
End Change.
