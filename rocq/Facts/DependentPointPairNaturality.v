(* Naturality of a comparison supplied by a point and two dependent
   fields, along their exact equality-point transport. *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ConeSubstitution DependentPairApplication DependentPairEvaluation
  DependentPairPathApplication DependentPointPair EqualityCongruenceTyping EqualityPathTransport EqualityPointElimination
  PointMotiveNaturality Presupposition RenamingSound RenamingSyntax ResultTypeFormation SourceSubstitution.
Import ListNotations.

Section Natural.
Context (g : nat) (A0 C R : ty) (a b M x e r eta e_open r_open : tm).
Local Definition A := cell Eq g A0 a b.
Local Definition path_frame := eq_point_type true g A x.
Local Definition E := [path_frame;A].
Local Definition shift i := var (1+i).
Local Definition V := eqT (wk_ty 1 A) (var 0) M.
Local Definition opened := sub (up_sub 2 shift) eta.
Local Definition eta_E := opened[! [r_open;e_open]].
Local Definition pair := dependent_point_pair g A C R x e r.
Local Definition id := refl (inverse_hom g A) x.
Local Definition at_point t f s := eta[! [s;f;t]].
Local Definition eta0 := at_point x e r.
Local Definition first_center := fst (pair x id).
Local Definition over_center := snd (pair x id).
Local Definition Cx := C[^ [x]].
Local Definition Rx := dependent_pair_over_at_point R x.
Local Definition K := cell Eq g A x (M[! [x]]).
Local Definition eta_x := dependent_pair_at_point eta x.
Local Definition open_M := sub (up_sub 1 (fun i => var (2+i))) M.

Local Lemma opened_shape : wk_ty 1 V = PointMotiveNaturality.opened g A0 a b M.
Proof.
  unfold V, PointMotiveNaturality.opened, PointMotiveNaturality.open_image, PointMotiveNaturality.shifted, open_M.
  unfold wk_ty at 1. rewrite ren_ty_as_sub, subst_eqT.
  fold shift.
  assert (weak : sub_ty shift (wk_ty 1 A) = wk_ty 2 A).
  { unfold shift. rewrite <- (ren_ty_as_sub (Nat.add 1)). change (wk_ty 1 (wk_ty 1 A) = wk_ty 2 A).
    now rewrite wk_ty_plus. }
  rewrite weak. f_equal.
  symmetry. apply sub_tm_comp. intros [|i]; [reflexivity|].
  rewrite up_sub_shift. exact (SourceSubstitution.subst_args_cancel_wk [var 1] (var (2+i))).
Qed.

Local Lemma value_type :
  V[^ [x]] = eqT A x (M[! [x]]).
Proof. unfold V. now rewrite subst_eqT, EqualityPointElimination.substitute_at_one_weakening. Qed.

Local Lemma lifted_eta_sub y p :
  sub (up_sub 2 (at_ [p;y])) opened = dependent_pair_at_point eta y.
Proof.
  unfold opened, dependent_pair_at_point, shift.
  apply sub_tm_comp, up_sub_comp. intros [|i]; reflexivity.
Qed.

Local Definition first_beta := dependent_point_pair_beta g A C x e.
Local Definition over_beta := dependent_point_pair_over_beta g A C R x e r.
Local Definition back := dependent_point_pair_over_at_center g A C R x e r.
Local Definition over_eq :=
  equality_path_rebase false g (Rx[^ [first_center]]) back back over_center
    (reflT (Rx[^ [first_center]]) back) over_beta.
Local Definition center_eval :=
  dependent_pair_comparison g Cx Rx K eta_x e r first_center first_beta over_center over_eq.
Local Definition central :=
  point_motive_naturality_center g A0 a b M x eta0 eta_E center_eval.
Definition dependent_point_pair_naturality y p :=
  point_motive_naturality_with_center g A0 a b M x eta0 eta_E y p central.

Theorem dependent_point_pair_naturality_typed Sigma Gamma y p :
  definitions_ok Sigma ->
  derivable Sigma (j_ty Gamma A) ->
  derivable Sigma (j_ty (A :: Gamma) C) ->
  derivable Sigma (j_ty (C :: A :: Gamma) R) ->
  derivable Sigma (j_tm (A :: Gamma) M (wk_ty 1 A)) ->
  derivable Sigma (j_tm (R :: C :: A :: Gamma) eta (wk_ty 2 V)) ->
  derivable Sigma (j_tm Gamma x A) ->
  derivable Sigma (j_tm Gamma e Cx) ->
  derivable Sigma (j_tm Gamma r (R[^ [e;x]])) ->
  derivable Sigma (j_tm Gamma y A) ->
  derivable Sigma (j_tm Gamma p (cell Eq g A x y)) ->
  derivable Sigma (j_tm (E ++ Gamma) e_open (wk_ty 1 C)) ->
  derivable Sigma (j_tm (E ++ Gamma) r_open ((sub_ty (up_sub 1 shift) R)[^ [e_open]])) ->
  (forall t q, e_open[! [q;t]] = fst (pair t q)) ->
  (forall t q, r_open[! [q;t]] = snd (pair t q)) ->
  derivable Sigma (j_side (s_gap Eq g A)) ->
  derivable Sigma (j_side (s_gap Eq g Cx)) ->
  C <> star ->
  R <> star ->
  derivable Sigma (j_side (s_gap Eq g (Rx[^ [e]]))) ->
  derivable Sigma (j_side (s_gap Eq g (Rx[^ [first_center]]))) ->
  (forall u v, eqT Cx u v = cell Eq g Cx u v) ->
  (forall u v, eqT (Rx[^ [e]]) u v = cell Eq g (Rx[^ [e]]) u v) ->
  (forall u v, eqT (Rx[^ [first_center]]) u v = cell Eq g (Rx[^ [first_center]]) u v) ->
  (forall t, derivable Sigma (j_tm Gamma t (Rx[^ [first_center]])) ->
    derivable Sigma (j_tm Gamma (reflT (Rx[^ [first_center]]) t) (eqT (Rx[^ [first_center]]) t t))) ->
  derivable Sigma (j_tm Gamma (dependent_point_pair_naturality y p)
    (point_motive_naturality_type g A0 a b M x eta0 eta_E y p)).
Proof.
  intros checked At Ct Rt Mt eta_t xt et rt yt pt oe or' oe_at or_at A_gap C_gap C_cells R_cells
    R_gap1 R_gap2 C_shape R_shape1 R_shape2 R_refl.
  destruct (equality_point_argument_action Sigma Gamma true g A x y p checked At xt A_gap yt pt) as [frame _].
  change (derivable Sigma (j_ctx (E ++ Gamma))) in frame.
  pose proof (dependent_pair_map_weaken C R eta Sigma (A :: Gamma) [path_frame] V checked frame eta_t) as lifted.
  cbn [length DependentPairApplication.shift] in lifted. fold shift opened in lifted.
  assert (C_weak : wk_ty 1 C = sub_ty shift C).
  { unfold wk_ty,shift. now rewrite ren_ty_as_sub. }
  rewrite C_weak in oe.
  pose proof (dependent_pair_apply_typed (sub_ty shift C) (sub_ty (up_sub 1 shift) R) opened Sigma
    (E ++ Gamma) (wk_ty 1 V) e_open r_open checked lifted oe or') as eta_E_t.
  fold eta_E in eta_E_t. rewrite opened_shape in eta_E_t.
  pose proof (dependent_pair_at_point_typed A C R V eta x Sigma Gamma checked eta_t xt) as eta_x_t.
  fold Rx eta_x in eta_x_t. rewrite value_type in eta_x_t.
  assert (A_shape : forall u v, eqT A u v = cell Eq g A u v).
  { intros. exact (formed_higher_equality_type _ _ _ _ _ _ _ _ At). }
  assert (V_at : V[^ [x]] = K).
  { rewrite value_type, A_shape. reflexivity. }
  rewrite A_shape in eta_x_t.
  pose proof rt as rt'.
  rewrite <- dependent_pair_over_at_point_type in rt'. fold Rx in rt'.
  pose proof (dependent_pair_apply_typed Cx Rx eta_x Sigma Gamma K e r checked eta_x_t et rt') as eta0_t.
  unfold eta_x in eta0_t. rewrite dependent_pair_at_point_term in eta0_t. fold at_point eta0 in eta0_t.
  assert (idt : derivable Sigma (j_tm Gamma id (cell Eq g A x x))).
  { unfold id. apply (ContractionReflexivity.refl_at_typed Sigma Gamma g A x x).
    apply ContractionReflexivityTyping.reflexivity_cell_formation; try assumption.
    exact (RenamingInduction.derivable_side_holds _ _ A_gap). }
  destruct (dependent_point_pair_typed g A C R x e r Sigma Gamma x id checked At Ct Rt xt et rt xt idt
    A_gap C_gap C_shape C_cells R_cells) as [ef rf].
  fold pair first_center over_center in ef,rf.
  destruct (dependent_point_pair_beta_typed g A C R x e r Sigma Gamma ef rf) as [eb rb].
  fold pair first_center over_center Cx in eb,rb.
  rewrite <- dependent_pair_over_at_point_type in rf,rb. fold Rx in rf,rb.
  rewrite C_shape in eb. rewrite R_shape2 in rb.
  fold back in rb.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked rf)) as Rx_t.
  assert (R_guard : derivable Sigma (j_side (s_cells (wk_ty 1 Rx)))).
  { eapply derive; [apply r_side|constructor]. unfold Rx, dependent_pair_over_at_point, wk_ty.
    destruct R; [contradiction|discriminate|discriminate]. }
  assert (Rx_open : derivable Sigma (j_ty (Cx :: Gamma) Rx)).
  { exact (dependent_pair_over_at_point_formed Sigma Gamma A C R x checked Rt xt). }
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked et)) as Cx_t.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked eta0_t)) as Kt.
  assert (K_gap : derivable Sigma (j_side (s_gap Eq g K)))
    by (eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]).
  assert (K_shape : forall u v, eqT K u v = cell Eq g K u v).
  { intros. exact (formed_higher_equality_type _ _ _ _ _ _ _ _ Kt). }
  destruct (typed_cell_endpoints _ _ _ _ _ _ _ (Logic.proj2 (term_presupposition _ _ _ _ checked rb)))
    as [_ back_t].
  pose proof (R_refl _ back_t) as back_id.
  rewrite R_shape2 in back_id.
  pose proof (equality_path_rebase_typed Sigma Gamma false g (Rx[^ [first_center]]) back back over_center
    (reflT (Rx[^ [first_center]]) back) _ checked Rx_t R_gap2 back_t back_t rf back_id rb) as over_eq.
  pose proof (dependent_pair_comparison_typed g Cx Rx K eta_x e r Sigma Gamma first_center
    (dependent_point_pair_beta g A C x e) over_center _ checked Cx_t Rx_open Kt
    eta_x_t et rt' ef rf eb over_eq C_gap R_guard R_gap1 R_gap2 K_gap R_shape1 K_shape
    (fun t => formed_higher_reflexivity_typed _ _ _ _ _ _ t Kt)) as center_t.
  unfold DependentPairPathApplication.fixed, eta_x in center_t.
  rewrite !dependent_pair_at_point_term in center_t. fold at_point eta0 in center_t.
  assert (eta_E_at : forall t q, eta_E[! [q;t]] = at_point t (fst (pair t q)) (snd (pair t q))).
  { intros t q. unfold eta_E. rewrite subst_instantiated_source. cbn [sub_args map length].
    rewrite lifted_eta_sub, oe_at, or_at, dependent_pair_at_point_term. reflexivity. }
  assert (center_same : derivable Sigma (j_tm Gamma center_eval
    (eqT K (eta_E[! [id;x]]) eta0))).
  { rewrite eta_E_at. exact center_t. }
  pose proof (point_motive_naturality_center_typed g A0 a b M x eta0 eta_E Sigma Gamma center_eval
    checked At xt Mt eta0_t center_same) as central_t.
  exact (point_motive_naturality_application_typed g A0 a b M x eta0 eta_E Sigma Gamma y p central
    checked At xt yt pt Mt eta0_t eta_E_t central_t).
Qed.
Theorem dependent_point_pair_naturality_inhabited Sigma Gamma y p :
  definitions_ok Sigma ->
  derivable Sigma (j_ty Gamma A) ->
  derivable Sigma (j_ty (A :: Gamma) C) ->
  derivable Sigma (j_ty (C :: A :: Gamma) R) ->
  derivable Sigma (j_tm (A :: Gamma) M (wk_ty 1 A)) ->
  derivable Sigma (j_tm (R :: C :: A :: Gamma) eta (wk_ty 2 V)) ->
  derivable Sigma (j_tm Gamma x A) ->
  derivable Sigma (j_tm Gamma e Cx) ->
  derivable Sigma (j_tm Gamma r (R[^ [e;x]])) ->
  derivable Sigma (j_tm Gamma y A) ->
  derivable Sigma (j_tm Gamma p (cell Eq g A x y)) ->
  derivable Sigma (j_tm (E ++ Gamma) e_open (wk_ty 1 C)) ->
  derivable Sigma (j_tm (E ++ Gamma) r_open ((sub_ty (up_sub 1 shift) R)[^ [e_open]])) ->
  (forall t q, e_open[! [q;t]] = fst (pair t q)) ->
  (forall t q, r_open[! [q;t]] = snd (pair t q)) ->
  derivable Sigma (j_side (s_gap Eq g A)) ->
  derivable Sigma (j_side (s_gap Eq g Cx)) ->
  C <> star ->
  R <> star ->
  derivable Sigma (j_side (s_gap Eq g (Rx[^ [e]]))) ->
  derivable Sigma (j_side (s_gap Eq g (Rx[^ [first_center]]))) ->
  (forall u v, eqT Cx u v = cell Eq g Cx u v) ->
  (forall u v, eqT (Rx[^ [e]]) u v = cell Eq g (Rx[^ [e]]) u v) ->
  (forall u v, eqT (Rx[^ [first_center]]) u v = cell Eq g (Rx[^ [first_center]]) u v) ->
  (forall t, derivable Sigma (j_tm Gamma t (Rx[^ [first_center]])) ->
    derivable Sigma (j_tm Gamma (reflT (Rx[^ [first_center]]) t) (eqT (Rx[^ [first_center]]) t t))) ->
  exists result, derivable Sigma (j_tm Gamma result (point_motive_naturality_type g A0 a b M x eta0 eta_E y p)).
Proof.
  intros checked At Ct Rt Mt eta_t xt et rt yt pt oe or' oe_at or_at A_gap C_gap C_cells R_cells
    R_gap1 R_gap2 C_shape R_shape1 R_shape2 R_refl.
  exists (dependent_point_pair_naturality y p).
  exact (dependent_point_pair_naturality_typed Sigma Gamma y p checked At Ct Rt Mt eta_t xt et rt yt pt
    oe or' oe_at or_at A_gap C_gap C_cells R_cells R_gap1 R_gap2 C_shape R_shape1 R_shape2 R_refl).
Qed.
End Natural.
