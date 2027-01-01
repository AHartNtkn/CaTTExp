(* Constant-result application preserves differences of parallel paths. *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ConeSubstitution ConstantResultComposition ConstantResultPathChange
  ContractionReflexivity ContractionReflexivityTyping EqualityActionComputation EqualityPathTransport
  EqualityPointElimination EqualityTargetTransportLaws EqualityTelescopeFormation Presupposition RenamingInduction
  RenamingSound RenamingSyntax RenamingSubstitution ResultTypeFormation SourceSubstitution SquareResultCongruence SimultaneousWhiskDiskTyping
  TypedRenaming.
Import ListNotations.

Section Difference.
Context (g : nat) (A0 B0 : ty) (a a' b b' F u w e : tm).
Local Definition A := cell Eq g A0 a a'.
Local Definition B := cell Eq g B0 b b'.
Local Definition image t := F[! [t]].
Local Definition ap t t' p := square_result_congruence g A B F t t' p.
Local Definition difference v f := equality_path_rebase false g A u w v e f.
Local Definition left_side v f := ap u v (difference v f).
Local Definition right_side v f := equality_path_rebase false g B (image u) (image w) (image v) (ap u w e) (ap v w f).
Local Definition diff_type v f := eqT (eqT B (image u) (image v)) (left_side v f) (right_side v f).
Local Definition idw := refl (inverse_hom g A) w.
Local Definition cap_left := constant_result_path_change g A B u w F (difference w idw) e (equality_path_rebase_unit g A u w e).
Local Definition cap_right := equality_path_rebase_from_unit g B (image u) (image w) (ap u w e)
  (ap w w idw) (constant_result_congruence_beta g A B F w).
Local Definition center := equality_path_rebase false g (eqT B (image u) (image w))
  (left_side w idw) (ap u w e) (right_side w idw) cap_left cap_right.

Local Lemma difference_type_formed Sigma Gamma v f :
  definitions_ok Sigma ->
  derivable Sigma (j_ty Gamma A) ->
  derivable Sigma (j_ty Gamma B) ->
  derivable Sigma (j_tm (A :: Gamma) F (wk_ty 1 B)) ->
  derivable Sigma (j_tm Gamma u A) ->
  derivable Sigma (j_tm Gamma v A) ->
  derivable Sigma (j_tm Gamma w A) ->
  derivable Sigma (j_tm Gamma e (cell Eq g A u w)) ->
  derivable Sigma (j_tm Gamma f (cell Eq g A v w)) ->
  derivable Sigma (j_ty Gamma (diff_type v f)).
Proof.
  intros checked A_type B_type F_type u_type v_type w_type e_type f_type.
  assert (A_gap : derivable Sigma (j_side (s_gap Eq g A)))
    by (eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]).
  assert (B_gap : derivable Sigma (j_side (s_gap Eq g B)))
    by (eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]).
  assert (ap_typed : forall p q t, derivable Sigma (j_tm Gamma p A) -> derivable Sigma (j_tm Gamma q A) ->
    derivable Sigma (j_tm Gamma t (cell Eq g A p q)) -> derivable Sigma (j_tm Gamma (ap p q t) (cell Eq g B (image p) (image q)))).
  { intros p q t p_type q_type t_type.
    pose proof (constant_result_congruence_typed Sigma Gamma g A B F p q t checked A_type B_type A_gap
      (fun x => formed_higher_reflexivity_typed _ _ _ _ _ _ x B_type) F_type p_type q_type t_type) as appl.
    rewrite (formed_higher_equality_type Sigma Gamma g B0 b b' _ _ B_type) in appl. exact appl. }
  pose proof (equality_path_rebase_typed Sigma Gamma false g A u w v e f
    checked A_type A_gap u_type w_type v_type e_type f_type) as diff.
  pose proof (ap_typed _ _ _ u_type v_type diff) as left_type.
  pose proof (constant_body_instance Sigma Gamma A B F u checked F_type u_type) as iu.
  pose proof (constant_body_instance Sigma Gamma A B F v checked F_type v_type) as iv.
  pose proof (constant_body_instance Sigma Gamma A B F w checked F_type w_type) as iw.
  pose proof (equality_path_rebase_typed Sigma Gamma false g B (image u) (image w) (image v) (ap u w e) (ap v w f)
    checked B_type B_gap iu iw iv (ap_typed _ _ _ u_type w_type e_type) (ap_typed _ _ _ v_type w_type f_type)) as right_type.
  unfold diff_type,B. rewrite (formed_higher_equality_type Sigma Gamma g B0 b b' (image u) (image v) B_type).
  apply equality_type_formation_at_last_gap; [|exact left_type|exact right_type].
  exact (Logic.proj2 (term_presupposition _ _ _ _ checked left_type)).
Qed.

Local Lemma center_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_ty Gamma A) ->
  derivable Sigma (j_ty Gamma B) ->
  derivable Sigma (j_tm (A :: Gamma) F (wk_ty 1 B)) ->
  derivable Sigma (j_tm Gamma u A) ->
  derivable Sigma (j_tm Gamma w A) ->
  derivable Sigma (j_tm Gamma e (cell Eq g A u w)) ->
  derivable Sigma (j_tm Gamma center (diff_type w idw)).
Proof.
  intros checked A_type B_type F_type u_type w_type e_type.
  assert (A_gap : derivable Sigma (j_side (s_gap Eq g A)))
    by (eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]).
  assert (B_gap : derivable Sigma (j_side (s_gap Eq g B)))
    by (eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]).
  assert (ww_type : derivable Sigma (j_ty Gamma (cell Eq g A w w))).
  { apply reflexivity_cell_formation; try assumption. now apply derivable_side_holds in A_gap. }
  pose proof (refl_at_typed Sigma Gamma g A w w ww_type) as idw_type.
  pose proof (constant_body_instance Sigma Gamma A B F u checked F_type u_type) as iu.
  pose proof (constant_body_instance Sigma Gamma A B F w checked F_type w_type) as iw.
  pose proof (equality_path_rebase_typed Sigma Gamma false g A u w w e idw
    checked A_type A_gap u_type w_type w_type e_type idw_type) as d_type.
  pose proof (equality_path_rebase_unit_typed g A u w e Sigma Gamma
    checked A_type A_gap u_type w_type e_type) as src_cap.
  assert (B_refl : forall t, derivable Sigma (j_tm Gamma t B) -> derivable Sigma (j_tm Gamma (reflT B t) (eqT B t t)))
    by exact (fun t => formed_higher_reflexivity_typed _ _ _ _ _ _ t B_type).
  assert (B_refl' : forall t, derivable Sigma (j_tm (cell Eq g A u w :: Gamma) t (wk_ty 1 B)) ->
    derivable Sigma (j_tm (cell Eq g A u w :: Gamma) (reflT (wk_ty 1 B) t) (eqT (wk_ty 1 B) t t))).
  { intros t t_type. pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked t_type)) as B'.
    unfold wk_ty,B in *. eapply formed_higher_reflexivity_typed; eassumption. }
  pose proof (constant_result_congruence_typed Sigma Gamma g A B F u w e
    checked A_type B_type A_gap B_refl F_type u_type w_type e_type) as edge_type.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked edge_type)) as span_type.
  assert (span_refl : forall t, derivable Sigma (j_tm Gamma t (eqT B (image u) (image w))) ->
    derivable Sigma (j_tm Gamma (reflT (eqT B (image u) (image w)) t) (eqT (eqT B (image u) (image w)) t t))).
  { intros t t_type. assert (shape : eqT B (image u) (image w) = cell Eq g B (image u) (image w))
      by exact (formed_higher_equality_type Sigma Gamma g B0 b b' _ _ B_type).
    rewrite shape in *. eapply formed_higher_reflexivity_typed; [rewrite <- shape; exact span_type|exact t_type]. }
  pose proof (constant_result_path_change_typed g A B u w F Sigma Gamma
    (difference w idw) e (equality_path_rebase_unit g A u w e)
    checked A_type B_type A_gap B_refl B_refl' span_refl F_type u_type w_type d_type e_type src_cap) as left_cap_type.
  pose proof (constant_result_congruence_typed Sigma Gamma g A B F w w idw
    checked A_type B_type A_gap B_refl F_type w_type w_type idw_type) as id_image_type.
  pose proof (constant_result_congruence_beta_from_typed _ _ _ _ _ _ _ _ _ _ id_image_type) as id_image_beta.
  assert (B_shape : forall s t, eqT B s t = cell Eq g B s t)
    by (intros; exact (formed_higher_equality_type Sigma Gamma g B0 b b' _ _ B_type)).
  assert (B_refl_shape : forall s, reflT B s = refl (inverse_hom g B) s).
  { intro s. unfold B,reflT,inverse_hom,last_gap. cbn [view with_face set_gap faces]. now destruct (faces (view B0)). }
  change (derivable Sigma (j_tm Gamma (ap u w e) (eqT B (image u) (image w)))) in edge_type.
  change (derivable Sigma (j_tm Gamma (ap w w idw) (eqT B (image w) (image w)))) in id_image_type.
  change (derivable Sigma (j_tm Gamma (constant_result_congruence_beta g A B F w)
    (eqT (eqT B (image w) (image w)) (ap w w idw) (reflT B (image w))))) in id_image_beta.
  rewrite B_shape in edge_type,id_image_type,id_image_beta. rewrite B_refl_shape in id_image_beta.
  pose proof (equality_path_rebase_from_unit_typed g B (image u) (image w) (ap u w e) Sigma Gamma
    (ap w w idw) (constant_result_congruence_beta g A B F w)
    checked B_type B_gap iu iw edge_type id_image_type id_image_beta) as right_cap_type.
  pose proof (equality_path_rebase_typed Sigma Gamma false g B (image u) (image w) (image w) (ap u w e) (ap w w idw)
    checked B_type B_gap iu iw iw edge_type id_image_type) as right_type.
  pose proof (constant_result_congruence_typed Sigma Gamma g A B F u w (difference w idw)
    checked A_type B_type A_gap B_refl F_type u_type w_type d_type) as left_type.
  assert (span_gap : derivable Sigma (j_side (s_gap Eq g (eqT B (image u) (image w))))).
  { rewrite B_shape. eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]. }
  assert (span_shape : forall s t, eqT (eqT B (image u) (image w)) s t = cell Eq g (eqT B (image u) (image w)) s t).
  { intros. rewrite B_shape. eapply formed_higher_equality_type. rewrite <- B_shape. exact span_type. }
  change (derivable Sigma (j_tm Gamma cap_left (eqT (eqT B (image u) (image w)) (left_side w idw) (ap u w e)))) in left_cap_type.
  rewrite <- B_shape in right_cap_type,right_type,edge_type.
  change (derivable Sigma (j_tm Gamma cap_right (eqT (eqT B (image u) (image w)) (right_side w idw) (ap u w e)))) in right_cap_type.
  unfold center,diff_type. rewrite span_shape in left_cap_type,right_cap_type |- *.
  eapply equality_path_rebase_typed; eassumption.
Qed.
End Difference.

Local Lemma difference_type_substitution rho g A0 B0 a a' b b' F u w e v f :
  sub_ty rho (diff_type g A0 B0 a a' b b' F u w e v f) =
  diff_type g (sub_ty rho A0) (sub_ty rho B0) (sub rho a) (sub rho a') (sub rho b) (sub rho b')
    (sub (up_sub 1 rho) F) (sub rho u) (sub rho w) (sub rho e) (sub rho v) (sub rho f).
Proof.
  unfold diff_type,left_side,right_side,difference,ap,image,A,B.
  assert (cell_action : forall T s t, sub_ty rho (cell Eq g T s t) =
    cell Eq g (sub_ty rho T) (sub rho s) (sub rho t)) by reflexivity.
  rewrite !subst_eqT,!constant_result_congruence_substitution,!equality_path_rebase_substitution,!cell_action,
    !SourceSubstitution.subst_instantiated_source.
  now rewrite !constant_result_congruence_substitution, !cell_action.
Qed.

Section Eliminate.
Context (g : nat) (A0 B0 : ty) (a a' b b' F u w e : tm).
Local Definition T := cell Eq g A0 a a'.
Local Definition U := cell Eq g B0 b b'.
Local Definition E := [eq_point_type false g T w;T].
Local Definition F2 := sub (up_sub 1 (fun i => var (2+i))) F.
Local Definition motive :=
  diff_type g (wk_ty 2 A0) (wk_ty 2 B0) (wk 2 a) (wk 2 a') (wk 2 b) (wk 2 b') F2 (wk 2 u) (wk 2 w) (wk 2 e) (var 1) (var 0).
Definition constant_result_congruence_difference v f :=
  con (ordinary_motive (ePt false g T w)) motive (center g A0 B0 a a' b b' F u w e) [f;v].

Local Lemma motive_at v f :
  motive[^ [f;v]] = diff_type g A0 B0 a a' b b' F u w e v f.
Proof.
  unfold motive,F2. rewrite difference_type_substitution.
  assert (drop_type : forall T0, (wk_ty 2 T0)[^ [f;v]] = T0).
  { intro T0. unfold wk_ty. rewrite ren_ty_as_sub. transitivity (sub_ty var T0).
    - apply sub_ty_comp. intro i. exact (SourceSubstitution.subst_args_cancel_wk [f;v] (var i)).
    - apply sub_ty_identity. intros i; reflexivity. }
  assert (drop_open : sub (up_sub 1 (at_ [f;v])) (sub (up_sub 1 (fun i => var (2+i))) F) = F).
  { transitivity (sub (up_sub 1 var) F).
    - apply sub_tm_comp,up_sub_comp. intro i. exact (SourceSubstitution.subst_args_cancel_wk [f;v] (var i)).
    - apply sub_tm_identity,up_sub_identity. intros i; reflexivity. }
  now rewrite !drop_type,drop_open,!(SourceSubstitution.subst_args_cancel_wk [f;v]).
Qed.

Theorem constant_result_congruence_difference_typed Sigma Gamma v f :
  definitions_ok Sigma ->
  derivable Sigma (j_ty Gamma T) ->
  derivable Sigma (j_ty Gamma U) ->
  derivable Sigma (j_tm (T :: Gamma) F (wk_ty 1 U)) ->
  derivable Sigma (j_tm Gamma u T) ->
  derivable Sigma (j_tm Gamma v T) ->
  derivable Sigma (j_tm Gamma w T) ->
  derivable Sigma (j_tm Gamma e (cell Eq g T u w)) ->
  derivable Sigma (j_tm Gamma f (cell Eq g T v w)) ->
  derivable Sigma (j_tm Gamma (constant_result_congruence_difference v f) (diff_type g A0 B0 a a' b b' F u w e v f)).
Proof.
  intros checked T_type U_type F_type u_type v_type w_type e_type f_type.
  assert (gap : derivable Sigma (j_side (s_gap Eq g T)))
    by (eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]).
  pose proof (equality_point_argument_action Sigma Gamma false g T w v f
    checked T_type w_type gap v_type f_type) as [frame _].
  change (derivable Sigma (j_ctx (E ++ Gamma))) in frame.
  pose proof (weaken_typed_term_aligned _ _ E _ _ checked frame u_type) as u'.
  pose proof (weaken_typed_term_aligned _ _ E _ _ checked frame w_type) as w'.
  pose proof (weaken_typed_term_aligned _ _ E _ _ checked frame e_type) as e'.
  pose proof (variable_derivable Sigma (E ++ Gamma) 1 T frame eq_refl) as v'.
  pose proof (variable_derivable Sigma (E ++ Gamma) 0 (eq_point_type false g T w) frame eq_refl) as f'.
  change (derivable Sigma (j_tm (E ++ Gamma) (var 1) (wk_ty 2 T))) in v'.
  change (derivable Sigma (j_tm (E ++ Gamma) (var 0)
    (cell Eq g (wk_ty 1 (wk_ty 1 T)) (var 1) (wk 1 (wk 1 w))))) in f'.
  rewrite (wk_ty_plus 1 1 T),(wk_add 1 1 w) in f'.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked v')) as T'.
  pose proof (SimultaneousWhiskDiskTyping.weaken_type_checked Sigma Gamma E U checked frame U_type) as U'.
  pose proof (constant_body_weaken_under_input Sigma Gamma E T U F checked frame F_type) as F'.
  assert (M : derivable Sigma (j_ty (E ++ Gamma) motive)).
  { unfold motive. apply difference_type_formed; assumption. }
  assert (guard : derivable Sigma (j_side (s_cells motive)))
    by (eapply derive; [apply r_side|constructor]; discriminate).
  assert (base : derivable Sigma (j_tm Gamma (center g A0 B0 a a' b b' F u w e) (motive[^ eq_point_data g T w]))).
  { unfold eq_point_data. rewrite motive_at. now apply center_typed. }
  unfold constant_result_congruence_difference. rewrite <- motive_at.
  now apply equality_point_elimination_typed.
Qed.
End Eliminate.
