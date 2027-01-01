(* A pointwise equality with the identity is natural along paths. *)
From Stdlib Require Import List Arith Lia.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ConeSubstitution ContractionReflexivity ContractionReflexivityTyping
  DependentEqualityFields EqualityActionComputation EqualityCongruenceTyping EqualityDifferenceReadback EqualityPathTransport
  EqualityPointElimination EqualityTargetTransportLaws EqualityTelescopeFormation Presupposition RenamingInduction
  RenamingSound RenamingSyntax RenamingSubstitution ResultTypeFormation SignatureContextSubstitution SourceSubstitution SquareResultCongruence
  SubstitutionJudgment TermFormation TypedRenaming.
Import ListNotations.

Section Natural.
Context (g : nat) (C : ty) (u v F eta x : tm).
Local Definition A := cell Eq g C u v.
Local Definition image t := F[! [t]].
Local Definition normalize t := eta[! [t]].
Local Definition Q t := cell Eq g A (image x) t.
Local Definition moved y p := square_result_congruence g A A F x y p.
Local Definition left_route y p := target_transport g A (image x) (image y) y (moved y p) (normalize y).
Local Definition right_route y p := target_transport g A (image x) x y (normalize x) p.
Definition normalization_naturality_type y p := eqT (Q y) (left_route y p) (right_route y p).
Lemma normalization_naturality_type_expansion y p :
  normalization_naturality_type y p =
  eqT (cell Eq g A (F[! [x]]) y)
    (target_transport g A (F[! [x]]) (F[! [y]]) y (square_result_congruence g A A F x y p) (eta[! [y]]))
    (target_transport g A (F[! [x]]) x y (eta[! [x]]) p).
Proof. reflexivity. Qed.
Local Definition identity_x := refl (inverse_hom g A) x.
Local Definition identity_image := refl (inverse_hom g A) (image x).
Local Definition before := target_transport g A (image x) (image x) x identity_image (normalize x).
Local Definition left_step :=
  target_transport_path_change g A (image x) (image x) x (normalize x)
    (moved x identity_x) identity_image (constant_result_congruence_beta g A A F x).
Local Definition center_head :=
  equality_path_rebase true g (Q x) (left_route x identity_x) before (normalize x)
    left_step (target_transport_reflexivity g A (image x) x (normalize x)).
Local Definition center :=
  equality_path_rebase false g (Q x) (left_route x identity_x) (normalize x) (right_route x identity_x)
    center_head (target_transport_right_identity g A x (image x) (normalize x)).

Local Lemma instances_typed Sigma Gamma t :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma t A) ->
  derivable Sigma (j_tm (A :: Gamma) F (wk_ty 1 A)) ->
  derivable Sigma (j_tm (A :: Gamma) eta (eqT (wk_ty 1 A) F (var 0))) ->
  derivable Sigma (j_tm Gamma (image t) A) /\
  derivable Sigma (j_tm Gamma (normalize t) (eqT A (image t) t)).
Proof.
  intros checked t_type F_type eta_type.
  assert (actual : derivable Sigma (j_args Gamma [t] [A])).
  { apply arguments_ext_iff. split.
    - apply arguments_empty_iff. exact (term_context Sigma Gamma t A t_type).
    - now rewrite EqualityCongruenceTyping.substitute_empty_type. }
  pose proof (EqualityCongruenceTyping.relative_term_substitution Sigma Gamma [A] [t] F _ checked actual F_type) as image_type.
  pose proof (EqualityCongruenceTyping.relative_term_substitution Sigma Gamma [A] [t] eta _ checked actual eta_type) as eta_result.
  rewrite subst_eqT,EqualityPointElimination.substitute_at_one_weakening in eta_result.
  rewrite EqualityPointElimination.substitute_at_one_weakening in image_type.
  exact (conj image_type eta_result).
Qed.

Local Lemma naturality_type_formed Sigma Gamma y p :
  definitions_ok Sigma ->
  derivable Sigma (j_ty Gamma A) ->
  derivable Sigma (j_side (s_gap Eq g A)) ->
  derivable Sigma (j_tm Gamma x A) ->
  derivable Sigma (j_tm Gamma y A) ->
  derivable Sigma (j_tm Gamma p (cell Eq g A x y)) ->
  derivable Sigma (j_tm (A :: Gamma) F (wk_ty 1 A)) ->
  derivable Sigma (j_tm (A :: Gamma) eta (eqT (wk_ty 1 A) F (var 0))) ->
  derivable Sigma (j_ty Gamma (normalization_naturality_type y p)).
Proof.
  intros checked A_type gap x_type y_type p_type F_type eta_type.
  destruct (instances_typed Sigma Gamma x checked x_type F_type eta_type) as [Fx eta_x].
  destruct (instances_typed Sigma Gamma y checked y_type F_type eta_type) as [Fy eta_y].
  assert (formed : forall t u, derivable Sigma (j_tm Gamma t A) -> derivable Sigma (j_tm Gamma u A) ->
    derivable Sigma (j_ty Gamma (cell Eq g A t u))).
  { intros. apply reflexivity_cell_formation; try assumption. now apply derivable_side_holds in gap. }
  assert (shape : forall t u, derivable Sigma (j_tm Gamma t A) -> derivable Sigma (j_tm Gamma u A) ->
    eqT A t u = cell Eq g A t u).
  { intros t t0 _ _. exact (formed_higher_equality_type Sigma Gamma g C u v t t0 A_type). }
  pose proof (constant_result_congruence_typed Sigma Gamma g A A F x y p checked A_type A_type gap
    (fun t t_ty => formed_higher_reflexivity_typed _ _ _ _ _ _ t A_type t_ty) F_type x_type y_type p_type) as ap.
  change (derivable Sigma (j_tm Gamma (moved y p) (eqT A (image x) (image y)))) in ap.
  rewrite (shape _ _ Fx Fy) in ap.
  rewrite (shape _ _ Fx x_type) in eta_x.
  rewrite (shape _ _ Fy y_type) in eta_y.
  pose proof (target_transport_typed Sigma Gamma g A (image x) (image y) y (moved y p) (normalize y)
    checked A_type gap Fx Fy y_type ap eta_y) as left_type.
  pose proof (target_transport_typed Sigma Gamma g A (image x) x y (normalize x) p
    checked A_type gap Fx x_type y_type eta_x p_type) as right_type.
  unfold normalization_naturality_type. apply equality_type_formation_at_last_gap; [|exact left_type|exact right_type].
  exact (Logic.proj2 (term_presupposition _ _ _ _ checked left_type)).
Qed.

Local Lemma center_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_ty Gamma A) ->
  derivable Sigma (j_side (s_gap Eq g A)) ->
  derivable Sigma (j_tm Gamma x A) ->
  derivable Sigma (j_tm (A :: Gamma) F (wk_ty 1 A)) ->
  derivable Sigma (j_tm (A :: Gamma) eta (eqT (wk_ty 1 A) F (var 0))) ->
  derivable Sigma (j_tm Gamma center (normalization_naturality_type x identity_x)).
Proof.
  intros checked A_type gap x_type F_type eta_type.
  destruct (instances_typed Sigma Gamma x checked x_type F_type eta_type) as [Fx eta_x].
  assert (formed : forall t u, derivable Sigma (j_tm Gamma t A) -> derivable Sigma (j_tm Gamma u A) ->
    derivable Sigma (j_ty Gamma (cell Eq g A t u))).
  { intros. apply reflexivity_cell_formation; try assumption. now apply derivable_side_holds in gap. }
  assert (shape : forall t u, derivable Sigma (j_tm Gamma t A) -> derivable Sigma (j_tm Gamma u A) ->
    eqT A t u = cell Eq g A t u).
  { intros t t0 _ _. exact (formed_higher_equality_type Sigma Gamma g C u v t t0 A_type). }
  pose proof (refl_at_typed Sigma Gamma g A x x (formed x x x_type x_type)) as id_type.
  pose proof (refl_at_typed Sigma Gamma g A (image x) (image x) (formed _ _ Fx Fx)) as image_id_type.
  pose proof (constant_result_congruence_typed Sigma Gamma g A A F x x identity_x checked A_type A_type gap
    (fun t t_ty => formed_higher_reflexivity_typed _ _ _ _ _ _ t A_type t_ty) F_type x_type x_type id_type) as ap.
  pose proof (constant_result_congruence_beta_from_typed _ _ _ _ _ _ _ _ _ _ ap) as ap_beta.
  assert (refl_shape : forall t, reflT A t = refl (inverse_hom g A) t).
  { intro t. unfold A,reflT,inverse_hom,last_gap. cbn [view with_face set_gap faces].
    now destruct (faces (view C)). }
  change (derivable Sigma (j_tm Gamma (moved x identity_x) (eqT A (image x) (image x)))) in ap.
  change (derivable Sigma (j_tm Gamma (constant_result_congruence_beta g A A F x)
    (eqT (eqT A (image x) (image x)) (moved x identity_x) (reflT A (image x))))) in ap_beta.
  rewrite (shape _ _ Fx Fx) in ap,ap_beta. rewrite !refl_shape in ap_beta.
  rewrite (shape _ _ Fx x_type) in eta_x.
  pose proof (target_transport_typed Sigma Gamma g A (image x) (image x) x (moved x identity_x) (normalize x)
    checked A_type gap Fx Fx x_type ap eta_x) as left_type.
  pose proof (target_transport_typed Sigma Gamma g A (image x) (image x) x identity_image (normalize x)
    checked A_type gap Fx Fx x_type image_id_type eta_x) as middle_type.
  pose proof (target_transport_typed Sigma Gamma g A (image x) x x (normalize x) identity_x
    checked A_type gap Fx x_type x_type eta_x id_type) as right_type.
  pose proof (target_transport_path_change_typed g A (image x) (image x) x (normalize x)
    Sigma Gamma (moved x identity_x) identity_image (constant_result_congruence_beta g A A F x)
    checked A_type gap Fx Fx x_type eta_x ap image_id_type ap_beta) as first.
  pose proof (target_transport_reflexivity_typed g A (image x) x (normalize x) Sigma Gamma
    checked A_type gap Fx x_type eta_x) as second.
  pose proof (target_transport_right_identity_typed g A x Sigma Gamma (image x) (normalize x)
    checked A_type gap Fx x_type eta_x) as third.
  pose proof (formed _ _ Fx x_type) as Q_type.
  assert (Q_gap : derivable Sigma (j_side (s_gap Eq g (Q x))))
    by (eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]).
  assert (Q_shape : forall s t, eqT (Q x) s t = cell Eq g (Q x) s t)
    by (intros; exact (formed_higher_equality_type Sigma Gamma g A (image x) x _ _ Q_type)).
  change (derivable Sigma (j_tm Gamma left_step (eqT (Q x) (left_route x identity_x) before))) in first.
  change (derivable Sigma (j_tm Gamma (target_transport_reflexivity g A (image x) x (normalize x))
    (eqT (Q x) before (normalize x)))) in second.
  change (derivable Sigma (j_tm Gamma (target_transport_right_identity g A x (image x) (normalize x))
    (eqT (Q x) (right_route x identity_x) (normalize x)))) in third.
  unfold center,center_head,normalization_naturality_type. rewrite Q_shape in first,second,third |- *.
  eapply equality_path_rebase_typed; try eassumption. eapply equality_path_rebase_typed; eassumption.
Qed.
End Natural.

Local Lemma naturality_action rho g C u v F eta x y p :
  sub_ty rho (normalization_naturality_type g C u v F eta x y p) =
  normalization_naturality_type g (sub_ty rho C) (sub rho u) (sub rho v) (sub (up_sub 1 rho) F) (sub (up_sub 1 rho) eta)
    (sub rho x) (sub rho y) (sub rho p).
Proof.
  unfold normalization_naturality_type,Q,left_route,right_route,moved,image,normalize,A.
  assert (cell_action : forall T s t, sub_ty rho (cell Eq g T s t) =
    cell Eq g (sub_ty rho T) (sub rho s) (sub rho t)) by reflexivity.
  rewrite subst_eqT, cell_action, !target_transport_substitution, constant_result_congruence_substitution,!cell_action.
  now rewrite !SourceSubstitution.subst_instantiated_source.
Qed.

Section Eliminate.
Context (g : nat) (C : ty) (u v F eta x : tm).
Local Definition T := cell Eq g C u v.
Local Definition E := [eq_point_type true g T x;T].
Local Definition shift := fun i => var (2 + i).
Local Definition lift t := sub (up_sub 1 shift) t.
Local Definition motive :=
  normalization_naturality_type g (wk_ty 2 C) (wk 2 u) (wk 2 v) (lift F) (lift eta) (wk 2 x) (var 1) (var 0).
Definition equality_normalization_naturality y p :=
  con (ordinary_motive (ePt true g T x)) motive (center g C u v F eta x) [p;y].

Local Lemma drop_lift y p t : sub (up_sub 1 (at_ [p;y])) (lift t) = t.
Proof.
  unfold lift.
  transitivity (sub (up_sub 1 var) t); [|apply sub_tm_identity, up_sub_identity; intro i; reflexivity].
  apply sub_tm_comp, up_sub_comp. intro i.
  exact (SourceSubstitution.subst_args_cancel_wk [p;y] (var i)).
Qed.

Local Lemma motive_at y p : motive[^ [p;y]] = normalization_naturality_type g C u v F eta x y p.
Proof.
  unfold motive. rewrite naturality_action.
  assert (drop_C : (wk_ty 2 C)[^ [p;y]] = C).
  { unfold wk_ty. rewrite ren_ty_as_sub. transitivity (sub_ty var C).
    - apply sub_ty_comp. intro i. exact (SourceSubstitution.subst_args_cancel_wk [p;y] (var i)).
    - apply sub_ty_identity. intro i. reflexivity. }
  now rewrite drop_C,!drop_lift,!(SourceSubstitution.subst_args_cancel_wk [p;y]).
Qed.

Theorem equality_normalization_naturality_typed Sigma Gamma y p :
  definitions_ok Sigma ->
  derivable Sigma (j_ty Gamma T) ->
  derivable Sigma (j_tm Gamma x T) ->
  derivable Sigma (j_tm Gamma y T) ->
  derivable Sigma (j_tm Gamma p (cell Eq g T x y)) ->
  derivable Sigma (j_tm (T :: Gamma) F (wk_ty 1 T)) ->
  derivable Sigma (j_tm (T :: Gamma) eta (eqT (wk_ty 1 T) F (var 0))) ->
  derivable Sigma (j_tm Gamma (equality_normalization_naturality y p) (normalization_naturality_type g C u v F eta x y p)).
Proof.
  intros checked T_type x_type y_type p_type F_type eta_type.
  assert (gap : derivable Sigma (j_side (s_gap Eq g T)))
    by (eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]).
  pose proof (equality_point_argument_action Sigma Gamma true g T x y p
    checked T_type x_type gap y_type p_type) as [frame _].
  change (derivable Sigma (j_ctx (E ++ Gamma))) in frame.
  pose proof (weaken_typed_term_aligned _ _ E _ _ checked frame x_type) as x'.
  pose proof (variable_derivable Sigma (E ++ Gamma) 1 T frame eq_refl) as y'.
  pose proof (variable_derivable Sigma (E ++ Gamma) 0 (eq_point_type true g T x) frame eq_refl) as p'.
  change (derivable Sigma (j_tm (E ++ Gamma) (var 1) (wk_ty 2 T))) in y'.
  change (derivable Sigma (j_tm (E ++ Gamma) (var 0)
    (cell Eq g (wk_ty 1 (wk_ty 1 T)) (wk 1 (wk 1 x)) (var 1)))) in p'.
  rewrite wk_ty_plus,wk_add in p'.
  assert (lift_lookup : forall i, var (up_ren 1 (Nat.add 2) i) = up_sub 1 shift i).
  { intros [|i]; [reflexivity|]. unfold shift. rewrite up_sub_shift. change (var (1 + (2 + (S i - 1))) = var (1 + (2 + i))). f_equal. lia. }
  assert (frame_shape : ren_prefix (Nat.add 2) [T] = [wk_ty 2 T]).
  { change ([sub_ty (up_sub 0 shift) T] = [wk_ty 2 T]).
    f_equal. unfold wk_ty. rewrite ren_ty_as_sub. apply sub_ty_ext, SignatureContextSubstitution.up_sub_zero. }
  assert (shift_type : sub_ty shift T = wk_ty 2 T) by (unfold wk_ty,shift; now rewrite ren_ty_as_sub).
  assert (F' : derivable Sigma (j_tm (wk_ty 2 T :: E ++ Gamma) (lift F) (wk_ty 1 (wk_ty 2 T)))).
  { pose proof (derivable_renaming_aligned Sigma checked _ F_type Gamma (E ++ Gamma) [T] (Nat.add 2) eq_refl
      (typed_renaming_weaken Sigma Gamma E frame)) as Renamed.
    rewrite frame_shape in Renamed.
    change (derivable Sigma (j_tm (wk_ty 2 T :: E ++ Gamma)
      (ren (up_ren 1 (Nat.add 2)) F) (ren_ty (up_ren 1 (Nat.add 2)) (wk_ty 1 T)))) in Renamed.
    rewrite ren_tm_as_sub, ren_ty_as_sub, (SourceSubstitution.sub_agree _ _ _ lift_lookup), (sub_ty_ext _ _ _ lift_lookup), subst_wk_ty, shift_type in Renamed.
    exact Renamed. }
  assert (eta' : derivable Sigma (j_tm (wk_ty 2 T :: E ++ Gamma) (lift eta) (eqT (wk_ty 1 (wk_ty 2 T)) (lift F) (var 0)))).
  { pose proof (derivable_renaming_aligned Sigma checked _ eta_type Gamma (E ++ Gamma) [T] (Nat.add 2) eq_refl
      (typed_renaming_weaken Sigma Gamma E frame)) as Renamed.
    rewrite frame_shape in Renamed.
    change (derivable Sigma (j_tm (wk_ty 2 T :: E ++ Gamma)
      (ren (up_ren 1 (Nat.add 2)) eta) (ren_ty (up_ren 1 (Nat.add 2)) (eqT (wk_ty 1 T) F (var 0))))) in Renamed.
    rewrite ren_tm_as_sub, ren_ty_as_sub, (SourceSubstitution.sub_agree _ _ _ lift_lookup), (sub_ty_ext _ _ _ lift_lookup), subst_eqT, subst_wk_ty, shift_type in Renamed.
    exact Renamed. }
  assert (T' : derivable Sigma (j_ty (E ++ Gamma) (wk_ty 2 T)))
    by exact (Logic.proj2 (term_presupposition _ _ _ _ checked y')).
  assert (gap' : derivable Sigma (j_side (s_gap Eq g (wk_ty 2 T)))).
  { eapply derive; [apply r_side|constructor]. unfold wk_ty. apply rename_gap. now apply derivable_side_holds in gap. }
  assert (M : derivable Sigma (j_ty (E ++ Gamma) motive)).
  { unfold motive. apply naturality_type_formed; assumption. }
  assert (guard : derivable Sigma (j_side (s_cells motive)))
    by (eapply derive; [apply r_side|constructor]; discriminate).
  assert (at_point : derivable Sigma (j_tm Gamma (center g C u v F eta x) (motive[^ eq_point_data g T x]))).
  { unfold eq_point_data. rewrite motive_at. now apply center_typed. }
  unfold equality_normalization_naturality. rewrite <- motive_at.
  now apply equality_point_elimination_typed.
Qed.
End Eliminate.
