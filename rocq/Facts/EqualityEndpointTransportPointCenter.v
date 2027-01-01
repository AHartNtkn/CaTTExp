(* Normalize two-boundary transport using the two point equalities to identity. *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ConeSubstitution ContractionReflexivity ContractionReflexivityTyping
  EqualityBoundaryLoopContext EqualityEndpointTransport EqualityEndpointTransportActions EqualityIndependentPoints EqualityPathTransport
  EqualityPointElimination EqualityTelescopeFormation NamedTermSubstitution Presupposition RenamingInduction RenamingSound
  RenamingSyntax RenamingSubstitution ResultTypeFormation SourceSubstitution TypedRenaming.
Import ListNotations.

Section Center.
Context (g : nat) (A : ty) (x y s : tm).
Local Definition span := cell Eq g A x y.
Local Definition lx := cell Eq g A x x.
Local Definition ly := cell Eq g A y y.
Local Definition ix := refl (inverse_hom g A) x.
Local Definition iy := refl (inverse_hom g A) y.
Local Definition F := boundary_loop_context g A x y.
Local Definition move l r := equality_endpoint_transport g A x y x y s l r.
Local Definition M :=
  eqT (cell Eq g (wk_ty 4 A) (wk 4 x) (wk 4 y))
    (equality_endpoint_transport g (wk_ty 4 A) (wk 4 x) (wk 4 y) (wk 4 x) (wk 4 y)
      (wk 4 s) (var 3) (var 1)) (wk 4 s).
Local Definition beta := equality_endpoint_transport_beta g A x y s.

Definition equality_endpoint_transport_point_center l r bl br :=
  equality_independent_points false false g g lx ly ix iy M beta l bl r br.

Local Lemma move_motive_at l r bl br : M[^ [br;r;bl;l]] = eqT span (move l r) s.
Proof.
  unfold M,span,move.
  assert (drop_A : (wk_ty 4 A)[^ [br;r;bl;l]] = A).
  { unfold wk_ty. rewrite ren_ty_as_sub. transitivity (sub_ty var A).
    - apply sub_ty_comp. intro i. exact (SourceSubstitution.subst_args_cancel_wk [br;r;bl;l] (var i)).
    - apply sub_ty_identity. intro i. reflexivity. }
  assert (drop_tm : forall t, (wk 4 t)[! [br;r;bl;l]] = t)
    by (intro t; exact (SourceSubstitution.subst_args_cancel_wk [br;r;bl;l] t)).
  assert (cell_action : forall C u v, sub_ty (at_ [br;r;bl;l]) (cell Eq g C u v) =
    cell Eq g (sub_ty (at_ [br;r;bl;l]) C) (sub (at_ [br;r;bl;l]) u) (sub (at_ [br;r;bl;l]) v)) by reflexivity.
  now rewrite subst_eqT,cell_action,equality_endpoint_transport_substitution,drop_A,!drop_tm.
Qed.

Theorem equality_endpoint_transport_point_center_typed Sigma Gamma l r bl br :
  definitions_ok Sigma ->
  derivable Sigma (j_ty Gamma A) ->
  derivable Sigma (j_side (s_gap Eq g A)) ->
  derivable Sigma (j_tm Gamma x A) ->
  derivable Sigma (j_tm Gamma y A) ->
  derivable Sigma (j_tm Gamma s span) ->
  derivable Sigma (j_tm Gamma l lx) ->
  derivable Sigma (j_tm Gamma r ly) ->
  derivable Sigma (j_tm Gamma bl (eqT lx l ix)) ->
  derivable Sigma (j_tm Gamma br (eqT ly r iy)) ->
  derivable Sigma (j_tm Gamma (equality_endpoint_transport_point_center l r bl br) (eqT span (move l r) s)).
Proof.
  intros checked A_type gap x_type y_type s_type l_type r_type bl_type br_type.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked l_type)) as lx_type.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked r_type)) as ly_type.
  assert (gap_l : derivable Sigma (j_side (s_gap Eq g lx)))
    by (eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]).
  assert (gap_r : derivable Sigma (j_side (s_gap Eq g ly)))
    by (eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]).
  pose proof (refl_at_typed Sigma Gamma g A x x lx_type) as ix_type.
  pose proof (refl_at_typed Sigma Gamma g A y y ly_type) as iy_type.
  pose proof (boundary_loop_context_typed g A x y Sigma Gamma checked A_type gap x_type y_type) as frame.
  destruct (boundary_loop_context_arguments g A x y Sigma Gamma checked frame x_type y_type)
    as [x' [y' [l' [r' _]]]].
  pose proof (weaken_typed_term_aligned _ _ F _ _ checked frame s_type) as s'.
  change (derivable Sigma (j_tm (F ++ Gamma) (wk 4 s) (cell Eq g (wk_ty 4 A) (wk 4 x) (wk 4 y)))) in s'.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked x')) as A'.
  assert (gap' : derivable Sigma (j_side (s_gap Eq g (wk_ty 4 A)))).
  { eapply derive; [apply r_side|constructor]. unfold wk_ty. apply rename_gap. now apply derivable_side_holds in gap. }
  pose proof (equality_endpoint_transport_typed Sigma (F ++ Gamma) g (wk_ty 4 A) (wk 4 x) (wk 4 y)
    (wk 4 x) (wk 4 y) (wk 4 s) (var 3) (var 1) checked A' gap' x' y' x' y' s' l' r') as result.
  assert (M_type : derivable Sigma (j_ty (F ++ Gamma) M)).
  { unfold M. apply equality_type_formation_at_last_gap; [|exact result|exact s'].
    exact (Logic.proj2 (term_presupposition _ _ _ _ checked result)). }
  assert (raw_beta : derivable Sigma (j_tm Gamma beta (independent_center_type g g lx ly ix iy M))).
  { rewrite independent_center_type_arguments. unfold eq_point_data. cbn [List.app].
    rewrite move_motive_at.
    exact (equality_endpoint_transport_beta_typed g A x y s Sigma Gamma checked A_type gap x_type y_type s_type). }
  rewrite (formed_higher_equality_type Sigma Gamma g A x x _ _ lx_type) in bl_type.
  rewrite (formed_higher_equality_type Sigma Gamma g A y y _ _ ly_type) in br_type.
  pose proof (equality_independent_points_typed false false g g lx ly ix iy M beta Sigma Gamma l bl r br
    checked lx_type ly_type ix_type iy_type gap_l gap_r l_type r_type bl_type br_type M_type
    ltac:(discriminate) raw_beta) as actual.
  now rewrite move_motive_at in actual.
Qed.
Definition equality_endpoint_transport_point_center_beta :=
  independent_beta_chain false false g g lx ly ix iy M beta g.

Theorem equality_endpoint_transport_point_center_beta_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_ty Gamma A) ->
  derivable Sigma (j_side (s_gap Eq g A)) ->
  derivable Sigma (j_tm Gamma x A) ->
  derivable Sigma (j_tm Gamma y A) ->
  derivable Sigma (j_tm Gamma s span) ->
  derivable Sigma (j_tm Gamma equality_endpoint_transport_point_center_beta
    (eqT (eqT span (move ix iy) s)
      (equality_endpoint_transport_point_center ix iy (refl (inverse_hom g lx) ix) (refl (inverse_hom g ly) iy)) beta)).
Proof.
  intros checked A_type gap x_type y_type s_type.
  assert (lx_type : derivable Sigma (j_ty Gamma lx)).
  { apply reflexivity_cell_formation; try assumption. now apply derivable_side_holds in gap. }
  assert (ly_type : derivable Sigma (j_ty Gamma ly)).
  { apply reflexivity_cell_formation; try assumption. now apply derivable_side_holds in gap. }
  pose proof (refl_at_typed Sigma Gamma g A x x lx_type) as ix_type.
  pose proof (refl_at_typed Sigma Gamma g A y y ly_type) as iy_type.
  assert (bl_type : derivable Sigma (j_tm Gamma (refl (inverse_hom g lx) ix) (eqT lx ix ix))).
  { rewrite (formed_higher_equality_type Sigma Gamma g A x x _ _ lx_type).
    apply (refl_at_typed Sigma Gamma g lx ix ix). apply reflexivity_cell_formation; try assumption.
    split; [discriminate|reflexivity]. }
  assert (br_type : derivable Sigma (j_tm Gamma (refl (inverse_hom g ly) iy) (eqT ly iy iy))).
  { rewrite (formed_higher_equality_type Sigma Gamma g A y y _ _ ly_type).
    apply (refl_at_typed Sigma Gamma g ly iy iy). apply reflexivity_cell_formation; try assumption.
    split; [discriminate|reflexivity]. }
  pose proof (equality_endpoint_transport_point_center_typed Sigma Gamma ix iy (refl (inverse_hom g lx) ix) (refl (inverse_hom g ly) iy)
    checked A_type gap x_type y_type s_type ix_type iy_type bl_type br_type) as app.
  assert (inst : independent_center_type g g lx ly ix iy M = eqT span (move ix iy) s).
  { rewrite independent_center_type_arguments. unfold eq_point_data. cbn [List.app]. apply move_motive_at. }
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked s_type)) as span_type.
  assert (shape : eqT span (move ix iy) s = cell Eq g span (move ix iy) s).
  { exact (formed_higher_equality_type Sigma Gamma g A x y _ _ span_type). }
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked app)) as result_type.
  rewrite shape in result_type.
  unfold equality_endpoint_transport_point_center in app |- *.
  rewrite <- inst in app |- *.
  unfold equality_endpoint_transport_point_center_beta.
  eapply independent_beta_chain_typed; try eassumption.
  - rewrite inst,shape. eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity].
  - rewrite inst,shape. intros. eapply formed_higher_equality_type. exact result_type.
Qed.
End Center.

Lemma equality_endpoint_transport_point_center_substitution rho g A x y s l r bl br :
  sub rho (equality_endpoint_transport_point_center g A x y s l r bl br) =
  equality_endpoint_transport_point_center g (sub_ty rho A) (sub rho x) (sub rho y) (sub rho s)
    (sub rho l) (sub rho r) (sub rho bl) (sub rho br).
Proof.
  unfold equality_endpoint_transport_point_center.
  rewrite equality_independent_points_substitution.
  unfold lx,ly,ix,iy,M,beta.
  assert (cell_action : forall f C u v, sub_ty f (cell Eq g C u v) =
    cell Eq g (sub_ty f C) (sub f u) (sub f v)) by reflexivity.
  rewrite !cell_action, !ConeSubstitution.refl_hom_substitution, !subst_inverse_hom, subst_eqT,
    equality_endpoint_transport_substitution, !cell_action.
  assert (drop_A : sub_ty (up_sub 2 (up_sub 2 rho)) (wk_ty 4 A) = wk_ty 4 (sub_ty rho A)).
  { replace (wk_ty 4 A) with (wk_ty 2 (wk_ty 2 A)) by exact (wk_ty_plus 2 2 A).
    rewrite !subst_wk_ty. exact (wk_ty_plus 2 2 (sub_ty rho A)). }
  assert (drop_tm : forall t, sub (up_sub 2 (up_sub 2 rho)) (wk 4 t) = wk 4 (sub rho t)).
  { intro t. replace (wk 4 t) with (wk 2 (wk 2 t)) by exact (wk_add 2 2 t).
    rewrite !sub_wk_ambient. exact (wk_add 2 2 (sub rho t)). }
  now rewrite drop_A,!drop_tm, EqualityEndpointTransportActions.equality_endpoint_transport_beta_substitution.
Qed.
