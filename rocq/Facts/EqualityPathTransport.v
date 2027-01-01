(* Equalities between transported paths in a typed ambient context. *)
From Stdlib Require Import List Lia.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CompleteSubstitution ContractionReflexivityTyping EqualityTelescopeFormation
  Presupposition SignatureContextSubstitution RenamingInduction RenamingSound RenamingSubstitution RenamingSyntax SourceSubstitution SubstitutionInduction SubstitutionJudgment TypedRenaming TermFormation.
From CaTTExp.Facts Require Import ConeSubstitution ContractionReflexivity ReflexivityTemplate ResultTypeFormation EqualityPointElimination NamedTermSubstitution StructureSourceSubstitution SubstitutionContractions.
Import ListNotations.

Local Lemma equality_point_transport_motive_formed Sigma Gamma left g A u C :
  definitions_ok Sigma ->
  derivable Sigma (j_ty Gamma A) ->
  derivable Sigma (j_tm Gamma u A) ->
  derivable Sigma (j_side (s_gap Eq g A)) ->
  derivable Sigma (j_ty (A :: Gamma) C) ->
  derivable Sigma (j_ty (eq_point_type left g A u :: A :: Gamma) (wk_ty 1 C)).
Proof.
  intros checked A_type u_type gap C_type.
  assert (contracted : telescope_contracts Sigma Gamma (ePt left g A u)
    [eq_point_type left g A u;A] (eq_point_data g A u)).
  { apply (telescope_contraction _ _ _
      (Contraction [j_ty Gamma A;j_tm Gamma u A;j_side (s_gap Eq g A)]
        [eq_point_type left g A u;A] (eq_point_data g A u) (fun T => j_side (s_cells T)))).
    - reflexivity.
    - repeat constructor; assumption. }
  destruct (equality_telescope_formation _ _ _ _ _ _ _ _ checked contracted) as [frame _].
  pose proof (derivable_renaming_aligned Sigma checked _ C_type
    (A :: Gamma) (eq_point_type left g A u :: A :: Gamma) [] (Nat.add 1) eq_refl
    (typed_renaming_weaken Sigma (A :: Gamma) [eq_point_type left g A u] frame)) as renamed.
  change (derivable Sigma (j_ty (eq_point_type left g A u :: A :: Gamma)
    (ren_ty (up_ren 0 (Nat.add 1)) C))) in renamed.
  rewrite (ren_ty_ext _ _ (shift_lookup 0 (Nat.add 1))) in renamed.
  change (derivable Sigma (j_ty (eq_point_type left g A u :: A :: Gamma) (wk_ty 1 C))) in renamed.
  exact renamed.
Qed.

Definition equality_point_transport_beta left g A u C base :=
  conb (ordinary_motive (ePt left g A u)) (wk_ty 1 C) base.

Theorem equality_point_transport_beta_typed Sigma Gamma left g A u C base :
  definitions_ok Sigma ->
  derivable Sigma (j_ty Gamma A) ->
  derivable Sigma (j_tm Gamma u A) ->
  derivable Sigma (j_side (s_gap Eq g A)) ->
  derivable Sigma (j_ty (A :: Gamma) C) ->
  derivable Sigma (j_side (s_cells (wk_ty 1 C))) ->
  derivable Sigma (j_tm Gamma base (C[^ [u]])) ->
  derivable Sigma (j_tm Gamma (equality_point_transport_beta left g A u C base)
    (eqT (C[^ [u]])
      (equality_point_transport left g A u u (refl (inverse_hom g A) u) C base) base)).
Proof.
  intros checked A_type u_type gap C_type condition base_type.
  pose proof (equality_point_transport_motive_formed Sigma Gamma left g A u C
    checked A_type u_type gap C_type) as motive_type.
  assert (at_point : (wk_ty 1 C)[^ eq_point_data g A u] = C[^ [u]]).
  { unfold eq_point_data. apply EqualityPointElimination.substitute_over_equality_point. }
  assert (base_at : derivable Sigma (j_tm Gamma base ((wk_ty 1 C)[^ eq_point_data g A u])))
    by now rewrite at_point.
  pose proof (equality_point_elimination_beta_typed Sigma Gamma left g A u (wk_ty 1 C) base
    A_type u_type gap motive_type condition base_at) as beta.
  rewrite at_point in beta.
  exact beta.
Qed.

(* Change the target of a path by transport with its starting point fixed. *)
Definition equality_path_rebase left g A u v w h k :=
  equality_point_transport left g A v w k (eq_point_type true g A u) h.

Lemma equality_point_type_formed Sigma Gamma left g A u :
  definitions_ok Sigma ->
  derivable Sigma (j_ty Gamma A) ->
  derivable Sigma (j_side (s_gap Eq g A)) ->
  derivable Sigma (j_tm Gamma u A) ->
  derivable Sigma (j_ty (A :: Gamma) (eq_point_type left g A u)).
Proof.
  intros checked A_type gap u_type.
  assert (frame : derivable Sigma (j_ctx (A :: Gamma))) by now apply reflexivity_context_extend.
  pose proof (weaken_typed_term_aligned _ _ [A] _ _ checked frame u_type) as first.
  pose proof (variable_derivable Sigma (A :: Gamma) 0 A frame eq_refl) as last.
  assert (base_type : derivable Sigma (j_ty (A :: Gamma) (wk_ty 1 A)))
    by exact (Logic.proj2 (term_presupposition _ _ _ _ checked last)).
  assert (base_gap : side_holds (s_gap Eq g (wk_ty 1 A))).
  { unfold wk_ty. apply rename_gap. now apply derivable_side_holds in gap. }
  destruct left; apply reflexivity_cell_formation; assumption.
Qed.

Theorem equality_path_rebase_typed Sigma Gamma (left : bool) g A u v w h k :
  definitions_ok Sigma ->
  derivable Sigma (j_ty Gamma A) ->
  derivable Sigma (j_side (s_gap Eq g A)) ->
  derivable Sigma (j_tm Gamma u A) ->
  derivable Sigma (j_tm Gamma v A) ->
  derivable Sigma (j_tm Gamma w A) ->
  derivable Sigma (j_tm Gamma h (cell Eq g A u v)) ->
  derivable Sigma (j_tm Gamma k (if left then cell Eq g A v w else cell Eq g A w v)) ->
  derivable Sigma (j_tm Gamma (equality_path_rebase left g A u v w h k) (cell Eq g A u w)).
Proof.
  intros checked A_type gap u_type v_type w_type h_type k_type.
  pose proof (equality_point_type_formed Sigma Gamma true g A u
    checked A_type gap u_type) as family.
  assert (cells : derivable Sigma (j_side (s_cells (wk_ty 1 (eq_point_type true g A u))))).
  { eapply derive; [apply r_side|constructor]. discriminate. }
  assert (seed : derivable Sigma (j_tm Gamma h ((eq_point_type true g A u)[^ [v]]))).
  { now rewrite EqualityPointElimination.point_argument_type. }
  pose proof (equality_point_transport_typed Sigma Gamma left g A v w k (eq_point_type true g A u) h
    checked A_type v_type gap family cells seed w_type k_type) as result.
  unfold equality_path_rebase. now rewrite EqualityPointElimination.point_argument_type in result.
Qed.


Lemma equality_point_transport_substitution rho left g A u v h C base :
  sub rho (equality_point_transport left g A u v h C base) =
  equality_point_transport left g (sub_ty rho A) (sub rho u) (sub rho v)
    (sub rho h) (sub_ty (up_sub 1 rho) C) (sub rho base).
Proof.
  unfold equality_point_transport.
  rewrite SubstitutionContractions.substitute_con_syntax.
  change (con (ordinary_motive (ePt left g (sub_ty rho A) (sub rho u)))
    (sub_ty (up_sub 2 rho) (wk_ty 1 C)) (sub rho base) [sub rho h; sub rho v] =
    con (ordinary_motive (ePt left g (sub_ty rho A) (sub rho u)))
      (wk_ty 1 (sub_ty (up_sub 1 rho) C)) (sub rho base) [sub rho h; sub rho v]).
  rewrite (sub_ty_ext (wk_ty 1 C) (up_sub 2 rho) (up_sub 1 (up_sub 1 rho)))
    by (intro n; symmetry; apply up_sub_nested).
  now rewrite subst_wk_ty.
Qed.

Lemma eq_point_type_substitution rho left g A u :
  sub_ty (up_sub 1 rho) (eq_point_type left g A u) =
  eq_point_type left g (sub_ty rho A) (sub rho u).
Proof.
  destruct left.
  - change ((cell Eq g (sub_ty (up_sub 1 rho) (wk_ty 1 A))
      (sub (up_sub 1 rho) (wk 1 u)) (var 0)) = (eq_point_type true g (sub_ty rho A) (sub rho u))).
    now rewrite subst_wk_ty, sub_wk_ambient.
  - change ((cell Eq g (sub_ty (up_sub 1 rho) (wk_ty 1 A))
      (var 0) (sub (up_sub 1 rho) (wk 1 u))) = (eq_point_type false g (sub_ty rho A) (sub rho u))).
    now rewrite subst_wk_ty, sub_wk_ambient.
Qed.

Lemma equality_path_rebase_substitution rho left g A u v w h k :
  sub rho (equality_path_rebase left g A u v w h k) =
  equality_path_rebase left g (sub_ty rho A) (sub rho u) (sub rho v) (sub rho w) (sub rho h) (sub rho k).
Proof.
  unfold equality_path_rebase.
  now rewrite equality_point_transport_substitution, eq_point_type_substitution.
Qed.

Section SamePath.
Context (g : nat) (A : ty) (u : tm).
Local Definition loop := cell Eq g A u u.
Local Definition identity_path := refl (inverse_hom g A) u.
Local Definition rebased_motive :=
  eqT (wk_ty 2 loop)
    (equality_path_rebase false g (wk_ty 2 A) (wk 2 u) (var 1) (wk 2 u) (var 0) (var 0))
    (wk 2 identity_path).
Local Definition same_path_beta :=
  equality_point_transport_beta false g A u (eq_point_type true g A u) identity_path.

Definition equality_path_rebase_same v h :=
  con (ordinary_motive (ePt true g A u)) rebased_motive same_path_beta [h;v].

Theorem equality_path_rebase_same_typed Sigma Gamma v h :
  definitions_ok Sigma ->
  derivable Sigma (j_ty Gamma A) ->
  derivable Sigma (j_side (s_gap Eq g A)) ->
  derivable Sigma (j_tm Gamma u A) ->
  derivable Sigma (j_tm Gamma v A) ->
  derivable Sigma (j_tm Gamma h (cell Eq g A u v)) ->
  derivable Sigma (j_tm Gamma (equality_path_rebase_same v h)
    (eqT loop (equality_path_rebase false g A u v u h h) identity_path)).
Proof.
  intros checked A_type gap u_type v_type h_type.
  assert (source_loop : derivable Sigma (j_ty Gamma loop)).
  { apply reflexivity_cell_formation; try assumption. now apply derivable_side_holds in gap. }
  assert (identity_type : derivable Sigma (j_tm Gamma identity_path loop)).
  { now apply (refl_at_typed Sigma Gamma g A u u). }
  set (P := eq_point_type true g A u).
  pose proof (equality_point_argument_action Sigma Gamma true g A u v h
    checked A_type u_type gap v_type h_type) as [frame _].
  change (derivable Sigma (j_ctx (P :: A :: Gamma))) in frame.
  pose proof (weaken_typed_term_aligned _ _ [P;A] _ _ checked frame u_type) as u'.
  pose proof (weaken_typed_term_aligned _ _ [P;A] _ _ checked frame identity_type) as id'.
  pose proof (variable_derivable Sigma (P :: A :: Gamma) 1 A frame eq_refl) as v'.
  pose proof (variable_derivable Sigma (P :: A :: Gamma) 0 P frame eq_refl) as h'.
  unfold P, eq_point_type in h'.
  change (derivable Sigma (j_tm (P :: A :: Gamma) (var 0)
    (cell Eq g (wk_ty 1 (wk_ty 1 A)) (wk 1 (wk 1 u)) (var 1)))) in h'.
  rewrite wk_ty_plus, wk_add in h'.
  assert (A' : derivable Sigma (j_ty (P :: A :: Gamma) (wk_ty 2 A)))
    by exact (Logic.proj2 (term_presupposition _ _ _ _ checked v')).
  assert (gap' : derivable Sigma (j_side (s_gap Eq g (wk_ty 2 A)))).
  { eapply derive; [apply r_side|constructor].
    unfold wk_ty. apply rename_gap. now apply derivable_side_holds in gap. }
  pose proof (equality_path_rebase_typed Sigma (P :: A :: Gamma) false g (wk_ty 2 A)
    (wk 2 u) (var 1) (wk 2 u) (var 0) (var 0) checked A' gap' u' v' u' h' h') as rebased.
  assert (motive : derivable Sigma (j_ty (P :: A :: Gamma) rebased_motive)).
  { unfold rebased_motive.
    apply equality_type_formation_at_last_gap; [|exact rebased|exact id'].
    exact (Logic.proj2 (term_presupposition _ _ _ _ checked id')). }
  assert (at_arguments : forall v' h', rebased_motive[^ [h';v']] =
    eqT loop (equality_path_rebase false g A u v' u h' h') identity_path).
  { intros target arrow. unfold rebased_motive.
    rewrite subst_eqT, equality_path_rebase_substitution.
    assert (drop : forall T, (wk_ty 2 T)[^ [arrow;target]] = T).
    { intro T. unfold wk_ty. rewrite ren_ty_as_sub.
      rewrite (sub_ty_comp T _ _ var).
      - now apply sub_ty_identity.
      - intro i. change (at_ [arrow;target] (2+i) = var i).
        unfold at_. rewrite nth_overflow by (cbn [length]; lia). f_equal. cbn [length]. lia. }
    now rewrite !drop, !(SourceSubstitution.subst_args_cancel_wk [arrow;target]). }
  pose proof (equality_point_type_formed Sigma Gamma true g A u
    checked A_type gap u_type) as family.
  assert (base_type : derivable Sigma (j_tm Gamma same_path_beta (rebased_motive[^ eq_point_data g A u]))).
  { unfold eq_point_data. rewrite at_arguments.
    assert (cells : derivable Sigma (j_side (s_cells (wk_ty 1 (eq_point_type true g A u))))).
    { eapply derive; [apply r_side|constructor]. discriminate. }
    assert (identity_at : derivable Sigma (j_tm Gamma identity_path ((eq_point_type true g A u)[^ [u]]))).
    { now rewrite EqualityPointElimination.point_argument_type. }
    pose proof (equality_point_transport_beta_typed Sigma Gamma false g A u (eq_point_type true g A u)
      identity_path checked A_type u_type gap family cells identity_at) as typed_beta.
    now rewrite EqualityPointElimination.point_argument_type in typed_beta. }
  rewrite <- at_arguments. unfold equality_path_rebase_same.
  apply equality_point_elimination_typed; try assumption.
  eapply derive; [apply r_side|constructor]. discriminate.
Qed.
End SamePath.

Lemma formed_higher_equality_type Sigma Gamma g A u v h k :
  derivable Sigma (j_ty Gamma (cell Eq g A u v)) ->
  eqT (cell Eq g A u v) h k = cell Eq g (cell Eq g A u v) h k.
Proof.
  intro formed.
  assert (positive : faces (view (cell Eq g A u v)) <> []).
  { cbn [view faces]. destruct (faces (view A)); discriminate. }
  assert (same : last_gap (view (cell Eq g A u v)) = view (cell Eq g A u v)).
  { unfold last_gap. destruct (faces (view (cell Eq g A u v))); [contradiction|reflexivity]. }
  unfold eqT. rewrite same.
  change (cell Eq g (ty_of (with_face (set_gap g (view A)) Eq u v)) h k =
    cell Eq g (cell Eq g A u v) h k).
  rewrite reflexivity_type_add_face, (reflexivity_view_at_formed _ _ _ _ _ _ _ formed).
  reflexivity.
Qed.

Lemma formed_higher_reflexivity_typed Sigma Gamma g A u v h :
  derivable Sigma (j_ty Gamma (cell Eq g A u v)) ->
  derivable Sigma (j_tm Gamma h (cell Eq g A u v)) ->
  derivable Sigma (j_tm Gamma (reflT (cell Eq g A u v) h)
    (eqT (cell Eq g A u v) h h)).
Proof.
  intros formed h_type.
  pose proof (equality_type_formation_at_last_gap _ _ _ _ _ formed h_type h_type) as loop.
  rewrite (formed_higher_equality_type Sigma Gamma g A u v h h formed) in loop |- *.
  assert (same : reflT (cell Eq g A u v) h = refl_at g (cell Eq g A u v) h).
  { unfold reflT, refl_at, last_gap. destruct (faces (view (cell Eq g A u v))) eqn:shape.
    - cbn [view faces] in shape. destruct (faces (view A)); discriminate.
    - reflexivity. }
  rewrite same.
  exact (refl_at_typed Sigma Gamma g (cell Eq g A u v) h h loop).
Qed.
