(* Transport back from the difference of two paths with a fixed target. *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ConeSubstitution ContractionReflexivity ContractionReflexivityTyping EqualityPathTransport
  EqualityPointElimination EqualityTelescopeFormation Presupposition RenamingInduction RenamingSound RenamingSyntax
  ResultTypeFormation SourceSubstitution TermFormation TypedRenaming.
Import ListNotations.

Definition target_transport g A u v w path s :=
  equality_point_transport false g A v u path (eq_point_type false g A w) s.

Lemma target_transport_typed Sigma Gamma g A u v w path s :
  definitions_ok Sigma ->
  derivable Sigma (j_ty Gamma A) ->
  derivable Sigma (j_side (s_gap Eq g A)) ->
  derivable Sigma (j_tm Gamma u A) ->
  derivable Sigma (j_tm Gamma v A) ->
  derivable Sigma (j_tm Gamma w A) ->
  derivable Sigma (j_tm Gamma path (cell Eq g A u v)) ->
  derivable Sigma (j_tm Gamma s (cell Eq g A v w)) ->
  derivable Sigma (j_tm Gamma (target_transport g A u v w path s) (cell Eq g A u w)).
Proof.
  intros checked A_type gap u_type v_type w_type path_type s_type.
  set (M := eq_point_type false g A w).
  assert (M_type : derivable Sigma (j_ty (A :: Gamma) M))
    by exact (equality_point_type_formed _ _ false g A w checked A_type gap w_type).
  assert (guard : derivable Sigma (j_side (s_cells (wk_ty 1 M))))
    by (eapply derive; [apply r_side|constructor]; discriminate).
  assert (s_at : derivable Sigma (j_tm Gamma s (M[^ [v]])))
    by (unfold M; now rewrite EqualityPointElimination.point_argument_type).
  pose proof (equality_point_transport_typed Sigma Gamma false g A v u path M s
    checked A_type v_type gap M_type guard s_at u_type path_type) as result.
  unfold M in result.
  now rewrite EqualityPointElimination.point_argument_type in result.
Qed.

Lemma target_transport_substitution rho g A u v w path s :
  sub rho (target_transport g A u v w path s) =
  target_transport g (sub_ty rho A) (sub rho u) (sub rho v) (sub rho w) (sub rho path) (sub rho s).
Proof.
  unfold target_transport.
  now rewrite equality_point_transport_substitution, eq_point_type_substitution.
Qed.

Definition difference_readback g A u v w r s :=
  target_transport g A u v w (equality_path_rebase false g A u w v r s) s.

Lemma difference_readback_typed Sigma Gamma g A u v w r s :
  definitions_ok Sigma ->
  derivable Sigma (j_ty Gamma A) ->
  derivable Sigma (j_side (s_gap Eq g A)) ->
  derivable Sigma (j_tm Gamma u A) ->
  derivable Sigma (j_tm Gamma v A) ->
  derivable Sigma (j_tm Gamma w A) ->
  derivable Sigma (j_tm Gamma r (cell Eq g A u w)) ->
  derivable Sigma (j_tm Gamma s (cell Eq g A v w)) ->
  derivable Sigma (j_tm Gamma (difference_readback g A u v w r s) (cell Eq g A u w)).
Proof.
  intros checked A_type gap u_type v_type w_type r_type s_type.
  unfold difference_readback.
  apply target_transport_typed; try assumption.
  now apply equality_path_rebase_typed.
Qed.

Lemma difference_readback_substitution rho g A u v w r s :
  sub rho (difference_readback g A u v w r s) =
  difference_readback g (sub_ty rho A) (sub rho u) (sub rho v) (sub rho w) (sub rho r) (sub rho s).
Proof.
  unfold difference_readback.
  now rewrite target_transport_substitution, equality_path_rebase_substitution.
Qed.

Section AtReflexivity.
Context (g : nat) (A : ty) (w : tm).
Local Definition loop := cell Eq g A w w.
Local Definition id := refl (inverse_hom g A) w.
Local Definition delta := equality_path_rebase false g A w w w id id.
Local Definition delta_beta := equality_path_rebase_same g A w w id.
Local Definition step := target_transport g A w w w.
Local Definition body := eqT (wk_ty 1 loop)
  (target_transport g (wk_ty 1 A) (wk 1 w) (wk 1 w) (wk 1 w) (var 0) (wk 1 id)) (wk 1 id).
Local Definition seed_beta :=
  equality_point_transport_beta false g A w (eq_point_type false g A w) id.

Definition difference_readback_reflexivity :=
  equality_point_transport false g loop id delta delta_beta body seed_beta.

Local Lemma body_at t :
  body[^ [t]] = eqT loop (step t id) id.
Proof.
  unfold body, step.
  rewrite subst_eqT, target_transport_substitution.
  rewrite !EqualityPointElimination.substitute_at_one_weakening.
  now rewrite !(SourceSubstitution.subst_args_cancel_wk [t]).
Qed.

Theorem difference_readback_reflexivity_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_ty Gamma A) ->
  derivable Sigma (j_side (s_gap Eq g A)) ->
  derivable Sigma (j_tm Gamma w A) ->
  derivable Sigma (j_tm Gamma difference_readback_reflexivity
    (eqT loop (difference_readback g A w w w id id) id)).
Proof.
  intros checked A_type gap w_type.
  assert (loop_type : derivable Sigma (j_ty Gamma loop)).
  { unfold loop. apply reflexivity_cell_formation; try assumption. now apply derivable_side_holds in gap. }
  assert (id_type : derivable Sigma (j_tm Gamma id loop)) by now apply (refl_at_typed Sigma Gamma g A w w).
  assert (loop_gap : derivable Sigma (j_side (s_gap Eq g loop)))
    by (eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]).
  pose proof (equality_path_rebase_typed Sigma Gamma false g A w w w id id
    checked A_type gap w_type w_type w_type id_type id_type) as delta_type.
  pose proof (equality_path_rebase_same_typed g A w Sigma Gamma w id
    checked A_type gap w_type w_type id_type) as delta_beta_type.
  rewrite (formed_higher_equality_type _ _ _ _ _ _ _ _ loop_type) in delta_beta_type.
  set (M := eq_point_type false g A w).
  assert (M_type : derivable Sigma (j_ty (A :: Gamma) M))
    by exact (equality_point_type_formed _ _ false g A w checked A_type gap w_type).
  assert (M_cells : derivable Sigma (j_side (s_cells (wk_ty 1 M))))
    by (eapply derive; [apply r_side|constructor]; discriminate).
  assert (id_at : derivable Sigma (j_tm Gamma id (M[^ [w]])))
    by (unfold M; now rewrite EqualityPointElimination.point_argument_type).
  pose proof (equality_point_transport_beta_typed Sigma Gamma false g A w M id
    checked A_type w_type gap M_type M_cells id_at) as base.
  unfold M in base.
  rewrite EqualityPointElimination.point_argument_type in base.
  assert (base_at : derivable Sigma (j_tm Gamma seed_beta (body[^ [id]]))).
  { rewrite body_at. exact base. }
  assert (frame : derivable Sigma (j_ctx (loop :: Gamma))) by now apply reflexivity_context_extend.
  pose proof (weaken_typed_term_aligned _ _ [loop] _ _ checked frame w_type) as w'.
  pose proof (weaken_typed_term_aligned _ _ [loop] _ _ checked frame id_type) as id'.
  pose proof (variable_derivable Sigma (loop :: Gamma) 0 loop frame eq_refl) as path'.
  assert (A' : derivable Sigma (j_ty (loop :: Gamma) (wk_ty 1 A)))
    by exact (Logic.proj2 (term_presupposition _ _ _ _ checked w')).
  assert (gap' : derivable Sigma (j_side (s_gap Eq g (wk_ty 1 A)))).
  { eapply derive; [apply r_side|constructor]. unfold wk_ty. apply rename_gap. now apply derivable_side_holds in gap. }
  pose proof (target_transport_typed Sigma (loop :: Gamma) g (wk_ty 1 A) (wk 1 w) (wk 1 w) (wk 1 w)
    (var 0) (wk 1 id) checked A' gap' w' w' w' path' id') as output.
  assert (body_type : derivable Sigma (j_ty (loop :: Gamma) body)).
  { unfold body. apply equality_type_formation_at_last_gap; [|exact output|exact id'].
    exact (Logic.proj2 (term_presupposition _ _ _ _ checked id')). }
  assert (body_cells : derivable Sigma (j_side (s_cells (wk_ty 1 body))))
    by (eapply derive; [apply r_side|constructor]; discriminate).
  pose proof (equality_point_transport_typed Sigma Gamma false g loop id delta delta_beta body seed_beta
    checked loop_type id_type loop_gap body_type body_cells base_at delta_type delta_beta_type) as result.
  rewrite body_at in result. exact result.
Qed.
End AtReflexivity.

Section OneLeg.
Context (move_first : bool) (g : nat) (A : ty) (w fixed fixed_path : tm).
Local Definition axis := eq_point_type false g A w.
Local Definition A' := wk_ty 2 A.
Local Definition u' := if move_first then var 1 else wk 2 fixed.
Local Definition v' := if move_first then wk 2 fixed else var 1.
Local Definition w' := wk 2 w.
Local Definition r' := if move_first then var 0 else wk 2 fixed_path.
Local Definition s' := if move_first then wk 2 fixed_path else var 0.

Local Definition readback_motive :=
  eqT (cell Eq g A' u' w') (difference_readback g A' u' v' w' r' s') r'.

Local Definition readback_goal y path :=
  let u := if move_first then y else fixed in
  let v := if move_first then fixed else y in
  let r := if move_first then path else fixed_path in
  let s := if move_first then fixed_path else path in
  eqT (cell Eq g A u w) (difference_readback g A u v w r s) r.

Local Lemma readback_motive_at y path :
  readback_motive[^ [path;y]] = readback_goal y path.
Proof.
  assert (drop_ty : (wk_ty 2 A)[^ [path;y]] = A).
  { unfold wk_ty. rewrite ren_ty_as_sub, (sub_ty_comp A _ _ var).
    - apply sub_ty_identity. intro i. reflexivity.
    - intros [|i]; reflexivity. }
  assert (cell_action : forall U l r,
    sub_ty (at_ [path;y]) (cell Eq g U l r) =
    cell Eq g (sub_ty (at_ [path;y]) U) (sub (at_ [path;y]) l) (sub (at_ [path;y]) r)).
  { intros. reflexivity. }
  unfold readback_motive, readback_goal, A', u', v', w', r', s'.
  rewrite subst_eqT, difference_readback_substitution, cell_action, drop_ty.
  destruct move_first; now rewrite !(SourceSubstitution.subst_args_cancel_wk [path;y]).
Qed.

Local Definition readback_eliminate y path base :=
  con (ordinary_motive (ePt false g A w)) readback_motive base [path;y].

Local Lemma readback_eliminate_typed Sigma Gamma y path base :
  definitions_ok Sigma ->
  derivable Sigma (j_ty Gamma A) ->
  derivable Sigma (j_side (s_gap Eq g A)) ->
  derivable Sigma (j_tm Gamma w A) ->
  derivable Sigma (j_tm Gamma fixed A) ->
  derivable Sigma (j_tm Gamma fixed_path (cell Eq g A fixed w)) ->
  derivable Sigma (j_tm Gamma y A) ->
  derivable Sigma (j_tm Gamma path (cell Eq g A y w)) ->
  derivable Sigma (j_tm Gamma base (readback_goal w (refl (inverse_hom g A) w))) ->
  derivable Sigma (j_tm Gamma (readback_eliminate y path base) (readback_goal y path)).
Proof.
  intros checked A_type gap w_type fixed_type fixed_path_type y_type path_type base_type.
  pose proof (equality_point_argument_action Sigma Gamma false g A w y path
    checked A_type w_type gap y_type path_type) as [frame _].
  fold axis in frame.
  pose proof (weaken_typed_term_aligned _ _ [axis;A] _ _ checked frame w_type) as w_shift.
  pose proof (weaken_typed_term_aligned _ _ [axis;A] _ _ checked frame fixed_type) as fixed_shift.
  pose proof (weaken_typed_term_aligned _ _ [axis;A] _ _ checked frame fixed_path_type) as fixed_path_shift.
  pose proof (variable_derivable Sigma (axis :: A :: Gamma) 1 A frame eq_refl) as local_y.
  pose proof (variable_derivable Sigma (axis :: A :: Gamma) 0 axis frame eq_refl) as local_path.
  change (derivable Sigma (j_tm (axis :: A :: Gamma) (var 0)
    (cell Eq g (wk_ty 1 (wk_ty 1 A)) (var 1) (wk 1 (wk 1 w))))) in local_path.
  rewrite wk_ty_plus, wk_add in local_path.
  assert (A_shift : derivable Sigma (j_ty (axis :: A :: Gamma) A'))
    by exact (Logic.proj2 (term_presupposition _ _ _ _ checked local_y)).
  assert (gap_shift : derivable Sigma (j_side (s_gap Eq g A'))).
  { eapply derive; [apply r_side|constructor]. unfold A',wk_ty. apply rename_gap.
    now apply derivable_side_holds in gap. }
  assert (u_type : derivable Sigma (j_tm (axis :: A :: Gamma) u' A'))
    by (unfold u'; destruct move_first; assumption).
  assert (v_type : derivable Sigma (j_tm (axis :: A :: Gamma) v' A'))
    by (unfold v'; destruct move_first; assumption).
  assert (r_type : derivable Sigma (j_tm (axis :: A :: Gamma) r' (cell Eq g A' u' w')))
    by (unfold r',u'; destruct move_first; assumption).
  assert (s_type : derivable Sigma (j_tm (axis :: A :: Gamma) s' (cell Eq g A' v' w')))
    by (unfold s',v'; destruct move_first; assumption).
  pose proof (difference_readback_typed Sigma (axis :: A :: Gamma) g A' u' v' w' r' s'
    checked A_shift gap_shift u_type v_type w_shift r_type s_type) as reopened.
  assert (motive : derivable Sigma (j_ty (axis :: A :: Gamma) readback_motive)).
  { unfold readback_motive. apply equality_type_formation_at_last_gap; [|exact reopened|exact r_type].
    exact (Logic.proj2 (term_presupposition _ _ _ _ checked r_type)). }
  assert (guard : derivable Sigma (j_side (s_cells readback_motive)))
    by (eapply derive; [apply r_side|constructor]; discriminate).
  assert (base_at : derivable Sigma (j_tm Gamma base (readback_motive[^ eq_point_data g A w]))).
  { unfold eq_point_data. now rewrite readback_motive_at. }
  unfold readback_eliminate. rewrite <- readback_motive_at.
  now apply equality_point_elimination_typed.
Qed.
End OneLeg.

Definition equality_difference_readback g A u v w r s :=
  let id := refl (inverse_hom g A) w in
  let reflexive := difference_readback_reflexivity g A w in
  let left := readback_eliminate true g A w w id u r reflexive in
  readback_eliminate false g A w u r v s left.

Theorem equality_difference_readback_typed Sigma Gamma g A u v w r s :
  definitions_ok Sigma ->
  derivable Sigma (j_ty Gamma A) ->
  derivable Sigma (j_side (s_gap Eq g A)) ->
  derivable Sigma (j_tm Gamma u A) ->
  derivable Sigma (j_tm Gamma v A) ->
  derivable Sigma (j_tm Gamma w A) ->
  derivable Sigma (j_tm Gamma r (cell Eq g A u w)) ->
  derivable Sigma (j_tm Gamma s (cell Eq g A v w)) ->
  derivable Sigma (j_tm Gamma (equality_difference_readback g A u v w r s)
    (eqT (cell Eq g A u w) (difference_readback g A u v w r s) r)).
Proof.
  intros checked A_type gap u_type v_type w_type r_type s_type.
  set (id := refl (inverse_hom g A) w).
  assert (loop_type : derivable Sigma (j_ty Gamma (cell Eq g A w w))).
  { apply reflexivity_cell_formation; try assumption. now apply derivable_side_holds in gap. }
  assert (id_type : derivable Sigma (j_tm Gamma id (cell Eq g A w w))) by now apply (refl_at_typed Sigma Gamma g A w w).
  pose proof (difference_readback_reflexivity_typed g A w Sigma Gamma checked A_type gap w_type) as double_refl.
  pose proof (readback_eliminate_typed true g A w w id Sigma Gamma u r _ checked
    A_type gap w_type w_type id_type u_type r_type double_refl) as first.
  exact (readback_eliminate_typed false g A w u r Sigma Gamma v s _ checked
    A_type gap w_type u_type r_type v_type s_type first).
Qed.

Section CompareDifference.
Context (g : nat) (A : ty) (u v w r s : tm).
Local Definition source := cell Eq g A u v.
Local Definition target := cell Eq g A u w.
Local Definition prescribed_difference := equality_path_rebase false g A u w v r s.
Local Definition body' := eqT (wk_ty 1 target)
  (target_transport g (wk_ty 1 A) (wk 1 u) (wk 1 v) (wk 1 w) (var 0) (wk 1 s)) (wk 1 r).

Local Lemma body'_at x :
  body'[^ [x]] = eqT target (target_transport g A u v w x s) r.
Proof.
  unfold body'.
  rewrite subst_eqT, target_transport_substitution, !EqualityPointElimination.substitute_at_one_weakening.
  now rewrite !(SourceSubstitution.subst_args_cancel_wk [x]).
Qed.

Definition transport_from_difference x c :=
  equality_point_transport false g source prescribed_difference x c body'
    (equality_difference_readback g A u v w r s).

Theorem transport_from_difference_typed Sigma Gamma x c :
  definitions_ok Sigma ->
  derivable Sigma (j_ty Gamma A) ->
  derivable Sigma (j_side (s_gap Eq g A)) ->
  derivable Sigma (j_tm Gamma u A) ->
  derivable Sigma (j_tm Gamma v A) ->
  derivable Sigma (j_tm Gamma w A) ->
  derivable Sigma (j_tm Gamma r target) ->
  derivable Sigma (j_tm Gamma s (cell Eq g A v w)) ->
  derivable Sigma (j_tm Gamma x source) ->
  derivable Sigma (j_tm Gamma c (eqT source x prescribed_difference)) ->
  derivable Sigma (j_tm Gamma (transport_from_difference x c)
    (eqT target (target_transport g A u v w x s) r)).
Proof.
  intros checked A_type gap u_type v_type w_type r_type s_type x_type c_type.
  assert (source_type : derivable Sigma (j_ty Gamma source))
    by exact (Logic.proj2 (term_presupposition _ _ _ _ checked x_type)).
  assert (source_gap : derivable Sigma (j_side (s_gap Eq g source)))
    by (eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]).
  pose proof (equality_path_rebase_typed Sigma Gamma false g A u w v r s
    checked A_type gap u_type w_type v_type r_type s_type) as delta_type.
  pose proof (equality_difference_readback_typed Sigma Gamma g A u v w r s
    checked A_type gap u_type v_type w_type r_type s_type) as base.
  unfold source in source_type.
  rewrite (formed_higher_equality_type _ _ _ _ _ _ _ _ source_type) in c_type.
  assert (base_at : derivable Sigma (j_tm Gamma (equality_difference_readback g A u v w r s)
    (body'[^ [prescribed_difference]]))).
  { now rewrite body'_at. }
  assert (frame : derivable Sigma (j_ctx (source :: Gamma))) by now apply reflexivity_context_extend.
  pose proof (weaken_typed_term_aligned _ _ [source] _ _ checked frame u_type) as u'.
  pose proof (weaken_typed_term_aligned _ _ [source] _ _ checked frame v_type) as v'.
  pose proof (weaken_typed_term_aligned _ _ [source] _ _ checked frame w_type) as w'.
  pose proof (weaken_typed_term_aligned _ _ [source] _ _ checked frame r_type) as r'.
  pose proof (weaken_typed_term_aligned _ _ [source] _ _ checked frame s_type) as s'.
  pose proof (variable_derivable Sigma (source :: Gamma) 0 source frame eq_refl) as x'.
  assert (A' : derivable Sigma (j_ty (source :: Gamma) (wk_ty 1 A)))
    by exact (Logic.proj2 (term_presupposition _ _ _ _ checked w')).
  assert (gap' : derivable Sigma (j_side (s_gap Eq g (wk_ty 1 A)))).
  { eapply derive; [apply r_side|constructor]. unfold wk_ty. apply rename_gap. now apply derivable_side_holds in gap. }
  pose proof (target_transport_typed Sigma (source :: Gamma) g (wk_ty 1 A) (wk 1 u) (wk 1 v) (wk 1 w)
    (var 0) (wk 1 s) checked A' gap' u' v' w' x' s') as output.
  assert (body_type : derivable Sigma (j_ty (source :: Gamma) body')).
  { unfold body'. apply equality_type_formation_at_last_gap; [|exact output|exact r'].
    exact (Logic.proj2 (term_presupposition _ _ _ _ checked r')). }
  assert (body_cells : derivable Sigma (j_side (s_cells (wk_ty 1 body'))))
    by (eapply derive; [apply r_side|constructor]; discriminate).
  unfold transport_from_difference. rewrite <- body'_at.
  now apply equality_point_transport_typed.
Qed.
End CompareDifference.
