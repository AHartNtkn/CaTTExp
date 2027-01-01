(* Read back a path from transport with a fixed final endpoint. *)
From Stdlib Require Import List Lia.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ConeSubstitution ContractionReflexivity ContractionReflexivityTyping
  EqualityPathTransport EqualityPointElimination EqualityTelescopeFormation Presupposition RenamingInduction RenamingSound
  RenamingSyntax ResultTypeFormation SourceSubstitution SquareResultCongruence TypedRenaming.
Import ListNotations.

Section RebaseCongruence.
Context (g : nat) (A : ty) (u v w k : tm).
Local Definition source := cell Eq g A u v.
Local Definition target := cell Eq g A u w.
Local Definition action := equality_path_rebase false g (wk_ty 1 A)
  (wk 1 u) (wk 1 v) (wk 1 w) (var 0) (wk 1 k).

Definition equality_path_difference_congruence r s b :=
  square_result_congruence g source target action r s b.

Theorem equality_path_difference_congruence_typed Sigma Gamma r s b :
  definitions_ok Sigma ->
  derivable Sigma (j_ty Gamma A) ->
  derivable Sigma (j_side (s_gap Eq g A)) ->
  derivable Sigma (j_tm Gamma u A) ->
  derivable Sigma (j_tm Gamma v A) ->
  derivable Sigma (j_tm Gamma w A) ->
  derivable Sigma (j_tm Gamma k (cell Eq g A w v)) ->
  derivable Sigma (j_tm Gamma r source) ->
  derivable Sigma (j_tm Gamma s source) ->
  derivable Sigma (j_tm Gamma b (eqT source r s)) ->
  derivable Sigma (j_tm Gamma (equality_path_difference_congruence r s b)
    (eqT target (equality_path_rebase false g A u v w r k)
      (equality_path_rebase false g A u v w s k))).
Proof.
  intros checked A_type gap u_type v_type w_type k_type r_type s_type b_type.
  assert (source_type : derivable Sigma (j_ty Gamma source))
    by exact (Logic.proj2 (term_presupposition _ _ _ _ checked r_type)).
  assert (target_type : derivable Sigma (j_ty Gamma target)).
  { apply reflexivity_cell_formation; try assumption. now apply derivable_side_holds in gap. }
  assert (frame : derivable Sigma (j_ctx (source :: Gamma))) by now apply reflexivity_context_extend.
  pose proof (weaken_typed_term_aligned _ _ [source] _ _ checked frame u_type) as u'.
  pose proof (weaken_typed_term_aligned _ _ [source] _ _ checked frame v_type) as v'.
  pose proof (weaken_typed_term_aligned _ _ [source] _ _ checked frame w_type) as w'.
  pose proof (weaken_typed_term_aligned _ _ [source] _ _ checked frame k_type) as k'.
  pose proof (variable_derivable Sigma (source :: Gamma) 0 source frame eq_refl) as input.
  assert (A' : derivable Sigma (j_ty (source :: Gamma) (wk_ty 1 A)))
    by exact (Logic.proj2 (term_presupposition _ _ _ _ checked v')).
  assert (gap' : derivable Sigma (j_side (s_gap Eq g (wk_ty 1 A)))).
  { eapply derive; [apply r_side|constructor].
    unfold wk_ty. apply rename_gap. now apply derivable_side_holds in gap. }
  pose proof (equality_path_rebase_typed Sigma (source :: Gamma) false g (wk_ty 1 A)
    (wk 1 u) (wk 1 v) (wk 1 w) (var 0) (wk 1 k) checked A' gap' u' v' w' input k') as F_type.
  assert (source_gap : derivable Sigma (j_side (s_gap Eq g source))).
  { eapply derive; [apply r_side|constructor]. split; [discriminate|reflexivity]. }
  unfold source in source_type.
  rewrite (formed_higher_equality_type _ _ _ _ _ _ _ _ source_type) in b_type.
  pose proof (constant_result_congruence_typed Sigma Gamma g source target action r s b
    checked source_type target_type source_gap
    (fun t => formed_higher_reflexivity_typed _ _ _ _ _ _ t target_type)
    F_type r_type s_type b_type) as result.
  assert (at_term : forall t, action[! [t]] = equality_path_rebase false g A u v w t k).
  { intro t. unfold action. rewrite equality_path_rebase_substitution.
    rewrite EqualityPointElimination.substitute_at_one_weakening.
    now rewrite !(SourceSubstitution.subst_args_cancel_wk [t]). }
  rewrite !at_term in result. exact result.
Qed.
End RebaseCongruence.

Section Difference.
Context (g : nat) (A : ty) (v w r : tm).
Local Definition outgoing := cell Eq g A v w.
Local Definition loop := cell Eq g A v v.
Local Definition edge := refl (inverse_hom g A) v.
Local Definition family := eq_point_type false g A w.
Local Definition shifted r' := equality_path_rebase false g A v w v r' r.
Local Definition center := equality_point_transport false g A v v edge family r.
Local Definition center_beta := equality_point_transport_beta false g A v family r.
Local Definition center_action := equality_path_difference_congruence g A v w v r center r center_beta.
Local Definition center_result :=
  equality_path_rebase true g loop (shifted center) (shifted r) edge
    center_action (equality_path_rebase_same g A v w r).

Local Definition left_family :=
  eq_point_type false g (wk_ty 2 A) (wk 2 w).
Local Definition readback_motive :=
  eqT (cell Eq g (wk_ty 2 A) (var 1) (wk 2 v))
    (equality_path_rebase false g (wk_ty 2 A) (var 1) (wk 2 w) (wk 2 v)
      (equality_point_transport false g (wk_ty 2 A) (wk 2 v) (var 1) (var 0)
        left_family (wk 2 r)) (wk 2 r)) (var 0).

Definition equality_transport_difference u h :=
  con (ordinary_motive (ePt false g A v)) readback_motive center_result [h;u].

Local Lemma difference_at u h :
  readback_motive[^ [h;u]] =
  eqT (cell Eq g A u v)
    (equality_path_rebase false g A u w v
      (equality_point_transport false g A v u h family r) r) h.
Proof.
  unfold readback_motive, left_family, family.
  rewrite subst_eqT, equality_path_rebase_substitution, equality_point_transport_substitution.
  assert (drop : (wk_ty 2 A)[^ [h;u]] = A).
  { unfold wk_ty. rewrite ren_ty_as_sub, (sub_ty_comp A _ _ var).
    - now apply sub_ty_identity.
    - intro j. change (at_ [h;u] (2+j) = var j).
      unfold at_. rewrite nth_overflow by (cbn [length]; lia). f_equal. cbn [length]. lia. }
  rewrite !drop, !(SourceSubstitution.subst_args_cancel_wk [h;u]).
  change (sub_ty (up_sub 1 (at_ [h;u])) (eq_point_type false g (wk_ty 2 A) (wk 2 w)))
    with (sub_ty (up_sub 1 (at_ [h;u]))
      (cell Eq g (wk_ty 1 (wk_ty 2 A)) (var 0) (wk 1 (wk 2 w)))).
  assert (family_at : sub_ty (up_sub 1 (at_ [h;u])) (eq_point_type false g (wk_ty 2 A) (wk 2 w)) =
    eq_point_type false g A w).
  { unfold eq_point_type.
    change (cell Eq g (sub_ty (up_sub 1 (at_ [h;u])) (wk_ty 1 (wk_ty 2 A)))
      (var 0) (sub (up_sub 1 (at_ [h;u])) (wk 1 (wk 2 w))) = cell Eq g (wk_ty 1 A) (var 0) (wk 1 w)).
    now rewrite subst_wk_ty, sub_wk_ambient, drop, (SourceSubstitution.subst_args_cancel_wk [h;u]). }
  unfold eq_point_type in family_at. rewrite family_at. cbn [sub_ty tr_ty]. now rewrite drop, !(SourceSubstitution.subst_args_cancel_wk [h;u]).
Qed.

Theorem equality_transport_difference_typed Sigma Gamma u h :
  definitions_ok Sigma ->
  derivable Sigma (j_ty Gamma A) ->
  derivable Sigma (j_side (s_gap Eq g A)) ->
  derivable Sigma (j_tm Gamma u A) ->
  derivable Sigma (j_tm Gamma v A) ->
  derivable Sigma (j_tm Gamma w A) ->
  derivable Sigma (j_tm Gamma r outgoing) ->
  derivable Sigma (j_tm Gamma h (cell Eq g A u v)) ->
  derivable Sigma (j_tm Gamma (equality_transport_difference u h)
    (eqT (cell Eq g A u v)
      (equality_path_rebase false g A u w v
        (equality_point_transport false g A v u h family r) r) h)).
Proof.
  intros checked A_type gap u_type v_type w_type r_type h_type.
  assert (loop_type : derivable Sigma (j_ty Gamma loop)).
  { unfold loop. apply reflexivity_cell_formation; try assumption. now apply derivable_side_holds in gap. }
  assert (edge_type : derivable Sigma (j_tm Gamma edge loop)).
  { now apply (refl_at_typed Sigma Gamma g A v v). }
  assert (out_type : derivable Sigma (j_ty Gamma outgoing))
    by exact (Logic.proj2 (term_presupposition _ _ _ _ checked r_type)).
  assert (family_type : derivable Sigma (j_ty (A :: Gamma) family))
    by exact (equality_point_type_formed Sigma Gamma false g A w checked A_type gap w_type).
  assert (family_cells : derivable Sigma (j_side (s_cells (wk_ty 1 family)))).
  { eapply derive; [apply r_side|constructor]. discriminate. }
  assert (r_at : derivable Sigma (j_tm Gamma r (family[^ [v]])))
    by (unfold family; now rewrite EqualityPointElimination.point_argument_type).
  pose proof (equality_point_transport_typed Sigma Gamma false g A v v edge family r
    checked A_type v_type gap family_type family_cells r_at v_type edge_type) as center_type.
  pose proof (equality_point_transport_beta_typed Sigma Gamma false g A v family r
    checked A_type v_type gap family_type family_cells r_at) as beta_type.
  unfold family in center_type, beta_type.
  rewrite EqualityPointElimination.point_argument_type in center_type, beta_type.
  assert (loop_gap : derivable Sigma (j_side (s_gap Eq g loop))).
  { eapply derive; [apply r_side|constructor]. split; [discriminate|reflexivity]. }
  pose proof (equality_path_difference_congruence_typed g A v w v r Sigma Gamma center r center_beta
    checked A_type gap v_type w_type v_type r_type center_type r_type beta_type) as center_step.
  pose proof (equality_path_rebase_same_typed g A v Sigma Gamma w r checked A_type gap v_type w_type r_type) as same.
  rewrite (formed_higher_equality_type _ _ _ _ _ _ _ _ loop_type) in center_step.
  rewrite (formed_higher_equality_type _ _ _ _ _ _ _ _ loop_type) in same.
  pose proof (equality_path_rebase_typed Sigma Gamma false g A v w v center r
    checked A_type gap v_type w_type v_type center_type r_type) as shifted_center.
  pose proof (equality_path_rebase_typed Sigma Gamma false g A v w v r r
    checked A_type gap v_type w_type v_type r_type r_type) as shifted_r.
  pose proof (equality_path_rebase_typed Sigma Gamma true g loop (shifted center) (shifted r) edge
    center_action (equality_path_rebase_same g A v w r) checked loop_type loop_gap
    shifted_center shifted_r edge_type center_step same) as base.
  assert (base_at : derivable Sigma (j_tm Gamma center_result (readback_motive[^ eq_point_data g A v]))).
  { unfold eq_point_data. rewrite difference_at.
    rewrite (formed_higher_equality_type _ _ _ _ _ _ _ _ loop_type). exact base. }
  set (P := eq_point_type false g A v).
  pose proof (equality_point_argument_action Sigma Gamma false g A v u h
    checked A_type v_type gap u_type h_type) as [frame _].
  change (derivable Sigma (j_ctx (P :: A :: Gamma))) in frame.
  pose proof (weaken_typed_term_aligned _ _ [P;A] _ _ checked frame v_type) as vv.
  pose proof (weaken_typed_term_aligned _ _ [P;A] _ _ checked frame w_type) as ww.
  pose proof (weaken_typed_term_aligned _ _ [P;A] _ _ checked frame r_type) as rr.
  pose proof (variable_derivable Sigma (P :: A :: Gamma) 1 A frame eq_refl) as uu.
  pose proof (variable_derivable Sigma (P :: A :: Gamma) 0 P frame eq_refl) as hh.
  unfold P, eq_point_type in hh.
  change (derivable Sigma (j_tm (P :: A :: Gamma) (var 0)
    (cell Eq g (wk_ty 1 (wk_ty 1 A)) (var 1) (wk 1 (wk 1 v))))) in hh.
  rewrite wk_ty_plus, wk_add in hh.
  assert (A' : derivable Sigma (j_ty (P :: A :: Gamma) (wk_ty 2 A)))
    by exact (Logic.proj2 (term_presupposition _ _ _ _ checked uu)).
  assert (gap' : derivable Sigma (j_side (s_gap Eq g (wk_ty 2 A)))).
  { eapply derive; [apply r_side|constructor].
    unfold wk_ty. apply rename_gap. now apply derivable_side_holds in gap. }
  assert (left_family_type : derivable Sigma (j_ty (wk_ty 2 A :: P :: A :: Gamma) left_family))
    by exact (equality_point_type_formed _ _ false g _ _ checked A' gap' ww).
  assert (left_family_cells : derivable Sigma (j_side (s_cells (wk_ty 1 left_family)))).
  { eapply derive; [apply r_side|constructor]. discriminate. }
  assert (rr_at : derivable Sigma (j_tm (P :: A :: Gamma) (wk 2 r) (left_family[^ [wk 2 v]]))).
  { unfold left_family. now rewrite EqualityPointElimination.point_argument_type. }
  pose proof (equality_point_transport_typed Sigma (P :: A :: Gamma) false g (wk_ty 2 A)
    (wk 2 v) (var 1) (var 0) left_family (wk 2 r) checked A' vv gap'
    left_family_type left_family_cells rr_at uu hh) as shifted_left.
  unfold left_family in shifted_left.
  rewrite (EqualityPointElimination.point_argument_type false g (wk_ty 2 A) (wk 2 w) (var 1)) in shifted_left.
  pose proof (equality_path_rebase_typed Sigma (P :: A :: Gamma) false g (wk_ty 2 A)
    (var 1) (wk 2 w) (wk 2 v) _ (wk 2 r) checked A' gap' uu ww vv shifted_left rr) as shifted_diff.
  assert (motive : derivable Sigma (j_ty (P :: A :: Gamma) readback_motive)).
  { unfold readback_motive. apply equality_type_formation_at_last_gap; [|exact shifted_diff|exact hh].
    exact (Logic.proj2 (term_presupposition _ _ _ _ checked hh)). }
  rewrite <- difference_at. unfold equality_transport_difference.
  apply equality_point_elimination_typed; try assumption.
  eapply derive; [apply r_side|constructor]. discriminate.
Qed.
End Difference.
