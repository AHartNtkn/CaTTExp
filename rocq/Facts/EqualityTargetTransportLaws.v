(* Composition and cancellation for transport with a common final endpoint. *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ConeSubstitution ContractionReflexivity ContractionReflexivityTyping EqualityDifferenceReadback
  EqualityPathTransport EqualityPointElimination EqualityTelescopeFormation NamedTermSubstitution Presupposition RenamingInduction
  RenamingSound RenamingSyntax RenamingSubstitution ResultTypeFormation SourceSubstitution StructureSourceSubstitution SquareResultCongruence TermFormation TypedRenaming.
Import ListNotations.

Section Reflexivity.
Context (g : nat) (A : ty) (u w r : tm).
Local Definition target := cell Eq g A u w.
Local Definition idu := refl (inverse_hom g A) u.
Local Definition family := eq_point_type false g A w.

Definition target_transport_reflexivity :=
  equality_point_transport_beta false g A u family r.

Lemma target_transport_reflexivity_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_ty Gamma A) ->
  derivable Sigma (j_side (s_gap Eq g A)) ->
  derivable Sigma (j_tm Gamma u A) ->
  derivable Sigma (j_tm Gamma w A) ->
  derivable Sigma (j_tm Gamma r target) ->
  derivable Sigma (j_tm Gamma target_transport_reflexivity
    (eqT target (target_transport g A u u w idu r) r)).
Proof.
  intros checked A_type gap u_type w_type r_type.
  assert (family_type : derivable Sigma (j_ty (A :: Gamma) family))
    by exact (equality_point_type_formed _ _ _ _ _ _ checked A_type gap w_type).
  assert (guard : derivable Sigma (j_side (s_cells (wk_ty 1 family))))
    by (eapply derive; [apply r_side|constructor]; discriminate).
  assert (base : derivable Sigma (j_tm Gamma r (family[^ [u]])))
    by (unfold family; now rewrite EqualityPointElimination.point_argument_type).
  pose proof (equality_point_transport_beta_typed Sigma Gamma false g A u family r
    checked A_type u_type gap family_type guard base) as result.
  unfold family in result. now rewrite EqualityPointElimination.point_argument_type in result.
Qed.
End Reflexivity.

Section Congruence.
Context (g : nat) (A : ty) (u v w r : tm).
Local Definition before := cell Eq g A u v.
Local Definition after := cell Eq g A u w.
Local Definition body :=
  target_transport g (wk_ty 1 A) (wk 1 u) (wk 1 v) (wk 1 w) (var 0) (wk 1 r).

Definition target_transport_path_change f h c :=
  square_result_congruence g before after body f h c.

Local Lemma body_at q : body[! [q]] = target_transport g A u v w q r.
Proof.
  unfold body. rewrite target_transport_substitution, EqualityPointElimination.substitute_at_one_weakening.
  now rewrite !(SourceSubstitution.subst_args_cancel_wk [q]).
Qed.

Lemma target_transport_path_change_typed Sigma Gamma f h c :
  definitions_ok Sigma ->
  derivable Sigma (j_ty Gamma A) ->
  derivable Sigma (j_side (s_gap Eq g A)) ->
  derivable Sigma (j_tm Gamma u A) ->
  derivable Sigma (j_tm Gamma v A) ->
  derivable Sigma (j_tm Gamma w A) ->
  derivable Sigma (j_tm Gamma r (cell Eq g A v w)) ->
  derivable Sigma (j_tm Gamma f before) ->
  derivable Sigma (j_tm Gamma h before) ->
  derivable Sigma (j_tm Gamma c (eqT before f h)) ->
  derivable Sigma (j_tm Gamma (target_transport_path_change f h c)
    (eqT after (target_transport g A u v w f r) (target_transport g A u v w h r))).
Proof.
  intros checked A_type gap u_type v_type w_type r_type f_type h_type c_type.
  assert (before_type : derivable Sigma (j_ty Gamma before))
    by exact (Logic.proj2 (term_presupposition _ _ _ _ checked f_type)).
  assert (after_type : derivable Sigma (j_ty Gamma after)).
  { apply reflexivity_cell_formation; try assumption. now apply derivable_side_holds in gap. }
  assert (before_gap : derivable Sigma (j_side (s_gap Eq g before)))
    by (eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]).
  assert (frame : derivable Sigma (j_ctx (before :: Gamma))) by now apply reflexivity_context_extend.
  pose proof (weaken_typed_term_aligned _ _ [before] _ _ checked frame u_type) as u'.
  pose proof (weaken_typed_term_aligned _ _ [before] _ _ checked frame v_type) as v'.
  pose proof (weaken_typed_term_aligned _ _ [before] _ _ checked frame w_type) as w'.
  pose proof (weaken_typed_term_aligned _ _ [before] _ _ checked frame r_type) as r'.
  pose proof (variable_derivable Sigma (before :: Gamma) 0 before frame eq_refl) as variable.
  assert (A' : derivable Sigma (j_ty (before :: Gamma) (wk_ty 1 A)))
    by exact (Logic.proj2 (term_presupposition _ _ _ _ checked u')).
  assert (gap' : derivable Sigma (j_side (s_gap Eq g (wk_ty 1 A)))).
  { eapply derive; [apply r_side|constructor]. unfold wk_ty. apply rename_gap. now apply derivable_side_holds in gap. }
  assert (body_type : derivable Sigma (j_tm (before :: Gamma) body (wk_ty 1 after)))
    by exact (target_transport_typed Sigma (before :: Gamma) g (wk_ty 1 A) (wk 1 u) (wk 1 v) (wk 1 w)
      (var 0) (wk 1 r) checked A' gap' u' v' w' variable r').
  unfold before in before_type.
  rewrite (formed_higher_equality_type _ _ _ _ _ _ _ _ before_type) in c_type.
  pose proof (constant_result_congruence_typed Sigma Gamma g before after body f h c
    checked before_type after_type before_gap
    (fun t => formed_higher_reflexivity_typed _ _ _ _ _ _ t after_type)
    body_type f_type h_type c_type) as result.
  now rewrite !body_at in result.
Qed.
End Congruence.

Section WitnessCongruence.
Context (g : nat) (A : ty) (u v w path : tm).
Local Definition witness_before := cell Eq g A v w.
Local Definition witness_after := cell Eq g A u w.
Local Definition witness_body :=
  target_transport g (wk_ty 1 A) (wk 1 u) (wk 1 v) (wk 1 w) (wk 1 path) (var 0).

Definition target_transport_witness_change f h c :=
  square_result_congruence g witness_before witness_after witness_body f h c.

Local Lemma witness_body_at q : witness_body[! [q]] = target_transport g A u v w path q.
Proof.
  unfold witness_body. rewrite target_transport_substitution, EqualityPointElimination.substitute_at_one_weakening.
  now rewrite !(SourceSubstitution.subst_args_cancel_wk [q]).
Qed.

Lemma target_transport_witness_change_typed Sigma Gamma f h c :
  definitions_ok Sigma ->
  derivable Sigma (j_ty Gamma A) ->
  derivable Sigma (j_side (s_gap Eq g A)) ->
  derivable Sigma (j_tm Gamma u A) ->
  derivable Sigma (j_tm Gamma v A) ->
  derivable Sigma (j_tm Gamma w A) ->
  derivable Sigma (j_tm Gamma path (cell Eq g A u v)) ->
  derivable Sigma (j_tm Gamma f witness_before) ->
  derivable Sigma (j_tm Gamma h witness_before) ->
  derivable Sigma (j_tm Gamma c (eqT witness_before f h)) ->
  derivable Sigma (j_tm Gamma (target_transport_witness_change f h c)
    (eqT witness_after (target_transport g A u v w path f) (target_transport g A u v w path h))).
Proof.
  intros checked A_type gap u_type v_type w_type path_type f_type h_type c_type.
  assert (before_type : derivable Sigma (j_ty Gamma witness_before))
    by exact (Logic.proj2 (term_presupposition _ _ _ _ checked f_type)).
  assert (aftepath_type : derivable Sigma (j_ty Gamma witness_after)).
  { apply reflexivity_cell_formation; try assumption. now apply derivable_side_holds in gap. }
  assert (before_gap : derivable Sigma (j_side (s_gap Eq g witness_before)))
    by (eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]).
  assert (frame : derivable Sigma (j_ctx (witness_before :: Gamma))) by now apply reflexivity_context_extend.
  pose proof (weaken_typed_term_aligned _ _ [witness_before] _ _ checked frame u_type) as u'.
  pose proof (weaken_typed_term_aligned _ _ [witness_before] _ _ checked frame v_type) as v'.
  pose proof (weaken_typed_term_aligned _ _ [witness_before] _ _ checked frame w_type) as w'.
  pose proof (weaken_typed_term_aligned _ _ [witness_before] _ _ checked frame path_type) as path'.
  pose proof (variable_derivable Sigma (witness_before :: Gamma) 0 witness_before frame eq_refl) as variable.
  assert (A' : derivable Sigma (j_ty (witness_before :: Gamma) (wk_ty 1 A)))
    by exact (Logic.proj2 (term_presupposition _ _ _ _ checked u')).
  assert (gap' : derivable Sigma (j_side (s_gap Eq g (wk_ty 1 A)))).
  { eapply derive; [apply r_side|constructor]. unfold wk_ty. apply rename_gap. now apply derivable_side_holds in gap. }
  assert (body_type : derivable Sigma (j_tm (witness_before :: Gamma) witness_body (wk_ty 1 witness_after)))
    by exact (target_transport_typed Sigma (witness_before :: Gamma) g (wk_ty 1 A) (wk 1 u) (wk 1 v) (wk 1 w)
      (wk 1 path) (var 0) checked A' gap' u' v' w' path' variable).
  unfold witness_before in before_type.
  rewrite (formed_higher_equality_type _ _ _ _ _ _ _ _ before_type) in c_type.
  pose proof (constant_result_congruence_typed Sigma Gamma g witness_before witness_after witness_body f h c
    checked before_type aftepath_type before_gap
    (fun t => formed_higher_reflexivity_typed _ _ _ _ _ _ t aftepath_type)
    body_type f_type h_type c_type) as result.
  now rewrite !witness_body_at in result.
Qed.
End WitnessCongruence.

Section Compose.
Context (g : nat) (A : ty) (v w x s t : tm).
Local Definition idv := refl (inverse_hom g A) v.
Local Definition tail := target_transport g A v w x s t.
Local Definition v_to_w := target_transport g A v v w idv s.
Local Definition first := target_transport g A v v x idv tail.
Local Definition second := target_transport g A v w x v_to_w t.
Local Definition span := cell Eq g A v x.
Local Definition step_one := target_transport_reflexivity g A v x tail.
Local Definition step_two := target_transport_path_change g A v w x t v_to_w s
  (target_transport_reflexivity g A v w s).
Local Definition center := equality_path_rebase false g span first tail second step_one step_two.

Local Lemma center_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_ty Gamma A) ->
  derivable Sigma (j_side (s_gap Eq g A)) ->
  derivable Sigma (j_tm Gamma v A) ->
  derivable Sigma (j_tm Gamma w A) ->
  derivable Sigma (j_tm Gamma x A) ->
  derivable Sigma (j_tm Gamma s (cell Eq g A v w)) ->
  derivable Sigma (j_tm Gamma t (cell Eq g A w x)) ->
  derivable Sigma (j_tm Gamma center (eqT span first second)).
Proof.
  intros checked A_type gap v_type w_type x_type s_type t_type.
  assert (idv_type : derivable Sigma (j_tm Gamma idv (cell Eq g A v v))).
  { apply (ContractionReflexivity.refl_at_typed Sigma Gamma g A v v).
    apply reflexivity_cell_formation; try assumption. now apply derivable_side_holds in gap. }
  pose proof (target_transport_typed Sigma Gamma g A v w x s t
    checked A_type gap v_type w_type x_type s_type t_type) as tail_type.
  pose proof (target_transport_typed Sigma Gamma g A v v x idv tail
    checked A_type gap v_type v_type x_type idv_type tail_type) as first_type.
  pose proof (target_transport_typed Sigma Gamma g A v v w idv s
    checked A_type gap v_type v_type w_type idv_type s_type) as step_type.
  pose proof (target_transport_typed Sigma Gamma g A v w x v_to_w t
    checked A_type gap v_type w_type x_type step_type t_type) as second_type.
  pose proof (target_transport_reflexivity_typed g A v x tail Sigma Gamma
    checked A_type gap v_type x_type tail_type) as beta_first.
  pose proof (target_transport_reflexivity_typed g A v w s Sigma Gamma
    checked A_type gap v_type w_type s_type) as beta_s.
  pose proof (target_transport_path_change_typed g A v w x t Sigma Gamma v_to_w s
    (target_transport_reflexivity g A v w s) checked A_type gap v_type w_type x_type t_type step_type s_type beta_s)
    as beta_second.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked tail_type)) as span_type.
  assert (span_gap : derivable Sigma (j_side (s_gap Eq g span)))
    by (eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]).
  assert (shape : forall l r, eqT span l r = cell Eq g span l r).
  { intros. exact (formed_higher_equality_type Sigma Gamma g A v x l r span_type). }
  change (derivable Sigma (j_tm Gamma step_one (eqT span first tail))) in beta_first.
  change (derivable Sigma (j_tm Gamma step_two (eqT span second tail))) in beta_second.
  rewrite shape in beta_first,beta_second |- *.
  exact (equality_path_rebase_typed Sigma Gamma false g span first tail second step_one step_two
    checked span_type span_gap first_type tail_type second_type beta_first beta_second).
Qed.

Local Definition associated_type u p :=
  eqT (cell Eq g A u x)
    (target_transport g A u v x p tail)
    (target_transport g A u w x (target_transport g A u v w p s) t).
Local Definition A2 := wk_ty 2 A.
Local Definition v2 := wk 2 v.
Local Definition w2 := wk 2 w.
Local Definition x2 := wk 2 x.
Local Definition s2 := wk 2 s.
Local Definition t2 := wk 2 t.
Local Definition inside := target_transport g A2 v2 w2 x2 s2 t2.
Local Definition outer := target_transport g A2 (var 1) v2 x2 (var 0) inside.
Local Definition swapped := target_transport g A2 (var 1) w2 x2
  (target_transport g A2 (var 1) v2 w2 (var 0) s2) t2.
Local Definition motive := eqT (cell Eq g A2 (var 1) x2) outer swapped.

Definition target_transport_associativity u p :=
  con (ordinary_motive (ePt false g A v)) motive center [p;u].

Local Lemma associated_at u p : motive[^ [p;u]] = associated_type u p.
Proof.
  assert (A_action : (wk_ty 2 A)[^ [p;u]] = A).
  { unfold wk_ty. rewrite ren_ty_as_sub, (sub_ty_comp A _ _ var).
    - apply sub_ty_identity. intro i. reflexivity.
    - intros [|i]; reflexivity. }
  unfold motive, associated_type, outer, inside, swapped, A2, v2, w2, x2, s2, t2, tail.
  rewrite subst_eqT, !target_transport_substitution.
  assert (cell_action : forall C a b,
    sub_ty (at_ [p;u]) (cell Eq g C a b) =
    cell Eq g (sub_ty (at_ [p;u]) C) (sub (at_ [p;u]) a) (sub (at_ [p;u]) b)) by reflexivity.
  rewrite cell_action.
  now rewrite A_action, !(SourceSubstitution.subst_args_cancel_wk [p;u]).
Qed.

Lemma target_transport_associativity_typed Sigma Gamma u p :
  definitions_ok Sigma ->
  derivable Sigma (j_ty Gamma A) ->
  derivable Sigma (j_side (s_gap Eq g A)) ->
  derivable Sigma (j_tm Gamma u A) ->
  derivable Sigma (j_tm Gamma v A) ->
  derivable Sigma (j_tm Gamma w A) ->
  derivable Sigma (j_tm Gamma x A) ->
  derivable Sigma (j_tm Gamma p (cell Eq g A u v)) ->
  derivable Sigma (j_tm Gamma s (cell Eq g A v w)) ->
  derivable Sigma (j_tm Gamma t (cell Eq g A w x)) ->
  derivable Sigma (j_tm Gamma (target_transport_associativity u p) (associated_type u p)).
Proof.
  intros checked A_type gap u_type v_type w_type x_type p_type s_type t_type.
  set (F := eq_point_type false g A v :: A :: nil).
  pose proof (equality_point_argument_action Sigma Gamma false g A v u p
    checked A_type v_type gap u_type p_type) as [frame _].
  fold F in frame.
  pose proof (weaken_typed_term_aligned _ _ F _ _ checked frame v_type) as v'.
  pose proof (weaken_typed_term_aligned _ _ F _ _ checked frame w_type) as w'.
  pose proof (weaken_typed_term_aligned _ _ F _ _ checked frame x_type) as x'.
  pose proof (weaken_typed_term_aligned _ _ F _ _ checked frame s_type) as s'.
  pose proof (weaken_typed_term_aligned _ _ F _ _ checked frame t_type) as t'.
  pose proof (variable_derivable Sigma (F ++ Gamma) 1 A frame eq_refl) as u'.
  pose proof (variable_derivable Sigma (F ++ Gamma) 0 _ frame eq_refl) as p'.
  change (derivable Sigma (j_tm (F ++ Gamma) (var 0)
    (cell Eq g (wk_ty 1 (wk_ty 1 A)) (var 1) (wk 1 (wk 1 v))))) in p'.
  rewrite wk_ty_plus,wk_add in p'.
  assert (A' : derivable Sigma (j_ty (F ++ Gamma) A2))
    by exact (Logic.proj2 (term_presupposition _ _ _ _ checked u')).
  assert (gap' : derivable Sigma (j_side (s_gap Eq g A2))).
  { eapply derive; [apply r_side|constructor]. unfold A2,wk_ty. apply rename_gap.
    now apply derivable_side_holds in gap. }
  pose proof (target_transport_typed Sigma (F ++ Gamma) g A2 v2 w2 x2 s2 t2
    checked A' gap' v' w' x' s' t') as inner_type.
  pose proof (target_transport_typed Sigma (F ++ Gamma) g A2 (var 1) v2 x2 (var 0) inside
    checked A' gap' u' v' x' p' inner_type) as outer_type.
  pose proof (target_transport_typed Sigma (F ++ Gamma) g A2 (var 1) v2 w2 (var 0) s2
    checked A' gap' u' v' w' p' s') as swap_inner_type.
  pose proof (target_transport_typed Sigma (F ++ Gamma) g A2 (var 1) w2 x2 _ t2
    checked A' gap' u' w' x' swap_inner_type t') as swapped_type.
  assert (motive_type : derivable Sigma (j_ty (F ++ Gamma) motive)).
  { unfold motive. apply equality_type_formation_at_last_gap; [|exact outer_type|exact swapped_type].
    exact (Logic.proj2 (term_presupposition _ _ _ _ checked outer_type)). }
  assert (guard : derivable Sigma (j_side (s_cells motive)))
    by (eapply derive; [apply r_side|constructor]; discriminate).
  assert (at_center : derivable Sigma (j_tm Gamma center (motive[^ eq_point_data g A v]))).
  { unfold eq_point_data. rewrite associated_at. exact (center_typed Sigma Gamma
      checked A_type gap v_type w_type x_type s_type t_type). }
  unfold target_transport_associativity. rewrite <- associated_at.
  now apply equality_point_elimination_typed.
Qed.
End Compose.

Section Cancel.
Context (g : nat) (A : ty) (u v w x r s t : tm).
Local Definition diff := equality_path_rebase false g A u w v r s.
Local Definition shifted := target_transport g A u v w diff s.
Local Definition outgoing := cell Eq g A u x.
Local Definition first_cancel := target_transport g A u v x diff (target_transport g A v w x s t).
Local Definition mid := target_transport g A u w x shifted t.
Local Definition final := target_transport g A u w x r t.
Local Definition assoc := target_transport_associativity g A v w x s t u diff.
Local Definition cancel_mid := target_transport_path_change g A u w x t shifted r
  (equality_difference_readback g A u v w r s).

Definition target_transport_cancels_difference :=
  equality_path_rebase true g outgoing first_cancel mid final assoc cancel_mid.

Lemma target_transport_cancels_difference_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_ty Gamma A) ->
  derivable Sigma (j_side (s_gap Eq g A)) ->
  derivable Sigma (j_tm Gamma u A) ->
  derivable Sigma (j_tm Gamma v A) ->
  derivable Sigma (j_tm Gamma w A) ->
  derivable Sigma (j_tm Gamma x A) ->
  derivable Sigma (j_tm Gamma r (cell Eq g A u w)) ->
  derivable Sigma (j_tm Gamma s (cell Eq g A v w)) ->
  derivable Sigma (j_tm Gamma t (cell Eq g A w x)) ->
  derivable Sigma (j_tm Gamma target_transport_cancels_difference (eqT outgoing first_cancel final)).
Proof.
  intros checked A_type gap u_type v_type w_type x_type r_type s_type t_type.
  pose proof (equality_path_rebase_typed Sigma Gamma false g A u w v r s
    checked A_type gap u_type w_type v_type r_type s_type) as diff_type.
  pose proof (target_transport_typed Sigma Gamma g A u v w diff s
    checked A_type gap u_type v_type w_type diff_type s_type) as shifted_type.
  pose proof (target_transport_typed Sigma Gamma g A v w x s t
    checked A_type gap v_type w_type x_type s_type t_type) as tail_type.
  pose proof (target_transport_typed Sigma Gamma g A u v x diff _
    checked A_type gap u_type v_type x_type diff_type tail_type) as first_type.
  pose proof (target_transport_typed Sigma Gamma g A u w x shifted t
    checked A_type gap u_type w_type x_type shifted_type t_type) as mid_type.
  pose proof (target_transport_typed Sigma Gamma g A u w x r t
    checked A_type gap u_type w_type x_type r_type t_type) as final_type.
  pose proof (target_transport_associativity_typed g A v w x s t Sigma Gamma u diff
    checked A_type gap u_type v_type w_type x_type diff_type s_type t_type) as first.
  pose proof (equality_difference_readback_typed Sigma Gamma g A u v w r s
    checked A_type gap u_type v_type w_type r_type s_type) as shell.
  pose proof (target_transport_path_change_typed g A u w x t Sigma Gamma shifted r
    (equality_difference_readback g A u v w r s)
    checked A_type gap u_type w_type x_type t_type shifted_type r_type shell) as last.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked final_type)) as outgoing_typed.
  assert (outgoing_gap : derivable Sigma (j_side (s_gap Eq g outgoing)))
    by (eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]).
  assert (shape : forall f h, eqT outgoing f h = cell Eq g outgoing f h).
  { intros. exact (formed_higher_equality_type Sigma Gamma g A u x f h outgoing_typed). }
  change (derivable Sigma (j_tm Gamma assoc (eqT outgoing first_cancel mid))) in first.
  change (derivable Sigma (j_tm Gamma cancel_mid (eqT outgoing mid final))) in last.
  rewrite shape in first,last |- *.
  exact (equality_path_rebase_typed Sigma Gamma true g outgoing first_cancel mid final assoc cancel_mid
    checked outgoing_typed outgoing_gap first_type mid_type final_type first last).
Qed.
End Cancel.

Section RebaseUnit.
Context (g : nat) (A : ty) (u v r : tm).
Local Definition uv := cell Eq g A u v.
Local Definition vv := cell Eq g A v v.
Local Definition iv := refl (inverse_hom g A) v.
Local Definition rebase p := equality_path_rebase false g A u v v r p.
Local Definition right_family := eq_point_type true g A u.
Definition equality_path_rebase_unit := equality_point_transport_beta false g A v right_family r.
Local Definition rebase_family :=
  eqT (wk_ty 1 uv)
    (equality_path_rebase false g (wk_ty 1 A) (wk 1 u) (wk 1 v) (wk 1 v) (wk 1 r) (var 0))
    (wk 1 r).

Definition equality_path_rebase_from_unit p c :=
  equality_point_transport false g vv iv p c rebase_family equality_path_rebase_unit.

Local Lemma rebase_family_at p :
  rebase_family[^ [p]] = eqT uv (rebase p) r.
Proof.
  unfold rebase_family, rebase.
  rewrite subst_eqT, equality_path_rebase_substitution, !EqualityPointElimination.substitute_at_one_weakening.
  now rewrite !(SourceSubstitution.subst_args_cancel_wk [p]).
Qed.

Lemma equality_path_rebase_unit_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_ty Gamma A) ->
  derivable Sigma (j_side (s_gap Eq g A)) ->
  derivable Sigma (j_tm Gamma u A) ->
  derivable Sigma (j_tm Gamma v A) ->
  derivable Sigma (j_tm Gamma r uv) ->
  derivable Sigma (j_tm Gamma equality_path_rebase_unit (eqT uv (rebase iv) r)).
Proof.
  intros checked A_type gap u_type v_type r_type.
  assert (family_type : derivable Sigma (j_ty (A :: Gamma) right_family))
    by exact (equality_point_type_formed _ _ _ _ _ _ checked A_type gap u_type).
  assert (guard : derivable Sigma (j_side (s_cells (wk_ty 1 right_family))))
    by (eapply derive; [apply r_side|constructor]; discriminate).
  assert (base : derivable Sigma (j_tm Gamma r (right_family[^ [v]])))
    by (unfold right_family; now rewrite EqualityPointElimination.point_argument_type).
  pose proof (equality_point_transport_beta_typed Sigma Gamma false g A v right_family r
    checked A_type v_type gap family_type guard base) as beta.
  unfold right_family in beta. now rewrite EqualityPointElimination.point_argument_type in beta.
Qed.

Lemma equality_path_rebase_from_unit_typed Sigma Gamma p c :
  definitions_ok Sigma ->
  derivable Sigma (j_ty Gamma A) ->
  derivable Sigma (j_side (s_gap Eq g A)) ->
  derivable Sigma (j_tm Gamma u A) ->
  derivable Sigma (j_tm Gamma v A) ->
  derivable Sigma (j_tm Gamma r uv) ->
  derivable Sigma (j_tm Gamma p vv) ->
  derivable Sigma (j_tm Gamma c (eqT vv p iv)) ->
  derivable Sigma (j_tm Gamma (equality_path_rebase_from_unit p c) (eqT uv (rebase p) r)).
Proof.
  intros checked A_type gap u_type v_type r_type p_type c_type.
  assert (vv_type : derivable Sigma (j_ty Gamma vv))
    by exact (Logic.proj2 (term_presupposition _ _ _ _ checked p_type)).
  assert (vv_gap : derivable Sigma (j_side (s_gap Eq g vv)))
    by (eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]).
  assert (iv_type : derivable Sigma (j_tm Gamma iv vv)) by now apply (refl_at_typed Sigma Gamma g A v v).
  pose proof (equality_path_rebase_unit_typed Sigma Gamma checked A_type gap u_type v_type r_type) as beta.
  assert (start : derivable Sigma (j_tm Gamma equality_path_rebase_unit (rebase_family[^ [iv]]))) by now rewrite rebase_family_at.
  assert (frame : derivable Sigma (j_ctx (vv :: Gamma))) by now apply reflexivity_context_extend.
  pose proof (weaken_typed_term_aligned _ _ [vv] _ _ checked frame u_type) as u'.
  pose proof (weaken_typed_term_aligned _ _ [vv] _ _ checked frame v_type) as v'.
  pose proof (weaken_typed_term_aligned _ _ [vv] _ _ checked frame r_type) as r'.
  pose proof (variable_derivable Sigma (vv :: Gamma) 0 vv frame eq_refl) as p'.
  assert (A' : derivable Sigma (j_ty (vv :: Gamma) (wk_ty 1 A)))
    by exact (Logic.proj2 (term_presupposition _ _ _ _ checked v')).
  assert (gap' : derivable Sigma (j_side (s_gap Eq g (wk_ty 1 A)))).
  { eapply derive; [apply r_side|constructor]. unfold wk_ty. apply rename_gap.
    now apply derivable_side_holds in gap. }
  pose proof (equality_path_rebase_typed Sigma (vv :: Gamma) false g (wk_ty 1 A) (wk 1 u) (wk 1 v) (wk 1 v)
    (wk 1 r) (var 0) checked A' gap' u' v' v' r' p') as changed.
  assert (family_type : derivable Sigma (j_ty (vv :: Gamma) rebase_family)).
  { unfold rebase_family. apply equality_type_formation_at_last_gap; [|exact changed|exact r'].
    exact (Logic.proj2 (term_presupposition _ _ _ _ checked r')). }
  assert (family_guard : derivable Sigma (j_side (s_cells (wk_ty 1 rebase_family))))
    by (eapply derive; [apply r_side|constructor]; discriminate).
  unfold vv in vv_type. rewrite (formed_higher_equality_type _ _ _ _ _ _ _ _ vv_type) in c_type.
  unfold equality_path_rebase_from_unit. rewrite <- rebase_family_at.
  now apply equality_point_transport_typed.
Qed.
End RebaseUnit.

Section RightIdentity.
Context (g : nat) (A : ty) (v : tm).
Local Definition identity := refl (inverse_hom g A) v.
Local Definition action u p := target_transport g A u v v p identity.
Local Definition F := [eq_point_type false g A v;A].
Local Definition method :=
  eqT (cell Eq g (wk_ty 2 A) (var 1) (wk 2 v))
    (target_transport g (wk_ty 2 A) (var 1) (wk 2 v) (wk 2 v) (var 0) (wk 2 identity)) (var 0).
Definition target_transport_right_identity u p :=
  con (ordinary_motive (ePt false g A v)) method (target_transport_reflexivity g A v v identity) [p;u].

Local Lemma right_identity_at u p :
  method[^ [p;u]] = eqT (cell Eq g A u v) (action u p) p.
Proof.
  assert (A_action : (wk_ty 2 A)[^ [p;u]] = A).
  { unfold wk_ty. rewrite ren_ty_as_sub, (sub_ty_comp A _ _ var).
    - apply sub_ty_identity. intro i. reflexivity.
    - intros [|i]; reflexivity. }
  unfold method,action. rewrite subst_eqT,target_transport_substitution.
  assert (cell_action : forall C a b,
    sub_ty (at_ [p;u]) (cell Eq g C a b) =
    cell Eq g (sub_ty (at_ [p;u]) C) (sub (at_ [p;u]) a) (sub (at_ [p;u]) b)) by reflexivity.
  rewrite cell_action.
  now rewrite A_action, !(SourceSubstitution.subst_args_cancel_wk [p;u]).
Qed.

Lemma target_transport_right_identity_typed Sigma Gamma u p :
  definitions_ok Sigma ->
  derivable Sigma (j_ty Gamma A) ->
  derivable Sigma (j_side (s_gap Eq g A)) ->
  derivable Sigma (j_tm Gamma u A) ->
  derivable Sigma (j_tm Gamma v A) ->
  derivable Sigma (j_tm Gamma p (cell Eq g A u v)) ->
  derivable Sigma (j_tm Gamma (target_transport_right_identity u p)
    (eqT (cell Eq g A u v) (action u p) p)).
Proof.
  intros checked A_type gap u_type v_type p_type.
  assert (id_type : derivable Sigma (j_tm Gamma identity (cell Eq g A v v))).
  { apply (refl_at_typed Sigma Gamma g A v v).
    apply reflexivity_cell_formation; try assumption. now apply derivable_side_holds in gap. }
  assert (start : derivable Sigma (j_tm Gamma (target_transport_reflexivity g A v v identity)
    (method[^ eq_point_data g A v]))).
  { unfold eq_point_data. rewrite right_identity_at.
    exact (target_transport_reflexivity_typed g A v v identity Sigma Gamma
      checked A_type gap v_type v_type id_type). }
  pose proof (equality_point_argument_action Sigma Gamma false g A v u p checked A_type v_type gap u_type p_type)
    as [frame _].
  fold F in frame.
  pose proof (weaken_typed_term_aligned _ _ F _ _ checked frame v_type) as v'.
  pose proof (weaken_typed_term_aligned _ _ F _ _ checked frame id_type) as id'.
  pose proof (variable_derivable Sigma (F ++ Gamma) 1 A frame eq_refl) as u'.
  pose proof (variable_derivable Sigma (F ++ Gamma) 0 _ frame eq_refl) as p'.
  change (derivable Sigma (j_tm (F ++ Gamma) (var 0)
    (cell Eq g (wk_ty 1 (wk_ty 1 A)) (var 1) (wk 1 (wk 1 v))))) in p'.
  rewrite wk_ty_plus,wk_add in p'.
  assert (A' : derivable Sigma (j_ty (F ++ Gamma) (wk_ty 2 A)))
    by exact (Logic.proj2 (term_presupposition _ _ _ _ checked u')).
  assert (gap' : derivable Sigma (j_side (s_gap Eq g (wk_ty 2 A)))).
  { eapply derive; [apply r_side|constructor]. unfold wk_ty. apply rename_gap.
    now apply derivable_side_holds in gap. }
  pose proof (target_transport_typed Sigma (F ++ Gamma) g (wk_ty 2 A) (var 1) (wk 2 v) (wk 2 v) (var 0)
    (wk 2 identity) checked A' gap' u' v' v' p' id') as moved.
  assert (method_type : derivable Sigma (j_ty (F ++ Gamma) method)).
  { unfold method. apply equality_type_formation_at_last_gap; [|exact moved|exact p'].
    exact (Logic.proj2 (term_presupposition _ _ _ _ checked p')). }
  assert (guard : derivable Sigma (j_side (s_cells method)))
    by (eapply derive; [apply r_side|constructor]; discriminate).
  unfold target_transport_right_identity. rewrite <- right_identity_at.
  now apply equality_point_elimination_typed.
Qed.
End RightIdentity.

Section ReplaceDifference.
Context (g : nat) (A : ty) (u v w x f r s t b c d : tm).
Local Definition expected_difference := equality_path_rebase false g A u w v r s.
Local Definition expected_tail := target_transport g A v w x s t.
Local Definition initial_move := target_transport g A u v x f b.
Local Definition tail_replaced := target_transport g A u v x f expected_tail.
Local Definition path_replaced := target_transport g A u v x expected_difference expected_tail.
Local Definition final_move := target_transport g A u w x r t.
Local Definition moved_type := cell Eq g A u x.
Local Definition replace_tail := target_transport_witness_change g A u v x f b expected_tail d.
Local Definition replace_path := target_transport_path_change g A u v x expected_tail f expected_difference c.
Local Definition replace_both := equality_path_rebase true g moved_type initial_move tail_replaced path_replaced
  replace_tail replace_path.
Definition target_transport_replace_difference :=
  equality_path_rebase true g moved_type initial_move path_replaced final_move replace_both
    (target_transport_cancels_difference g A u v w x r s t).

Lemma target_transport_replace_difference_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_ty Gamma A) ->
  derivable Sigma (j_side (s_gap Eq g A)) ->
  derivable Sigma (j_tm Gamma u A) ->
  derivable Sigma (j_tm Gamma v A) ->
  derivable Sigma (j_tm Gamma w A) ->
  derivable Sigma (j_tm Gamma x A) ->
  derivable Sigma (j_tm Gamma f (cell Eq g A u v)) ->
  derivable Sigma (j_tm Gamma r (cell Eq g A u w)) ->
  derivable Sigma (j_tm Gamma s (cell Eq g A v w)) ->
  derivable Sigma (j_tm Gamma t (cell Eq g A w x)) ->
  derivable Sigma (j_tm Gamma b (cell Eq g A v x)) ->
  derivable Sigma (j_tm Gamma c (eqT (cell Eq g A u v) f expected_difference)) ->
  derivable Sigma (j_tm Gamma d (eqT (cell Eq g A v x) b expected_tail)) ->
  derivable Sigma (j_tm Gamma target_transport_replace_difference (eqT moved_type initial_move final_move)).
Proof.
  intros checked A_type gap u_type v_type w_type x_type f_type r_type s_type t_type b_type c_type d_type.
  pose proof (target_transport_typed Sigma Gamma g A v w x s t
    checked A_type gap v_type w_type x_type s_type t_type) as expected_tail_type.
  pose proof (equality_path_rebase_typed Sigma Gamma false g A u w v r s
    checked A_type gap u_type w_type v_type r_type s_type) as expected_difference_type.
  pose proof (target_transport_witness_change_typed g A u v x f Sigma Gamma b expected_tail d
    checked A_type gap u_type v_type x_type f_type b_type expected_tail_type d_type) as witness_change.
  pose proof (target_transport_path_change_typed g A u v x expected_tail Sigma Gamma f expected_difference c
    checked A_type gap u_type v_type x_type expected_tail_type f_type expected_difference_type c_type) as path_change.
  pose proof (target_transport_cancels_difference_typed g A u v w x r s t Sigma Gamma
    checked A_type gap u_type v_type w_type x_type r_type s_type t_type) as cancel.
  assert (M_type : derivable Sigma (j_ty Gamma moved_type)).
  { apply reflexivity_cell_formation; try assumption. now apply derivable_side_holds in gap. }
  assert (M_gap : derivable Sigma (j_side (s_gap Eq g moved_type)))
    by (eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]).
  assert (M_shape : forall a b, eqT moved_type a b = cell Eq g moved_type a b).
  { intros. exact (formed_higher_equality_type Sigma Gamma g A u x _ _ M_type). }
  rewrite M_shape in witness_change,path_change,cancel |- *.
  assert (move_type : forall point edge suffix, derivable Sigma (j_tm Gamma point A) ->
    derivable Sigma (j_tm Gamma edge (cell Eq g A u point)) ->
    derivable Sigma (j_tm Gamma suffix (cell Eq g A point x)) ->
    derivable Sigma (j_tm Gamma (target_transport g A u point x edge suffix) moved_type)).
  { intros. eapply target_transport_typed; eassumption. }
  unfold target_transport_replace_difference, replace_both, initial_move, tail_replaced, path_replaced, final_move in *.
  eapply equality_path_rebase_typed; try eassumption.
  - eapply move_type; eassumption.
  - eapply move_type; eassumption.
  - eapply move_type; eassumption.
  - eapply equality_path_rebase_typed; try eassumption; eapply move_type; eassumption.
Qed.
End ReplaceDifference.

Definition fixed_endpoint_at (fixed_start : bool) g A w u :=
  if fixed_start then cell Eq g A w u else cell Eq g A u w.

Definition fixed_endpoint_transport fixed_start left g A u v w path value :=
  equality_point_transport left g A u v path (eq_point_type fixed_start g A w) value.

Lemma fixed_endpoint_transport_substitution rho fixed_start left g A u v w path value :
  sub rho (fixed_endpoint_transport fixed_start left g A u v w path value) =
  fixed_endpoint_transport fixed_start left g (sub_ty rho A) (sub rho u) (sub rho v) (sub rho w) (sub rho path) (sub rho value).
Proof.
  unfold fixed_endpoint_transport.
  now rewrite equality_point_transport_substitution, eq_point_type_substitution.
Qed.

Lemma fixed_endpoint_transport_typed Sigma Gamma (fixed_start left : bool) g A u v w path value :
  definitions_ok Sigma ->
  derivable Sigma (j_ty Gamma A) ->
  derivable Sigma (j_side (s_gap Eq g A)) ->
  derivable Sigma (j_tm Gamma u A) ->
  derivable Sigma (j_tm Gamma v A) ->
  derivable Sigma (j_tm Gamma w A) ->
  derivable Sigma (j_tm Gamma path (if left then cell Eq g A u v else cell Eq g A v u)) ->
  derivable Sigma (j_tm Gamma value (fixed_endpoint_at fixed_start g A w u)) ->
  derivable Sigma (j_tm Gamma (fixed_endpoint_transport fixed_start left g A u v w path value) (fixed_endpoint_at fixed_start g A w v)).
Proof.
  intros checked A_type gap u_type v_type w_type path_type value_type.
  pose proof (equality_point_type_formed _ _ fixed_start g A w checked A_type gap w_type) as motive_type.
  assert (guard : derivable Sigma (j_side (s_cells (wk_ty 1 (eq_point_type fixed_start g A w)))))
    .
  { destruct fixed_start.
    all: eapply derive; [apply r_side|constructor]; discriminate. }
  assert (value_at : derivable Sigma (j_tm Gamma value ((eq_point_type fixed_start g A w)[^ [u]])))
    by (rewrite EqualityPointElimination.point_argument_type; destruct fixed_start; assumption).
  assert (edge : derivable Sigma (j_tm Gamma path (if left then cell Eq g A u v else cell Eq g A v u)))
    by (destruct left; exact path_type).
  pose proof (equality_point_transport_typed Sigma Gamma left g A u v path (eq_point_type fixed_start g A w) value
    checked A_type u_type gap motive_type guard value_at v_type edge) as transported.
  rewrite EqualityPointElimination.point_argument_type in transported. now destruct fixed_start.
Qed.

Section Return.
Context (fixed_start left : bool) (g : nat) (A : ty) (u w value : tm).
Local Definition span_return := fixed_endpoint_at fixed_start g A w u.
Local Definition reflexive_path := refl (inverse_hom g A) u.
Local Definition moved_value v path := fixed_endpoint_transport fixed_start left g A u v w path value.
Local Definition returned_value v path :=
  fixed_endpoint_transport fixed_start (negb left) g A v u w path (moved_value v path).
Local Definition return_type v path := eqT span_return (returned_value v path) value.
Local Definition computation which x :=
  equality_point_transport_beta which g A u (eq_point_type fixed_start g A w) x.
Local Definition return_center := equality_path_rebase true g span_return
  (returned_value u reflexive_path) (moved_value u reflexive_path) value
  (computation (negb left) (moved_value u reflexive_path)) (computation left value).

Local Lemma return_center_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_ty Gamma A) ->
  derivable Sigma (j_side (s_gap Eq g A)) ->
  derivable Sigma (j_tm Gamma u A) ->
  derivable Sigma (j_tm Gamma w A) ->
  derivable Sigma (j_tm Gamma value span_return) ->
  derivable Sigma (j_tm Gamma return_center (return_type u reflexive_path)).
Proof.
  intros checked A_type gap u_type w_type value_type.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked value_type)) as span_type.
  assert (span_gap : derivable Sigma (j_side (s_gap Eq g span_return)))
    .
  { unfold span_return,fixed_endpoint_at. destruct fixed_start.
    all: eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]. }
  assert (span_shape : forall x y, eqT span_return x y = cell Eq g span_return x y).
  { intros x y. unfold span_return,fixed_endpoint_at in *. destruct fixed_start; eapply formed_higher_equality_type; exact span_type. }
  assert (refl_type : derivable Sigma (j_tm Gamma reflexive_path (cell Eq g A u u))).
  { apply (refl_at_typed Sigma Gamma g A u u). apply reflexivity_cell_formation; try assumption. now apply derivable_side_holds in gap. }
  assert (moved : forall b x, derivable Sigma (j_tm Gamma x span_return) ->
    derivable Sigma (j_tm Gamma (fixed_endpoint_transport fixed_start b g A u u w reflexive_path x) span_return)).
  { intros b x x_type. apply fixed_endpoint_transport_typed; try assumption. now destruct b. }
  pose proof (equality_point_type_formed _ _ fixed_start g A w checked A_type gap w_type) as family_type.
  assert (guard : derivable Sigma (j_side (s_cells (wk_ty 1 (eq_point_type fixed_start g A w)))))
    .
  { destruct fixed_start.
    all: eapply derive; [apply r_side|constructor]; discriminate. }
  assert (beta_type : forall b x, derivable Sigma (j_tm Gamma x span_return) ->
    derivable Sigma (j_tm Gamma (computation b x)
      (cell Eq g span_return (fixed_endpoint_transport fixed_start b g A u u w reflexive_path x) x))).
  { intros b x x_type.
    assert (x_at : derivable Sigma (j_tm Gamma x ((eq_point_type fixed_start g A w)[^ [u]])))
      by (rewrite EqualityPointElimination.point_argument_type; unfold span_return,fixed_endpoint_at in x_type; destruct fixed_start; exact x_type).
    pose proof (equality_point_transport_beta_typed _ _ b g A u (eq_point_type fixed_start g A w) x
      checked A_type u_type gap family_type guard x_at) as beta_result.
    rewrite EqualityPointElimination.point_argument_type in beta_result.
    change (derivable Sigma (j_tm Gamma (computation b x)
      (eqT span_return (fixed_endpoint_transport fixed_start b g A u u w reflexive_path x) x))) in beta_result.
    rewrite span_shape in beta_result.
    exact beta_result. }
  unfold return_type,return_center.
  rewrite span_shape.
  apply equality_path_rebase_typed; try assumption.
  - apply moved. now apply moved.
  - now apply moved.
  - apply beta_type. now apply moved.
  - now apply beta_type.
Qed.

Local Definition return_frame := [eq_point_type left g A u;A].
Local Definition return_motive :=
  eqT (fixed_endpoint_at fixed_start g (wk_ty 2 A) (wk 2 w) (wk 2 u))
    (fixed_endpoint_transport fixed_start (negb left) g (wk_ty 2 A) (var 1) (wk 2 u) (wk 2 w) (var 0)
      (fixed_endpoint_transport fixed_start left g (wk_ty 2 A) (wk 2 u) (var 1) (wk 2 w) (var 0) (wk 2 value))) (wk 2 value).
Definition fixed_endpoint_transport_roundtrip v path :=
  con (ordinary_motive (ePt left g A u)) return_motive return_center [path;v].

Local Lemma return_motive_at v path : return_motive[^ [path;v]] = return_type v path.
Proof.
  unfold return_motive,return_type,returned_value,moved_value,span_return.
  assert (action : forall C x y, sub_ty (at_ [path;v]) (fixed_endpoint_at fixed_start g C x y) =
    fixed_endpoint_at fixed_start g (sub_ty (at_ [path;v]) C) (sub (at_ [path;v]) x) (sub (at_ [path;v]) y))
    by (destruct fixed_start; reflexivity).
  assert (drop_type : sub_ty (at_ [path;v]) (wk_ty 2 A) = A).
  { unfold wk_ty. rewrite ren_ty_as_sub.
    transitivity (sub_ty var A); [apply sub_ty_comp; intro i; exact (SourceSubstitution.subst_args_cancel_wk [path;v] (var i))|apply sub_ty_identity; intro i; reflexivity]. }
  rewrite subst_eqT, action, !fixed_endpoint_transport_substitution, drop_type.
  now rewrite !(SourceSubstitution.subst_args_cancel_wk [path;v]).
Qed.

Theorem fixed_endpoint_transport_roundtrip_typed Sigma Gamma v path :
  definitions_ok Sigma ->
  derivable Sigma (j_ty Gamma A) ->
  derivable Sigma (j_side (s_gap Eq g A)) ->
  derivable Sigma (j_tm Gamma u A) ->
  derivable Sigma (j_tm Gamma v A) ->
  derivable Sigma (j_tm Gamma w A) ->
  derivable Sigma (j_tm Gamma path (if left then cell Eq g A u v else cell Eq g A v u)) ->
  derivable Sigma (j_tm Gamma value span_return) ->
  derivable Sigma (j_tm Gamma (fixed_endpoint_transport_roundtrip v path) (return_type v path)).
Proof.
  intros checked A_type gap u_type v_type w_type path_type value_type.
  pose proof (equality_point_argument_action Sigma Gamma left g A u v path
    checked A_type u_type gap v_type path_type) as [frame _].
  change (derivable Sigma (j_ctx (return_frame ++ Gamma))) in frame.
  pose proof (weaken_typed_term_aligned _ _ return_frame _ _ checked frame u_type) as U.
  pose proof (weaken_typed_term_aligned _ _ return_frame _ _ checked frame w_type) as W.
  pose proof (weaken_typed_term_aligned _ _ return_frame _ _ checked frame value_type) as V.
  assert (value_lift : derivable Sigma (j_tm (return_frame ++ Gamma) (wk 2 value)
    (fixed_endpoint_at fixed_start g (wk_ty 2 A) (wk 2 w) (wk 2 u)))) by (unfold span_return,fixed_endpoint_at in V |- *; destruct fixed_start; exact V).
  pose proof (variable_derivable Sigma (return_frame ++ Gamma) 1 A frame eq_refl) as variable.
  pose proof (variable_derivable Sigma (return_frame ++ Gamma) 0 (eq_point_type left g A u) frame eq_refl) as edge.
  change (derivable Sigma (j_tm (return_frame ++ Gamma) (var 1) (wk_ty 2 A))) in variable.
  assert (edge_shape : wk_ty 1 (eq_point_type left g A u) =
    if left then cell Eq g (wk_ty 2 A) (wk 2 u) (var 1) else cell Eq g (wk_ty 2 A) (var 1) (wk 2 u)).
  { destruct left.
    - change (cell Eq g (wk_ty 1 (wk_ty 1 A)) (wk 1 (wk 1 u)) (var 1) = cell Eq g (wk_ty 2 A) (wk 2 u) (var 1)).
      now rewrite wk_ty_plus,wk_add.
    - change (cell Eq g (wk_ty 1 (wk_ty 1 A)) (var 1) (wk 1 (wk 1 u)) = cell Eq g (wk_ty 2 A) (var 1) (wk 2 u)).
      now rewrite wk_ty_plus,wk_add. }
  change (derivable Sigma (j_tm (return_frame ++ Gamma) (var 0) (wk_ty 1 (eq_point_type left g A u)))) in edge.
  rewrite edge_shape in edge.
  assert (A' : derivable Sigma (j_ty (return_frame ++ Gamma) (wk_ty 2 A)))
    by exact (Logic.proj2 (term_presupposition _ _ _ _ checked variable)).
  assert (gap' : derivable Sigma (j_side (s_gap Eq g (wk_ty 2 A)))).
  { eapply derive; [apply r_side|constructor]. unfold wk_ty. apply rename_gap. now apply derivable_side_holds in gap. }
  assert (M : derivable Sigma (j_ty (return_frame ++ Gamma) return_motive)).
  { pose proof (fixed_endpoint_transport_typed Sigma (return_frame ++ Gamma) fixed_start left g (wk_ty 2 A) (wk 2 u)
      (var 1) (wk 2 w) (var 0) (wk 2 value) checked A' gap' U variable W edge value_lift) as there.
    assert (back : derivable Sigma (j_tm (return_frame ++ Gamma)
      (fixed_endpoint_transport fixed_start (negb left) g (wk_ty 2 A) (var 1) (wk 2 u) (wk 2 w) (var 0)
        (fixed_endpoint_transport fixed_start left g (wk_ty 2 A) (wk 2 u) (var 1) (wk 2 w) (var 0) (wk 2 value)))
      (fixed_endpoint_at fixed_start g (wk_ty 2 A) (wk 2 w) (wk 2 u)))).
    { eapply fixed_endpoint_transport_typed; try eassumption. destruct left; exact edge. }
    unfold return_motive. apply equality_type_formation_at_last_gap; [|exact back|exact value_lift].
    exact (Logic.proj2 (term_presupposition _ _ _ _ checked back)). }
  assert (guard : derivable Sigma (j_side (s_cells return_motive)))
    .
  { destruct fixed_start.
    all: eapply derive; [apply r_side|constructor]; discriminate. }
  assert (base : derivable Sigma (j_tm Gamma return_center (return_motive[^ eq_point_data g A u]))).
  { unfold eq_point_data. rewrite return_motive_at. now apply return_center_typed. }
  unfold fixed_endpoint_transport_roundtrip. rewrite <- return_motive_at.
  apply equality_point_elimination_typed; try assumption.
Qed.
End Return.

Section MoveIdentity.
Context (g : nat) (A : ty) (u : tm).
Local Definition identity_u := refl (inverse_hom g A) u.
Local Definition fixed_frame := [eq_point_type true g A u;A].
Local Definition move_id_type v e :=
  eqT (cell Eq g A u v) (equality_path_rebase true g A u u v identity_u e) e.
Local Definition move_id_motive :=
  eqT (cell Eq g (wk_ty 2 A) (wk 2 u) (var 1))
    (equality_path_rebase true g (wk_ty 2 A) (wk 2 u) (wk 2 u) (var 1)
       (refl (inverse_hom g (wk_ty 2 A)) (wk 2 u)) (var 0)) (var 0).
Local Definition move_id_center :=
  equality_point_transport_beta true g A u (eq_point_type true g A u) identity_u.
Definition equality_path_rebase_identity v e :=
  con (ordinary_motive (ePt true g A u)) move_id_motive move_id_center [e;v].

Local Lemma move_id_at v e : move_id_motive[^ [e;v]] = move_id_type v e.
Proof.
  unfold move_id_motive,move_id_type,identity_u.
  rewrite subst_eqT, equality_path_rebase_substitution.
  assert (cell_action : forall C x y, sub_ty (at_ [e;v]) (cell Eq g C x y) =
    cell Eq g (sub_ty (at_ [e;v]) C) (sub (at_ [e;v]) x) (sub (at_ [e;v]) y)) by reflexivity.
  assert (drop_type : sub_ty (at_ [e;v]) (wk_ty 2 A) = A).
  { unfold wk_ty. rewrite ren_ty_as_sub.
    transitivity (sub_ty var A).
    - apply sub_ty_comp. intro i. exact (SourceSubstitution.subst_args_cancel_wk [e;v] (var i)).
    - apply sub_ty_identity. intro i. reflexivity. }
  assert (identity_action : sub (at_ [e;v]) (refl (inverse_hom g (wk_ty 2 A)) (wk 2 u)) =
    refl (inverse_hom g A) u).
  { now rewrite ConeSubstitution.refl_hom_substitution, subst_inverse_hom, drop_type, !(SourceSubstitution.subst_args_cancel_wk [e;v]). }
  now rewrite cell_action, identity_action, drop_type, !(SourceSubstitution.subst_args_cancel_wk [e;v]).
Qed.

Theorem equality_path_rebase_identity_typed Sigma Gamma v e :
  definitions_ok Sigma ->
  derivable Sigma (j_ty Gamma A) ->
  derivable Sigma (j_side (s_gap Eq g A)) ->
  derivable Sigma (j_tm Gamma u A) ->
  derivable Sigma (j_tm Gamma v A) ->
  derivable Sigma (j_tm Gamma e (cell Eq g A u v)) ->
  derivable Sigma (j_tm Gamma (equality_path_rebase_identity v e) (move_id_type v e)).
Proof.
  intros checked A_type gap u_type v_type e_type.
  assert (id_type : derivable Sigma (j_tm Gamma identity_u (cell Eq g A u u))).
  { apply (refl_at_typed Sigma Gamma g A u u). apply reflexivity_cell_formation; try assumption.
    now apply derivable_side_holds in gap. }
  pose proof (equality_point_argument_action Sigma Gamma true g A u v e
    checked A_type u_type gap v_type e_type) as [frame _].
  change (derivable Sigma (j_ctx (fixed_frame ++ Gamma))) in frame.
  pose proof (weaken_typed_term_aligned _ _ fixed_frame _ _ checked frame u_type) as u'.
  pose proof (weaken_typed_term_aligned _ _ fixed_frame _ _ checked frame id_type) as id'.
  pose proof (variable_derivable Sigma (fixed_frame ++ Gamma) 1 A frame eq_refl) as v'.
  pose proof (variable_derivable Sigma (fixed_frame ++ Gamma) 0 (eq_point_type true g A u) frame eq_refl) as e'.
  change (derivable Sigma (j_tm (fixed_frame ++ Gamma) (var 1) (wk_ty 2 A))) in v'.
  change (derivable Sigma (j_tm (fixed_frame ++ Gamma) (var 0)
    (cell Eq g (wk_ty 1 (wk_ty 1 A)) (wk 1 (wk 1 u)) (var 1)))) in e'.
  rewrite wk_ty_plus,wk_add in e'.
  assert (A' : derivable Sigma (j_ty (fixed_frame ++ Gamma) (wk_ty 2 A)))
    by exact (Logic.proj2 (term_presupposition _ _ _ _ checked v')).
  assert (gap' : derivable Sigma (j_side (s_gap Eq g (wk_ty 2 A)))).
  { eapply derive; [apply r_side|constructor]. unfold wk_ty. apply rename_gap. now apply derivable_side_holds in gap. }
  assert (identity_shift : wk 2 identity_u = refl (inverse_hom g (wk_ty 2 A)) (wk 2 u)).
  { unfold identity_u,wk_ty. now rewrite !wk_as_sub, ren_ty_as_sub, ConeSubstitution.refl_hom_substitution, subst_inverse_hom. }
  change (derivable Sigma (j_tm (fixed_frame ++ Gamma) (wk 2 identity_u)
    (cell Eq g (wk_ty 2 A) (wk 2 u) (wk 2 u)))) in id'.
  rewrite identity_shift in id'.
  assert (M : derivable Sigma (j_ty (fixed_frame ++ Gamma) move_id_motive)).
  { pose proof (equality_path_rebase_typed Sigma (fixed_frame ++ Gamma) true g (wk_ty 2 A)
      (wk 2 u) (wk 2 u) (var 1) (refl (inverse_hom g (wk_ty 2 A)) (wk 2 u)) (var 0)
      checked A' gap' u' u' v' id' e') as transported.
    unfold move_id_motive,move_id_type,identity_u.
    apply equality_type_formation_at_last_gap; [|exact transported|exact e'].
    exact (Logic.proj2 (term_presupposition _ _ _ _ checked transported)). }
  assert (guard : derivable Sigma (j_side (s_cells move_id_motive)))
    by (eapply derive; [apply r_side|constructor]; discriminate).
  pose proof (equality_point_type_formed Sigma Gamma true g A u checked A_type gap u_type) as family_type.
  assert (family_guard : derivable Sigma (j_side (s_cells (wk_ty 1 (eq_point_type true g A u)))))
    by (eapply derive; [apply r_side|constructor]; discriminate).
  assert (id_at : derivable Sigma (j_tm Gamma identity_u ((eq_point_type true g A u)[^ [u]])))
    by now rewrite EqualityPointElimination.point_argument_type.
  assert (base : derivable Sigma (j_tm Gamma move_id_center (move_id_motive[^ eq_point_data g A u]))).
  { unfold eq_point_data. rewrite move_id_at.
    pose proof (equality_point_transport_beta_typed Sigma Gamma true g A u (eq_point_type true g A u) identity_u
      checked A_type u_type gap family_type family_guard id_at) as beta_result.
    now rewrite EqualityPointElimination.point_argument_type in beta_result. }
  unfold equality_path_rebase_identity. rewrite <- move_id_at.
  now apply equality_point_elimination_typed.
Qed.
End MoveIdentity.

Section TwoCompositions.
Context (g : nat) (A : ty) (v w s : tm).
Local Definition midpoint_frame := [eq_point_type false g A v;A].
Local Definition composition_comparison_type u p :=
  eqT (cell Eq g A u w)
    (target_transport g A u v w p s) (equality_path_rebase true g A u v w p s).
Local Definition composition_comparison_motive :=
  eqT (cell Eq g (wk_ty 2 A) (var 1) (wk 2 w))
    (target_transport g (wk_ty 2 A) (var 1) (wk 2 v) (wk 2 w) (var 0) (wk 2 s))
    (equality_path_rebase true g (wk_ty 2 A) (var 1) (wk 2 v) (wk 2 w) (var 0) (wk 2 s)).
Local Definition identity_v := refl (inverse_hom g A) v.
Local Definition composition_center :=
  equality_path_rebase false g (cell Eq g A v w)
    (target_transport g A v v w identity_v s) s
    (equality_path_rebase true g A v v w identity_v s)
    (target_transport_reflexivity g A v w s) (equality_path_rebase_identity g A v w s).

Definition target_transport_agrees_rebase u p :=
  con (ordinary_motive (ePt false g A v)) composition_comparison_motive composition_center [p;u].

Local Lemma composition_comparison_at u p :
  composition_comparison_motive[^ [p;u]] = composition_comparison_type u p.
Proof.
  unfold composition_comparison_motive,composition_comparison_type.
  assert (cell_action : forall C x y, sub_ty (at_ [p;u]) (cell Eq g C x y) =
    cell Eq g (sub_ty (at_ [p;u]) C) (sub (at_ [p;u]) x) (sub (at_ [p;u]) y)) by reflexivity.
  assert (drop_type : sub_ty (at_ [p;u]) (wk_ty 2 A) = A).
  { unfold wk_ty. rewrite ren_ty_as_sub.
    transitivity (sub_ty var A).
    - apply sub_ty_comp. intro i. exact (SourceSubstitution.subst_args_cancel_wk [p;u] (var i)).
    - apply sub_ty_identity. intro i. reflexivity. }
  now rewrite subst_eqT, cell_action, target_transport_substitution, equality_path_rebase_substitution,
    drop_type, !(SourceSubstitution.subst_args_cancel_wk [p;u]).
Qed.

Lemma target_transport_agrees_rebase_typed Sigma Gamma u p :
  definitions_ok Sigma ->
  derivable Sigma (j_ty Gamma A) ->
  derivable Sigma (j_side (s_gap Eq g A)) ->
  derivable Sigma (j_tm Gamma u A) ->
  derivable Sigma (j_tm Gamma v A) ->
  derivable Sigma (j_tm Gamma w A) ->
  derivable Sigma (j_tm Gamma p (cell Eq g A u v)) ->
  derivable Sigma (j_tm Gamma s (cell Eq g A v w)) ->
  derivable Sigma (j_tm Gamma (target_transport_agrees_rebase u p) (composition_comparison_type u p)).
Proof.
  intros checked A_type gap u_type v_type w_type p_type s_type.
  pose proof (equality_point_argument_action Sigma Gamma false g A v u p
    checked A_type v_type gap u_type p_type) as [frame _].
  change (derivable Sigma (j_ctx (midpoint_frame ++ Gamma))) in frame.
  pose proof (weaken_typed_term_aligned _ _ midpoint_frame _ _ checked frame v_type) as v'.
  pose proof (weaken_typed_term_aligned _ _ midpoint_frame _ _ checked frame w_type) as w'.
  pose proof (weaken_typed_term_aligned _ _ midpoint_frame _ _ checked frame s_type) as s'.
  pose proof (variable_derivable Sigma (midpoint_frame ++ Gamma) 1 A frame eq_refl) as u'.
  pose proof (variable_derivable Sigma (midpoint_frame ++ Gamma) 0 (eq_point_type false g A v) frame eq_refl) as p'.
  change (derivable Sigma (j_tm (midpoint_frame ++ Gamma) (var 1) (wk_ty 2 A))) in u'.
  change (derivable Sigma (j_tm (midpoint_frame ++ Gamma) (var 0)
    (cell Eq g (wk_ty 1 (wk_ty 1 A)) (var 1) (wk 1 (wk 1 v))))) in p'.
  rewrite wk_ty_plus,wk_add in p'.
  assert (A' : derivable Sigma (j_ty (midpoint_frame ++ Gamma) (wk_ty 2 A)))
    by exact (Logic.proj2 (term_presupposition _ _ _ _ checked u')).
  assert (gap' : derivable Sigma (j_side (s_gap Eq g (wk_ty 2 A)))).
  { eapply derive; [apply r_side|constructor]. unfold wk_ty. apply rename_gap. now apply derivable_side_holds in gap. }
  pose proof (target_transport_typed Sigma (midpoint_frame ++ Gamma) g (wk_ty 2 A)
    (var 1) (wk 2 v) (wk 2 w) (var 0) (wk 2 s) checked A' gap' u' v' w' p' s') as first_result.
  pose proof (equality_path_rebase_typed Sigma (midpoint_frame ++ Gamma) true g (wk_ty 2 A)
    (var 1) (wk 2 v) (wk 2 w) (var 0) (wk 2 s) checked A' gap' u' v' w' p' s') as second_result.
  assert (M : derivable Sigma (j_ty (midpoint_frame ++ Gamma) composition_comparison_motive)).
  { unfold composition_comparison_motive. apply equality_type_formation_at_last_gap; [|exact first_result|exact second_result].
    exact (Logic.proj2 (term_presupposition _ _ _ _ checked first_result)). }
  assert (guard : derivable Sigma (j_side (s_cells composition_comparison_motive)))
    by (eapply derive; [apply r_side|constructor]; discriminate).
  assert (base : derivable Sigma (j_tm Gamma composition_center
    (composition_comparison_motive[^ eq_point_data g A v]))).
  { pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked s_type)) as span_type.
    assert (span_gap : derivable Sigma (j_side (s_gap Eq g (cell Eq g A v w))))
      by (eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]).
    assert (id_type : derivable Sigma (j_tm Gamma identity_v (cell Eq g A v v))).
    { apply (refl_at_typed Sigma Gamma g A v v). apply reflexivity_cell_formation; try assumption.
      now apply derivable_side_holds in gap. }
    pose proof (target_transport_typed Sigma Gamma g A v v w identity_v s checked A_type gap v_type v_type w_type id_type s_type) as a_type.
    pose proof (equality_path_rebase_typed Sigma Gamma true g A v v w identity_v s
      checked A_type gap v_type v_type w_type id_type s_type) as b_type.
    pose proof (target_transport_reflexivity_typed g A v w s Sigma Gamma
      checked A_type gap v_type w_type s_type) as a_beta.
    pose proof (equality_path_rebase_identity_typed g A v Sigma Gamma w s
      checked A_type gap v_type w_type s_type) as b_beta.
    unfold eq_point_data. rewrite composition_comparison_at. unfold composition_center,composition_comparison_type.
    assert (shape : forall x y, eqT (cell Eq g A v w) x y = cell Eq g (cell Eq g A v w) x y).
    { intros. exact (formed_higher_equality_type Sigma Gamma g A v w _ _ span_type). }
    unfold move_id_type in b_beta. unfold identity_u in b_beta.
    change (derivable Sigma (j_tm Gamma (equality_path_rebase_identity g A v w s)
      (eqT (cell Eq g A v w) (equality_path_rebase true g A v v w identity_v s) s))) in b_beta.
    change (derivable Sigma (j_tm Gamma (target_transport_reflexivity g A v w s)
      (eqT (cell Eq g A v w) (target_transport g A v v w identity_v s) s))) in a_beta.
    rewrite shape in a_beta,b_beta |- *.
    eapply equality_path_rebase_typed; eassumption. }
  unfold target_transport_agrees_rebase. rewrite <- composition_comparison_at.
  now apply equality_point_elimination_typed.
Qed.
End TwoCompositions.

Section FixedEndpointCongruence.
Context (fixed_start left : bool) (g : nat) (A : ty) (u v w path : tm).
Local Definition source_span := fixed_endpoint_at fixed_start g A w u.
Local Definition target_span := fixed_endpoint_at fixed_start g A w v.
Local Definition lifted_transport :=
  fixed_endpoint_transport fixed_start left g (wk_ty 1 A) (wk 1 u) (wk 1 v) (wk 1 w) (wk 1 path) (var 0).
Definition fixed_endpoint_transport_congruence e f cap :=
  square_result_congruence g source_span target_span lifted_transport e f cap.

Local Lemma lifted_transport_at t : lifted_transport[! [t]] =
  fixed_endpoint_transport fixed_start left g A u v w path t.
Proof.
  unfold lifted_transport. rewrite fixed_endpoint_transport_substitution, EqualityPointElimination.substitute_at_one_weakening.
  now rewrite !(SourceSubstitution.subst_args_cancel_wk [t]).
Qed.

Lemma fixed_endpoint_transport_congruence_typed Sigma Gamma e f cap :
  definitions_ok Sigma ->
  derivable Sigma (j_ty Gamma A) ->
  derivable Sigma (j_side (s_gap Eq g A)) ->
  derivable Sigma (j_tm Gamma u A) ->
  derivable Sigma (j_tm Gamma v A) ->
  derivable Sigma (j_tm Gamma w A) ->
  derivable Sigma (j_tm Gamma path (if left then cell Eq g A u v else cell Eq g A v u)) ->
  derivable Sigma (j_tm Gamma e source_span) ->
  derivable Sigma (j_tm Gamma f source_span) ->
  derivable Sigma (j_tm Gamma cap (eqT source_span e f)) ->
  derivable Sigma (j_tm Gamma (fixed_endpoint_transport_congruence e f cap)
    (eqT target_span (fixed_endpoint_transport fixed_start left g A u v w path e)
      (fixed_endpoint_transport fixed_start left g A u v w path f))).
Proof.
  intros checked A_type gap u_type v_type w_type path_type e_type f_type cap_type.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked e_type)) as source_type.
  pose proof (fixed_endpoint_transport_typed Sigma Gamma fixed_start left g A u v w path e
    checked A_type gap u_type v_type w_type path_type e_type) as moved_e.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked moved_e)) as target_type.
  assert (source_gap : derivable Sigma (j_side (s_gap Eq g source_span)))
    .
  { unfold source_span,fixed_endpoint_at. destruct fixed_start.
    all: eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]. }
  assert (frame : derivable Sigma (j_ctx (source_span :: Gamma))) by now apply reflexivity_context_extend.
  pose proof (weaken_typed_term_aligned _ _ [source_span] _ _ checked frame u_type) as U'.
  pose proof (weaken_typed_term_aligned _ _ [source_span] _ _ checked frame v_type) as V'.
  pose proof (weaken_typed_term_aligned _ _ [source_span] _ _ checked frame w_type) as W'.
  pose proof (weaken_typed_term_aligned _ _ [source_span] _ _ checked frame path_type) as path'.
  pose proof (variable_derivable Sigma (source_span :: Gamma) 0 source_span frame eq_refl) as at_var.
  assert (A' : derivable Sigma (j_ty (source_span :: Gamma) (wk_ty 1 A)))
    by exact (Logic.proj2 (term_presupposition _ _ _ _ checked U')).
  assert (gap' : derivable Sigma (j_side (s_gap Eq g (wk_ty 1 A)))).
  { eapply derive; [apply r_side|constructor]. unfold wk_ty. apply rename_gap. now apply derivable_side_holds in gap. }
  assert (arg' : derivable Sigma (j_tm (source_span :: Gamma) (var 0)
    (fixed_endpoint_at fixed_start g (wk_ty 1 A) (wk 1 w) (wk 1 u)))) by (unfold source_span,fixed_endpoint_at in at_var |- *; destruct fixed_start; exact at_var).
  assert (edge' : derivable Sigma (j_tm (source_span :: Gamma) (wk 1 path)
    (if left then cell Eq g (wk_ty 1 A) (wk 1 u) (wk 1 v) else cell Eq g (wk_ty 1 A) (wk 1 v) (wk 1 u))))
    by (destruct left; exact path').
  pose proof (fixed_endpoint_transport_typed Sigma (source_span :: Gamma) fixed_start left g (wk_ty 1 A)
    (wk 1 u) (wk 1 v) (wk 1 w) (wk 1 path) (var 0) checked A' gap' U' V' W' edge' arg') as lifted_type.
  assert (body_type : derivable Sigma (j_tm (source_span :: Gamma) lifted_transport (wk_ty 1 target_span)))
    by (unfold lifted_transport,target_span,fixed_endpoint_at in lifted_type |- *; destruct fixed_start; exact lifted_type).
  assert (shape : eqT source_span e f = cell Eq g source_span e f).
  { unfold source_span,fixed_endpoint_at in *; destruct fixed_start; eapply formed_higher_equality_type; exact source_type. }
  rewrite shape in cap_type.
  assert (guard : forall t, derivable Sigma (j_tm Gamma t target_span) ->
    derivable Sigma (j_tm Gamma (reflT target_span t) (eqT target_span t t))).
  { intros t t_type. unfold target_span,fixed_endpoint_at in *. destruct fixed_start;
      eapply formed_higher_reflexivity_typed; eassumption. }
  pose proof (constant_result_congruence_typed Sigma Gamma g source_span target_span lifted_transport e f cap
    checked source_type target_type source_gap guard body_type e_type f_type cap_type) as result.
  now rewrite !lifted_transport_at in result.
Qed.

End FixedEndpointCongruence.

Section FixedEndpointCancellation.
Context (fixed_start left : bool) (g : nat) (A : ty) (u v w path : tm).
Local Definition start_span := fixed_endpoint_at fixed_start g A w u.
Local Definition end_span := fixed_endpoint_at fixed_start g A w v.
Local Definition along x := fixed_endpoint_transport fixed_start left g A u v w path x.
Local Definition against x := fixed_endpoint_transport fixed_start (negb left) g A v u w path x.
Definition fixed_endpoint_transport_cancel e f cap :=
  equality_path_rebase true g start_span e (against (along e)) f
    (equality_path_rebase false g start_span e e (against (along e))
      (reflT start_span e) (fixed_endpoint_transport_roundtrip fixed_start left g A u w e v path))
    (equality_path_rebase true g start_span (against (along e)) (against (along f)) f
      (fixed_endpoint_transport_congruence fixed_start (negb left) g A v u w path (along e) (along f) cap)
      (fixed_endpoint_transport_roundtrip fixed_start left g A u w f v path)).

Lemma fixed_endpoint_transport_cancel_typed Sigma Gamma e f cap :
  definitions_ok Sigma ->
  derivable Sigma (j_ty Gamma A) ->
  derivable Sigma (j_side (s_gap Eq g A)) ->
  derivable Sigma (j_tm Gamma u A) ->
  derivable Sigma (j_tm Gamma v A) ->
  derivable Sigma (j_tm Gamma w A) ->
  derivable Sigma (j_tm Gamma path (if left then cell Eq g A u v else cell Eq g A v u)) ->
  derivable Sigma (j_tm Gamma e start_span) ->
  derivable Sigma (j_tm Gamma f start_span) ->
  derivable Sigma (j_tm Gamma cap (eqT end_span (along e) (along f))) ->
  derivable Sigma (j_tm Gamma (fixed_endpoint_transport_cancel e f cap) (eqT start_span e f)).
Proof.
  intros checked A_type gap u_type v_type w_type path_type e_type f_type cap_type.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked e_type)) as span_type.
  assert (span_gap : derivable Sigma (j_side (s_gap Eq g start_span)))
    .
  { unfold start_span,fixed_endpoint_at. destruct fixed_start.
    all: eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]. }
  assert (span_shape : forall x y, eqT start_span x y = cell Eq g start_span x y).
  { intros. unfold start_span,fixed_endpoint_at in *. destruct fixed_start; eapply formed_higher_equality_type; exact span_type. }
  assert (back_path : derivable Sigma (j_tm Gamma path (if negb left then cell Eq g A v u else cell Eq g A u v)))
    by (destruct left; exact path_type).
  assert (forward_type : forall x, derivable Sigma (j_tm Gamma x start_span) ->
    derivable Sigma (j_tm Gamma (along x) end_span)).
  { intros x x_type. exact (fixed_endpoint_transport_typed Sigma Gamma fixed_start left g A u v w path x
      checked A_type gap u_type v_type w_type path_type x_type). }
  assert (return_typing : forall x, derivable Sigma (j_tm Gamma x start_span) ->
    derivable Sigma (j_tm Gamma (against (along x)) start_span)).
  { intros x x_type. exact (fixed_endpoint_transport_typed Sigma Gamma fixed_start (negb left) g A v u w path (along x)
      checked A_type gap v_type u_type w_type back_path (forward_type _ x_type)). }
  assert (e_refl : derivable Sigma (j_tm Gamma (reflT start_span e) (eqT start_span e e))).
  { unfold start_span,fixed_endpoint_at in *. destruct fixed_start;
      eapply formed_higher_reflexivity_typed; eassumption. }
  pose proof (fixed_endpoint_transport_roundtrip_typed fixed_start left g A u w e Sigma Gamma v path
    checked A_type gap u_type v_type w_type path_type e_type) as e_return.
  pose proof (fixed_endpoint_transport_roundtrip_typed fixed_start left g A u w f Sigma Gamma v path
    checked A_type gap u_type v_type w_type path_type f_type) as f_return.
  pose proof (fixed_endpoint_transport_congruence_typed fixed_start (negb left) g A v u w path Sigma Gamma
    (along e) (along f) cap checked A_type gap v_type u_type w_type back_path
    (forward_type _ e_type) (forward_type _ f_type) cap_type) as change_returned.
  change (derivable Sigma (j_tm Gamma (fixed_endpoint_transport_roundtrip fixed_start left g A u w e v path)
    (eqT start_span (against (along e)) e))) in e_return.
  change (derivable Sigma (j_tm Gamma (fixed_endpoint_transport_roundtrip fixed_start left g A u w f v path)
    (eqT start_span (against (along f)) f))) in f_return.
  change (derivable Sigma (j_tm Gamma
    (fixed_endpoint_transport_congruence fixed_start (negb left) g A v u w path (along e) (along f) cap)
    (eqT start_span (against (along e)) (against (along f))))) in change_returned.
  rewrite !span_shape in e_refl,e_return,f_return,change_returned |- *.
  unfold fixed_endpoint_transport_cancel.
  apply equality_path_rebase_typed; try assumption.
  - now apply return_typing.
  - apply equality_path_rebase_typed; try assumption. now apply return_typing.
  - apply equality_path_rebase_typed; try assumption; now apply return_typing.
Qed.
End FixedEndpointCancellation.
