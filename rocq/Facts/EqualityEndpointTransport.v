(* Move both boundaries of a path in a typed ambient context. *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ContractionReflexivity ContractionReflexivityTyping EqualityDifferenceReadback
  EqualityPathTransport EqualityPointElimination Presupposition RenamingInduction RenamingSound ResultTypeFormation SourceSubstitution SquareResultCongruence TermFormation TypedRenaming.
Import ListNotations.

Definition equality_endpoint_transport g A x y u v path left right :=
  equality_path_rebase false g A u y v (target_transport g A u x y left path) right.

Lemma equality_endpoint_transport_typed Sigma Gamma g A x y u v path left right :
  definitions_ok Sigma ->
  derivable Sigma (j_ty Gamma A) ->
  derivable Sigma (j_side (s_gap Eq g A)) ->
  derivable Sigma (j_tm Gamma x A) ->
  derivable Sigma (j_tm Gamma y A) ->
  derivable Sigma (j_tm Gamma u A) ->
  derivable Sigma (j_tm Gamma v A) ->
  derivable Sigma (j_tm Gamma path (cell Eq g A x y)) ->
  derivable Sigma (j_tm Gamma left (cell Eq g A u x)) ->
  derivable Sigma (j_tm Gamma right (cell Eq g A v y)) ->
  derivable Sigma (j_tm Gamma (equality_endpoint_transport g A x y u v path left right)
    (cell Eq g A u v)).
Proof.
  intros checked A_type gap x_type y_type u_type v_type path_type left_type right_type.
  unfold equality_endpoint_transport.
  apply equality_path_rebase_typed; try assumption.
  now apply target_transport_typed.
Qed.

Lemma equality_endpoint_transport_substitution rho g A x y u v path left right :
  sub rho (equality_endpoint_transport g A x y u v path left right) =
  equality_endpoint_transport g (sub_ty rho A) (sub rho x) (sub rho y) (sub rho u) (sub rho v)
    (sub rho path) (sub rho left) (sub rho right).
Proof.
  unfold equality_endpoint_transport.
  now rewrite equality_path_rebase_substitution, target_transport_substitution.
Qed.

Section Reflexivity.
Context (g : nat) (A : ty) (x y path : tm).
Local Definition P := cell Eq g A x y.
Local Definition idx := refl (inverse_hom g A) x.
Local Definition idy := refl (inverse_hom g A) y.
Local Definition before := target_transport g A x x y idx path.
Local Definition after := equality_endpoint_transport g A x y x y path idx idy.
Local Definition start_beta :=
  equality_point_transport_beta false g A x (eq_point_type false g A y) path.
Local Definition end_beta :=
  equality_point_transport_beta false g A y (eq_point_type true g A x) before.

Definition equality_endpoint_transport_beta :=
  equality_path_rebase true g P after before path end_beta start_beta.

Lemma equality_endpoint_transport_beta_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_ty Gamma A) ->
  derivable Sigma (j_side (s_gap Eq g A)) ->
  derivable Sigma (j_tm Gamma x A) ->
  derivable Sigma (j_tm Gamma y A) ->
  derivable Sigma (j_tm Gamma path P) ->
  derivable Sigma (j_tm Gamma equality_endpoint_transport_beta (eqT P after path)).
Proof.
  intros checked A_type gap x_type y_type path_type.
  assert (idx_type : derivable Sigma (j_tm Gamma idx (cell Eq g A x x))).
  { apply (refl_at_typed Sigma Gamma g A x x).
    apply reflexivity_cell_formation; try assumption. now apply derivable_side_holds in gap. }
  assert (idy_type : derivable Sigma (j_tm Gamma idy (cell Eq g A y y))).
  { apply (refl_at_typed Sigma Gamma g A y y).
    apply reflexivity_cell_formation; try assumption. now apply derivable_side_holds in gap. }
  pose proof (target_transport_typed Sigma Gamma g A x x y idx path
    checked A_type gap x_type x_type y_type idx_type path_type) as before_type.
  pose proof (equality_endpoint_transport_typed Sigma Gamma g A x y x y path idx idy
    checked A_type gap x_type y_type x_type y_type path_type idx_type idy_type) as after_type.
  assert (start_family : derivable Sigma (j_ty (A :: Gamma) (eq_point_type false g A y)))
    by exact (equality_point_type_formed _ _ _ _ _ _ checked A_type gap y_type).
  assert (end_family : derivable Sigma (j_ty (A :: Gamma) (eq_point_type true g A x)))
    by exact (equality_point_type_formed _ _ _ _ _ _ checked A_type gap x_type).
  assert (start_guard : derivable Sigma (j_side (s_cells (wk_ty 1 (eq_point_type false g A y)))))
    by (eapply derive; [apply r_side|constructor]; discriminate).
  assert (end_guard : derivable Sigma (j_side (s_cells (wk_ty 1 (eq_point_type true g A x)))))
    by (eapply derive; [apply r_side|constructor]; discriminate).
  assert (start_at : derivable Sigma (j_tm Gamma path ((eq_point_type false g A y)[^ [x]])))
    by now rewrite EqualityPointElimination.point_argument_type.
  assert (end_at : derivable Sigma (j_tm Gamma before ((eq_point_type true g A x)[^ [y]])))
    by now rewrite EqualityPointElimination.point_argument_type.
  pose proof (equality_point_transport_beta_typed Sigma Gamma false g A x (eq_point_type false g A y)
    path checked A_type x_type gap start_family start_guard start_at) as start.
  pose proof (equality_point_transport_beta_typed Sigma Gamma false g A y (eq_point_type true g A x)
    before checked A_type y_type gap end_family end_guard end_at) as finish.
  rewrite EqualityPointElimination.point_argument_type in start,finish.
  assert (P_type : derivable Sigma (j_ty Gamma P))
    by exact (Logic.proj2 (term_presupposition _ _ _ _ checked path_type)).
  assert (P_gap : derivable Sigma (j_side (s_gap Eq g P)))
    by (eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]).
  change (derivable Sigma (j_tm Gamma start_beta (eqT P before path))) in start.
  change (derivable Sigma (j_tm Gamma end_beta (eqT P after before))) in finish.
  assert (shape : forall l r, eqT P l r = cell Eq g P l r).
  { intros. exact (formed_higher_equality_type Sigma Gamma g A x y l r P_type). }
  rewrite shape in start,finish |- *.
  exact (equality_path_rebase_typed Sigma Gamma true g P after before path end_beta start_beta
    checked P_type P_gap after_type before_type path_type finish start).
Qed.
End Reflexivity.

Section Change.
Context (change_left : bool) (g : nat) (A : ty) (x y u v path fixed : tm).
Local Definition input := if change_left then cell Eq g A u x else cell Eq g A v y.
Local Definition fixed_type := if change_left then cell Eq g A v y else cell Eq g A u x.
Local Definition output := cell Eq g A u v.
Local Definition action b :=
  equality_endpoint_transport g A x y u v path
    (if change_left then b else fixed) (if change_left then fixed else b).
Local Definition body :=
  equality_endpoint_transport g (wk_ty 1 A) (wk 1 x) (wk 1 y) (wk 1 u) (wk 1 v) (wk 1 path)
    (if change_left then var 0 else wk 1 fixed) (if change_left then wk 1 fixed else var 0).

Definition equality_endpoint_transport_change t t' cmp :=
  square_result_congruence g input output body t t' cmp.

Local Lemma body_at t : body[! [t]] = action t.
Proof.
  unfold body,action. rewrite equality_endpoint_transport_substitution.
  rewrite EqualityPointElimination.substitute_at_one_weakening.
  destruct change_left; now rewrite !(SourceSubstitution.subst_args_cancel_wk [t]).
Qed.

Lemma equality_endpoint_transport_change_typed Sigma Gamma t t' cmp :
  definitions_ok Sigma ->
  derivable Sigma (j_ty Gamma A) ->
  derivable Sigma (j_side (s_gap Eq g A)) ->
  derivable Sigma (j_tm Gamma x A) ->
  derivable Sigma (j_tm Gamma y A) ->
  derivable Sigma (j_tm Gamma u A) ->
  derivable Sigma (j_tm Gamma v A) ->
  derivable Sigma (j_tm Gamma path (cell Eq g A x y)) ->
  derivable Sigma (j_tm Gamma fixed fixed_type) ->
  derivable Sigma (j_tm Gamma t input) ->
  derivable Sigma (j_tm Gamma t' input) ->
  derivable Sigma (j_tm Gamma cmp (eqT input t t')) ->
  derivable Sigma (j_tm Gamma (equality_endpoint_transport_change t t' cmp)
    (eqT output (action t) (action t'))).
Proof.
  intros checked A_type gap x_type y_type u_type v_type path_type fixed_typed t_type t'_type cmp_type.
  assert (input_type : derivable Sigma (j_ty Gamma input))
    by exact (Logic.proj2 (term_presupposition _ _ _ _ checked t_type)).
  assert (output_type : derivable Sigma (j_ty Gamma output)).
  { apply reflexivity_cell_formation; try assumption. now apply derivable_side_holds in gap. }
  assert (input_gap : derivable Sigma (j_side (s_gap Eq g input))).
  { unfold input. destruct change_left;
      (eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]). }
  assert (frame : derivable Sigma (j_ctx (input :: Gamma))) by now apply reflexivity_context_extend.
  pose proof (weaken_typed_term_aligned _ _ [input] _ _ checked frame x_type) as x'.
  pose proof (weaken_typed_term_aligned _ _ [input] _ _ checked frame y_type) as y'.
  pose proof (weaken_typed_term_aligned _ _ [input] _ _ checked frame u_type) as u'.
  pose proof (weaken_typed_term_aligned _ _ [input] _ _ checked frame v_type) as v'.
  pose proof (weaken_typed_term_aligned _ _ [input] _ _ checked frame path_type) as path'.
  pose proof (weaken_typed_term_aligned _ _ [input] _ _ checked frame fixed_typed) as fixed'.
  pose proof (variable_derivable Sigma (input :: Gamma) 0 input frame eq_refl) as variable.
  assert (A' : derivable Sigma (j_ty (input :: Gamma) (wk_ty 1 A)))
    by exact (Logic.proj2 (term_presupposition _ _ _ _ checked u')).
  assert (gap' : derivable Sigma (j_side (s_gap Eq g (wk_ty 1 A)))).
  { eapply derive; [apply r_side|constructor]. unfold wk_ty. apply rename_gap.
    now apply derivable_side_holds in gap. }
  assert (body_type : derivable Sigma (j_tm (input :: Gamma) body (wk_ty 1 output))).
  { unfold body. apply equality_endpoint_transport_typed; try assumption.
    - unfold input,fixed_type in *; destruct change_left; [exact variable|exact fixed'].
    - unfold input,fixed_type in *; destruct change_left; [exact fixed'|exact variable]. }
  assert (typed_cmp : derivable Sigma (j_tm Gamma cmp (cell Eq g input t t'))).
  { unfold input in input_type,cmp_type |- *. destruct change_left;
      now rewrite (formed_higher_equality_type _ _ _ _ _ _ _ _ input_type) in cmp_type. }
  pose proof (constant_result_congruence_typed Sigma Gamma g input output body t t' cmp
    checked input_type output_type input_gap
    (fun t0 => formed_higher_reflexivity_typed _ _ _ _ _ _ t0 output_type)
    body_type t_type t'_type typed_cmp) as result.
  now rewrite !body_at in result.
Qed.
End Change.

Section Normalize.
Context (g : nat) (A : ty) (u v path l r eval_left eval_right : tm).
Local Definition output_path := cell Eq g A u v.
Local Definition one_u := refl (inverse_hom g A) u.
Local Definition one_v := refl (inverse_hom g A) v.
Local Definition move_path := equality_endpoint_transport g A u v u v path.
Local Definition change_one :=
  equality_endpoint_transport_change true g A u v u v path r l one_u eval_left.
Local Definition change_two :=
  equality_endpoint_transport_change false g A u v u v path one_u r one_v eval_right.
Local Definition change_both :=
  equality_path_rebase true g output_path (move_path l r) (move_path one_u r) (move_path one_u one_v)
    change_one change_two.
Definition equality_endpoint_transport_beta_aligned :=
  equality_path_rebase true g output_path (move_path l r) (move_path one_u one_v) path
    change_both (equality_endpoint_transport_beta g A u v path).

Lemma equality_endpoint_transport_beta_aligned_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_ty Gamma A) ->
  derivable Sigma (j_side (s_gap Eq g A)) ->
  derivable Sigma (j_tm Gamma u A) ->
  derivable Sigma (j_tm Gamma v A) ->
  derivable Sigma (j_tm Gamma path output_path) ->
  derivable Sigma (j_tm Gamma l (cell Eq g A u u)) ->
  derivable Sigma (j_tm Gamma r (cell Eq g A v v)) ->
  derivable Sigma (j_tm Gamma eval_left (eqT (cell Eq g A u u) l one_u)) ->
  derivable Sigma (j_tm Gamma eval_right (eqT (cell Eq g A v v) r one_v)) ->
  derivable Sigma (j_tm Gamma equality_endpoint_transport_beta_aligned (eqT output_path (move_path l r) path)).
Proof.
  intros checked A_type gap u_type v_type path_type l_type r_type eval_left_type eval_right_type.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked l_type)) as U_type.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked r_type)) as V_type.
  assert (one_u_type : derivable Sigma (j_tm Gamma one_u (cell Eq g A u u)))
    by now apply (refl_at_typed Sigma Gamma g A u u).
  assert (one_v_type : derivable Sigma (j_tm Gamma one_v (cell Eq g A v v)))
    by now apply (refl_at_typed Sigma Gamma g A v v).
  assert (M_type : derivable Sigma (j_ty Gamma output_path))
    by exact (Logic.proj2 (term_presupposition _ _ _ _ checked path_type)).
  assert (M_gap : derivable Sigma (j_side (s_gap Eq g output_path)))
    by (eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]).
  assert (image : forall x y, derivable Sigma (j_tm Gamma x (cell Eq g A u u)) ->
    derivable Sigma (j_tm Gamma y (cell Eq g A v v)) ->
    derivable Sigma (j_tm Gamma (move_path x y) output_path)).
  { intros x y x_type y_type.
    exact (equality_endpoint_transport_typed Sigma Gamma g A u v u v path x y
      checked A_type gap u_type v_type u_type v_type path_type x_type y_type). }
  pose proof (equality_endpoint_transport_change_typed true g A u v u v path r Sigma Gamma l one_u eval_left
    checked A_type gap u_type v_type u_type v_type path_type r_type l_type one_u_type eval_left_type) as step1.
  pose proof (equality_endpoint_transport_change_typed false g A u v u v path one_u Sigma Gamma r one_v eval_right
    checked A_type gap u_type v_type u_type v_type path_type one_u_type r_type one_v_type eval_right_type) as step2.
  pose proof (equality_endpoint_transport_beta_typed g A u v path Sigma Gamma
    checked A_type gap u_type v_type path_type) as step3.
  assert (shape : forall x y, eqT output_path x y = cell Eq g output_path x y).
  { intros. exact (formed_higher_equality_type Sigma Gamma g A u v x y M_type). }
  change (derivable Sigma (j_tm Gamma change_one (eqT output_path (move_path l r) (move_path one_u r)))) in step1.
  change (derivable Sigma (j_tm Gamma change_two (eqT output_path (move_path one_u r) (move_path one_u one_v)))) in step2.
  change (derivable Sigma (j_tm Gamma (equality_endpoint_transport_beta g A u v path)
    (eqT output_path (move_path one_u one_v) path))) in step3.
  rewrite shape in step1,step2,step3 |- *.
  pose proof (equality_path_rebase_typed Sigma Gamma true g output_path _ _ _ change_one change_two
    checked M_type M_gap (image _ _ l_type r_type) (image _ _ one_u_type r_type) (image _ _ one_u_type one_v_type)
    step1 step2) as both.
  exact (equality_path_rebase_typed Sigma Gamma true g output_path _ _ _ change_both _
    checked M_type M_gap (image _ _ l_type r_type) (image _ _ one_u_type one_v_type) path_type both step3).
Qed.
End Normalize.

Section PathInput.
Context (g : nat) (A : ty) (x y u v left right : tm).
Local Definition before_path := cell Eq g A x y.
Local Definition after_path := cell Eq g A u v.
Local Definition path_body :=
  equality_endpoint_transport g (wk_ty 1 A) (wk 1 x) (wk 1 y) (wk 1 u) (wk 1 v)
    (var 0) (wk 1 left) (wk 1 right).
Local Definition path_action f := equality_endpoint_transport g A x y u v f left right.

Definition equality_endpoint_transport_path_change f h c :=
  square_result_congruence g before_path after_path path_body f h c.

Local Lemma path_body_at t : path_body[! [t]] = path_action t.
Proof.
  unfold path_body,path_action. rewrite equality_endpoint_transport_substitution.
  rewrite EqualityPointElimination.substitute_at_one_weakening.
  now rewrite !(SourceSubstitution.subst_args_cancel_wk [t]).
Qed.

Lemma equality_endpoint_transport_path_change_typed Sigma Gamma f h c :
  definitions_ok Sigma ->
  derivable Sigma (j_ty Gamma A) ->
  derivable Sigma (j_side (s_gap Eq g A)) ->
  derivable Sigma (j_tm Gamma x A) ->
  derivable Sigma (j_tm Gamma y A) ->
  derivable Sigma (j_tm Gamma u A) ->
  derivable Sigma (j_tm Gamma v A) ->
  derivable Sigma (j_tm Gamma left (cell Eq g A u x)) ->
  derivable Sigma (j_tm Gamma right (cell Eq g A v y)) ->
  derivable Sigma (j_tm Gamma f before_path) ->
  derivable Sigma (j_tm Gamma h before_path) ->
  derivable Sigma (j_tm Gamma c (eqT before_path f h)) ->
  derivable Sigma (j_tm Gamma (equality_endpoint_transport_path_change f h c)
    (eqT after_path (path_action f) (path_action h))).
Proof.
  intros checked A_type gap x_type y_type u_type v_type left_type right_type f_type h_type c_type.
  assert (before_typed : derivable Sigma (j_ty Gamma before_path))
    by exact (Logic.proj2 (term_presupposition _ _ _ _ checked f_type)).
  assert (after_typed : derivable Sigma (j_ty Gamma after_path)).
  { apply reflexivity_cell_formation; try assumption. now apply derivable_side_holds in gap. }
  assert (before_gap : derivable Sigma (j_side (s_gap Eq g before_path)))
    by (eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]).
  assert (frame : derivable Sigma (j_ctx (before_path :: Gamma)))
    by now apply reflexivity_context_extend.
  pose proof (weaken_typed_term_aligned _ _ [before_path] _ _ checked frame x_type) as x'.
  pose proof (weaken_typed_term_aligned _ _ [before_path] _ _ checked frame y_type) as y'.
  pose proof (weaken_typed_term_aligned _ _ [before_path] _ _ checked frame u_type) as u'.
  pose proof (weaken_typed_term_aligned _ _ [before_path] _ _ checked frame v_type) as v'.
  pose proof (weaken_typed_term_aligned _ _ [before_path] _ _ checked frame left_type) as left'.
  pose proof (weaken_typed_term_aligned _ _ [before_path] _ _ checked frame right_type) as right'.
  pose proof (variable_derivable Sigma (before_path :: Gamma) 0 before_path frame eq_refl) as variable.
  assert (A' : derivable Sigma (j_ty (before_path :: Gamma) (wk_ty 1 A)))
    by exact (Logic.proj2 (term_presupposition _ _ _ _ checked x')).
  assert (gap' : derivable Sigma (j_side (s_gap Eq g (wk_ty 1 A)))).
  { eapply derive; [apply r_side|constructor]. unfold wk_ty. apply rename_gap.
    now apply derivable_side_holds in gap. }
  assert (body_type : derivable Sigma (j_tm (before_path :: Gamma) path_body (wk_ty 1 after_path)))
    by exact (equality_endpoint_transport_typed Sigma (before_path :: Gamma) g (wk_ty 1 A)
      (wk 1 x) (wk 1 y) (wk 1 u) (wk 1 v) (var 0) (wk 1 left) (wk 1 right)
      checked A' gap' x' y' u' v' variable left' right').
  unfold before_path in before_typed.
  rewrite (formed_higher_equality_type _ _ _ _ _ _ _ _ before_typed) in c_type.
  pose proof (constant_result_congruence_typed Sigma Gamma g before_path after_path path_body f h c
    checked before_typed after_typed before_gap
    (fun t => formed_higher_reflexivity_typed _ _ _ _ _ _ t after_typed)
    body_type f_type h_type c_type) as result.
  now rewrite !path_body_at in result.
Qed.
End PathInput.
