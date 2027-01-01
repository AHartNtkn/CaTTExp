(* Move a leg of a diagonal readback by equality point elimination. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CanonicalCylinderPostcomposition CompleteSubstitution ContractionReflexivity
  ConeSubstitution DiagonalRawSquareTransport DiagonalRawSquareTransportReflexivity
  DiagonalReadbackConeMacro DiagonalReadbackSquareCongruence EqualityPointElimination
  EqualityCongruenceTyping EqualityTelescopeFormation NamedTermSubstitution PasteSubstitution Presupposition
  ProductProjectionTyping PullbackFormation PullbackSquareProjectionRestriction RenamingSound
  RenamingSyntax ResultTypeFormation SourceSubstitution SubstitutionJudgment TermFormation TypedRenaming.
Import ListNotations.
Local Opaque thenm postc glue pull_sg.
Module M := DiagonalReadbackConeMacro.
Local Definition leg_type (first : bool) W X B p b f :=
  eqm W X (M.projected W X B p f (if first then 1 else 2)) b.
Local Definition anchor (first : bool) (l r : tm) := if first then l else r.
Local Definition readback := diagonal_readback_cone.
Definition diagonal_shifted_square (first : bool) W X B p b f l r h t e :=
  if first then diagonal_raw_square_left W X B p b f l t r h e
  else diagonal_raw_square_right W X B p b f l r t h e.
Local Definition shifted_readback (first : bool) W X B p b f l r h t e :=
  readback W X B p b f (if first then t else l) (if first then r else t)
    (diagonal_shifted_square first W X B p b f l r h t e).
Local Definition readback_type W X B p b f :=
  eqm W (M.D X B p) (M.center W X B p b) f.

Local Lemma subst_leg_type rho first W X B p b f :
  sub_ty rho (leg_type first W X B p b f) =
  leg_type first (sub rho W) (sub rho X) (sub rho B) (sub rho p) (sub rho b) (sub rho f).
Proof. unfold leg_type. now rewrite subst_eqm, M.subst_projected. Qed.
Local Lemma subst_shifted_readback rho first W X B p b f l r h t e :
  sub rho (shifted_readback first W X B p b f l r h t e) =
  shifted_readback first (sub rho W) (sub rho X) (sub rho B) (sub rho p) (sub rho b)
    (sub rho f) (sub rho l) (sub rho r) (sub rho h) (sub rho t) (sub rho e).
Proof.
  destruct first; unfold shifted_readback, diagonal_shifted_square, readback; cbv iota.
  - now rewrite diagonal_readback_cone_substitution, diagonal_raw_square_left_substitution.
  - now rewrite diagonal_readback_cone_substitution, diagonal_raw_square_right_substitution.
Qed.
Local Lemma subst_readback_type rho W X B p b f :
  sub_ty rho (readback_type W X B p b f) =
  readback_type (sub rho W) (sub rho X) (sub rho B) (sub rho p) (sub rho b) (sub rho f).
Proof.
  unfold readback_type. rewrite subst_eqm, M.subst_D.
  unfold M.center, into_pull. rewrite PullbackSquareSubstitution.sub_pull_lift. cbn [sub_args map].
  now rewrite M.subst_seed.
Qed.
Local Ltac endpoints checked h lhs rhs :=
  destruct (typed_cell_endpoints _ _ _ _ _ _ _
    (Logic.proj2 (term_presupposition _ _ _ _ checked h))) as [lhs rhs].
Local Ltac weaken checked frame hyp :=
  let w := fresh hyp "_wk" in
  pose proof (weaken_typed_term_aligned _ _ [_;_] _ _ checked frame hyp) as w.

Local Lemma shifted_readback_typed Sigma Gamma first W X B p b f l r h t e :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma B star) -> derivable Sigma (j_tm Gamma p (mapT X B)) ->
  derivable Sigma (j_tm Gamma b (mapT W X)) ->
  derivable Sigma (j_tm Gamma f (mapT W (M.D X B p))) ->
  derivable Sigma (j_tm Gamma l (leg_type true W X B p b f)) ->
  derivable Sigma (j_tm Gamma r (leg_type false W X B p b f)) ->
  derivable Sigma (j_tm Gamma h (M.H W X B p b f l r)) ->
  derivable Sigma (j_tm Gamma t (leg_type first W X B p b f)) ->
  derivable Sigma (j_tm Gamma e (eqT (leg_type first W X B p b f) (anchor first l r) t)) ->
  derivable Sigma (j_tm Gamma (shifted_readback first W X B p b f l r h t e) (readback_type W X B p b f)).
Proof.
  intros checked W_type X_type B_type p_type b_type f_type l_type r_type h_type t_type e_type.
  destruct first.
  - pose proof (diagonal_raw_square_left_typed _ _ _ _ _ _ _ _ _ _ _ _ _ checked
      W_type X_type B_type p_type b_type l_type t_type r_type h_type e_type) as shift.
    exact (diagonal_readback_cone_typed _ _ _ _ _ _ _ _ _ _ _ checked
      W_type X_type B_type p_type b_type f_type t_type r_type shift).
  - pose proof (diagonal_raw_square_right_typed _ _ _ _ _ _ _ _ _ _ _ _ _ checked
      W_type X_type B_type p_type b_type f_type l_type r_type t_type h_type e_type) as shift.
    exact (diagonal_readback_cone_typed _ _ _ _ _ _ _ _ _ _ _ checked
      W_type X_type B_type p_type b_type f_type l_type t_type shift).
Qed.

Local Lemma shifted_readback_point_typed Sigma Gamma first W X B p b f l r h :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma B star) -> derivable Sigma (j_tm Gamma p (mapT X B)) ->
  derivable Sigma (j_tm Gamma b (mapT W X)) ->
  derivable Sigma (j_tm Gamma f (mapT W (M.D X B p))) ->
  derivable Sigma (j_tm Gamma l (leg_type true W X B p b f)) ->
  derivable Sigma (j_tm Gamma r (leg_type false W X B p b f)) ->
  derivable Sigma (j_tm Gamma h (M.H W X B p b f l r)) ->
  let A := leg_type first W X B p b f in let t := anchor first l r in
  exists agreement, derivable Sigma (j_tm Gamma agreement (eqT (readback_type W X B p b f)
    (shifted_readback first W X B p b f l r h t (reflT A t)) (readback W X B p b f l r h))).
Proof.
  intros checked W_type X_type B_type p_type b_type f_type l_type r_type h_type A t.
  endpoints checked l_type u_type unused.
  endpoints checked r_type w_type unused'.
  endpoints checked h_type L_type R_type.
  pose proof (pull_typed _ _ _ _ _ _ _ checked X_type X_type B_type p_type p_type) as D_type.
  pose proof (pull_first_projection_typed _ _ _ _ _ _ _ checked X_type X_type B_type p_type p_type)
    as q0_type.
  destruct (pull_second_projection_and_cell_typed _ _ _ _ _ _ _
    checked X_type X_type B_type p_type p_type) as [q1_type sq_type].
  pose proof (restricted_given_square_typed _ _ _ _ _ _ _ _ _ _ _ _ _ checked
    W_type D_type X_type X_type B_type f_type q0_type q1_type p_type p_type sq_type) as S_type.
  assert (point : derivable Sigma (j_tm Gamma (reflT A t) (eqT A t t))).
  { assert (t_type : derivable Sigma (j_tm Gamma t A)).
    { unfold A, t, anchor. destruct first; assumption. }
    apply (refl_at_typed Sigma Gamma 1 A t t).
    exact (equality_type_formation_at_last_gap _ _ _ _ _
      (Logic.proj2 (term_presupposition _ _ _ _ checked t_type)) t_type t_type). }
  destruct first.
  - pose proof (diagonal_raw_square_left_typed _ _ _ _ _ _ _ _ _ _ _ _ _ checked
      W_type X_type B_type p_type b_type l_type l_type r_type h_type point) as shifted.
    pose proof (diagonal_raw_square_left_point_typed _ _ _ _ _ _ _ _ _ _ _
      W_type X_type B_type p_type u_type b_type l_type R_type h_type) as refl_shift.
    exact (diagonal_readback_square_congruence _ _ _ _ _ _ _ _ _ _ _ _ _ checked
      W_type X_type B_type p_type b_type f_type l_type r_type shifted h_type refl_shift).
  - pose proof (diagonal_raw_square_right_typed _ _ _ _ _ _ _ _ _ _ _ _ _ checked
      W_type X_type B_type p_type b_type f_type l_type r_type r_type h_type point) as shifted.
    destruct (diagonal_raw_square_right_point_typed _ _ _ _ _ _ _ _ _ _ _ _ _ checked
      W_type X_type B_type p_type u_type w_type b_type S_type r_type L_type h_type) as [refl refl_shift].
    exact (diagonal_readback_square_congruence _ _ _ _ _ _ _ _ _ _ _ _ _ checked
      W_type X_type B_type p_type b_type f_type l_type r_type shifted h_type refl_shift).
Qed.

Section PointElimination.
Context (first : bool) (W X B p b f l r h : tm).
Local Definition A := leg_type first W X B p b f.
Local Definition src := anchor first l r.
Local Definition P := readback_type W X B p b f.
Local Definition Q := eqT (wk_ty 2 P)
  (shifted_readback first (wk 2 W) (wk 2 X) (wk 2 B) (wk 2 p) (wk 2 b)
    (wk 2 f) (wk 2 l) (wk 2 r) (wk 2 h) (var 1) (var 0))
  (wk 2 (readback W X B p b f l r h)).
Local Lemma specialize_Q t e :
  Q[^ [e;t]] = eqT P (shifted_readback first W X B p b f l r h t e) (readback W X B p b f l r h).
Proof.
  unfold Q. rewrite subst_eqT, subst_shifted_readback, !SourceSubstitution.subst_args_cancel_wk.
  now rewrite EqualityCongruenceTyping.cancel_type_weakening.
Qed.
Theorem diagonal_readback_leg_congruence Sigma Gamma t e :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma B star) -> derivable Sigma (j_tm Gamma p (mapT X B)) ->
  derivable Sigma (j_tm Gamma b (mapT W X)) ->
  derivable Sigma (j_tm Gamma f (mapT W (M.D X B p))) ->
  derivable Sigma (j_tm Gamma l (leg_type true W X B p b f)) ->
  derivable Sigma (j_tm Gamma r (leg_type false W X B p b f)) ->
  derivable Sigma (j_tm Gamma h (M.H W X B p b f l r)) ->
  derivable Sigma (j_tm Gamma t A) -> derivable Sigma (j_tm Gamma e (eqT A src t)) ->
  exists agreement, derivable Sigma (j_tm Gamma agreement
    (eqT P (shifted_readback first W X B p b f l r h t e) (readback W X B p b f l r h))).
Proof.
  intros checked W_type X_type B_type p_type b_type f_type l_type r_type h_type t_type e_type.
  assert (src_type : derivable Sigma (j_tm Gamma src A)).
  { unfold A, src, anchor; destruct first; assumption. }
  assert (gap : derivable Sigma (j_side (s_gap Eq 1 A))).
  { eapply derive; [apply r_side|constructor]. split; [discriminate|reflexivity]. }
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked src_type)) as A_type.
  pose proof (diagonal_readback_cone_typed _ _ _ _ _ _ _ _ _ _ _ checked
    W_type X_type B_type p_type b_type f_type l_type r_type h_type) as current.
  destruct (equality_point_argument_action Sigma Gamma true 1 A src t e checked A_type src_type gap t_type e_type)
    as [frame _].
  set (shape := [eq_point_type true 1 A src; A]) in *.
  weaken checked frame W_type. weaken checked frame X_type. weaken checked frame B_type.
  weaken checked frame p_type. weaken checked frame b_type. weaken checked frame f_type.
  weaken checked frame l_type. weaken checked frame r_type. weaken checked frame h_type.
  weaken checked frame current.
  pose proof (variable_derivable Sigma (shape ++ Gamma) 1 A frame eq_refl) as t_local.
  pose proof (variable_derivable Sigma (shape ++ Gamma) 0 (eq_point_type true 1 A src) frame eq_refl) as e_local.
  change (derivable Sigma (j_tm (shape ++ Gamma) (var 0) (cell Eq 1 (wk_ty 1 (wk_ty 1 A))
    (wk 1 (wk 1 src)) (var 1)))) in e_local.
  rewrite wk_ty_plus, wk_add in e_local.
  assert (A_shift : wk_ty 2 A = leg_type first (wk 2 W) (wk 2 X) (wk 2 B) (wk 2 p) (wk 2 b) (wk 2 f)).
  { unfold A, wk_ty. rewrite ren_ty_as_sub, subst_leg_type. now rewrite <- !SourceSubstitution.wk_as_sub. }
  assert (src_shift : wk 2 src = anchor first (wk 2 l) (wk 2 r)).
  { unfold src, anchor. now destruct first. }
  assert (shift_left : wk_ty 2 (leg_type true W X B p b f) =
    leg_type true (wk 2 W) (wk 2 X) (wk 2 B) (wk 2 p) (wk 2 b) (wk 2 f)).
  { unfold wk_ty. rewrite ren_ty_as_sub, subst_leg_type. now rewrite <- !SourceSubstitution.wk_as_sub. }
  assert (shift_right : wk_ty 2 (leg_type false W X B p b f) =
    leg_type false (wk 2 W) (wk 2 X) (wk 2 B) (wk 2 p) (wk 2 b) (wk 2 f)).
  { unfold wk_ty. rewrite ren_ty_as_sub, subst_leg_type. now rewrite <- !SourceSubstitution.wk_as_sub. }
  assert (shift_square : wk_ty 2 (M.H W X B p b f l r) =
    M.H (wk 2 W) (wk 2 X) (wk 2 B) (wk 2 p) (wk 2 b) (wk 2 f) (wk 2 l) (wk 2 r)).
  { unfold wk_ty. rewrite ren_ty_as_sub, M.subst_H. now rewrite <- !SourceSubstitution.wk_as_sub. }
  assert (shift_map : wk_ty 2 (mapT W (M.D X B p)) = mapT (wk 2 W) (M.D (wk 2 X) (wk 2 B) (wk 2 p))).
  { unfold wk_ty. rewrite ren_ty_as_sub.
    change (mapT (sub (fun i => var (2+i)) W) (sub (fun i => var (2+i)) (M.D X B p)) =
      mapT (wk 2 W) (M.D (wk 2 X) (wk 2 B) (wk 2 p))).
    now rewrite M.subst_D, <- !SourceSubstitution.wk_as_sub. }
  assert (shift_P : wk_ty 2 P = readback_type (wk 2 W) (wk 2 X) (wk 2 B) (wk 2 p) (wk 2 b) (wk 2 f)).
  { unfold P, wk_ty. rewrite ren_ty_as_sub, subst_readback_type. now rewrite <- !SourceSubstitution.wk_as_sub. }
  change (derivable Sigma (j_tm (shape ++ Gamma) (wk 2 l) (wk_ty 2 (leg_type true W X B p b f)))) in l_type_wk.
  change (derivable Sigma (j_tm (shape ++ Gamma) (wk 2 r) (wk_ty 2 (leg_type false W X B p b f)))) in r_type_wk.
  change (derivable Sigma (j_tm (shape ++ Gamma) (wk 2 h) (wk_ty 2 (M.H W X B p b f l r)))) in h_type_wk.
  change (derivable Sigma (j_tm (shape ++ Gamma) (wk 2 f) (wk_ty 2 (mapT W (M.D X B p))))) in f_type_wk.
  rewrite shift_left in l_type_wk. rewrite shift_right in r_type_wk. rewrite shift_square in h_type_wk.
  rewrite shift_map in f_type_wk. rewrite A_shift in t_local.
  change (derivable Sigma (j_tm (shape ++ Gamma) (var 0) (cell Eq 1 (wk_ty 2 A) (wk 2 src) (var 1)))) in e_local.
  rewrite A_shift, src_shift in e_local.
  pose proof (shifted_readback_typed _ _ first _ _ _ _ _ _ _ _ _ _ _ checked
    W_type_wk X_type_wk B_type_wk p_type_wk b_type_wk f_type_wk l_type_wk r_type_wk h_type_wk t_local e_local) as family.
  change (derivable Sigma (j_tm (shape ++ Gamma)
    (shifted_readback first (wk 2 W) (wk 2 X) (wk 2 B) (wk 2 p) (wk 2 b) (wk 2 f)
      (wk 2 l) (wk 2 r) (wk 2 h) (var 1) (var 0))
    (readback_type (wk 2 W) (wk 2 X) (wk 2 B) (wk 2 p) (wk 2 b) (wk 2 f)))) in family.
  rewrite <- shift_P in family.
  assert (motive : derivable Sigma (j_ty (shape ++ Gamma) Q)).
  { unfold Q. apply equality_type_formation_at_last_gap; try assumption.
    exact (Logic.proj2 (term_presupposition _ _ _ _ checked family)). }
  destruct (shifted_readback_point_typed _ _ first _ _ _ _ _ _ _ _ _ checked
    W_type X_type B_type p_type b_type f_type l_type r_type h_type) as [point point_type].
  rewrite <- specialize_Q.
  eexists. apply (equality_point_elimination_typed Sigma Gamma true 1 A src t e Q point); try assumption.
  - eapply derive; [apply r_side|constructor]. unfold Q, eqT. discriminate.
  - unfold eq_point_data. rewrite specialize_Q. exact point_type.
Qed.
End PointElimination.
