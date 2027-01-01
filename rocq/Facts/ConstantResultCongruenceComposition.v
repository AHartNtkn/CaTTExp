(* Congruence of a composition of open constant-result terms. *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ConeSubstitution ConstantResultComposition ConstantResultPathChange
  ContractionReflexivity ContractionReflexivityTyping EqualityActionComputation EqualityCongruenceTyping
  EqualityPathTransport EqualityPointElimination EqualityTelescopeFormation Presupposition RenamingInduction
  RenamingSound RenamingSyntax RenamingSubstitution ResultTypeFormation SourceSubstitution SimultaneousWhiskDiskTyping
  SquareResultCongruence SubstitutionJudgment TypedRenaming.
Import ListNotations.

Section Compare.
Context (g : nat) (A0 B0 C0 : ty) (a a' b b' c c' F G x : tm).
Local Definition A := cell Eq g A0 a a'.
Local Definition B := cell Eq g B0 b b'.
Local Definition C := cell Eq g C0 c c'.
Local Definition composite := compose_open_terms F G.
Local Definition inner_image t := G[! [t]].
Local Definition outer_image t := F[! [inner_image t]].
Local Definition inner_action y q := square_result_congruence g A B G x y q.
Local Definition iterated_action y q :=
  square_result_congruence g B C F (inner_image x) (inner_image y) (inner_action y q).
Local Definition composite_action y q := square_result_congruence g A C composite x y q.
Local Definition range_at y := eqT C (outer_image x) (outer_image y).
Local Definition comparison_at y q := eqT (range_at y) (composite_action y q) (iterated_action y q).
Local Definition idx := refl (inverse_hom g A) x.
Local Definition id_inner := refl (inverse_hom g B) (inner_image x).
Local Definition id_outer := reflT C (outer_image x).
Local Definition middle := square_result_congruence g B C F (inner_image x) (inner_image x) id_inner.
Local Definition inner_beta := constant_result_congruence_beta g A B G x.
Local Definition right_begin :=
  constant_result_path_change g B C (inner_image x) (inner_image x) F (inner_action x idx) id_inner inner_beta.
Local Definition right_end := constant_result_congruence_beta g B C F (inner_image x).
Local Definition right_beta :=
  equality_path_rebase true g (range_at x) (iterated_action x idx) middle id_outer right_begin right_end.
Local Definition center :=
  equality_path_rebase false g (range_at x) (composite_action x idx) id_outer (iterated_action x idx)
    (constant_result_congruence_beta g A C composite x) right_beta.

Local Lemma comparison_formed Sigma Gamma y q :
  definitions_ok Sigma ->
  derivable Sigma (j_ty Gamma A) ->
  derivable Sigma (j_ty Gamma B) ->
  derivable Sigma (j_ty Gamma C) ->
  derivable Sigma (j_tm Gamma x A) ->
  derivable Sigma (j_tm Gamma y A) ->
  derivable Sigma (j_tm Gamma q (cell Eq g A x y)) ->
  derivable Sigma (j_tm (A :: Gamma) G (wk_ty 1 B)) ->
  derivable Sigma (j_tm (B :: Gamma) F (wk_ty 1 C)) ->
  derivable Sigma (j_ty Gamma (comparison_at y q)).
Proof.
  intros checked A_type B_type C_type x_type y_type q_type G_type F_type.
  assert (A_gap : derivable Sigma (j_side (s_gap Eq g A)))
    by (eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]).
  assert (B_gap : derivable Sigma (j_side (s_gap Eq g B)))
    by (eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]).
  assert (image_type : forall t, derivable Sigma (j_tm Gamma t A) -> derivable Sigma (j_tm Gamma (inner_image t) B)).
  { intros t t_type. assert (args : derivable Sigma (j_args Gamma [t] [A])).
    { apply arguments_ext_iff. split.
      - apply arguments_empty_iff. exact (term_context Sigma Gamma t A t_type).
      - now rewrite EqualityCongruenceTyping.substitute_empty_type. }
    pose proof (EqualityCongruenceTyping.relative_term_substitution Sigma Gamma [A] [t] G _
      checked args G_type) as applied.
    now rewrite EqualityPointElimination.substitute_at_one_weakening in applied. }
  pose proof (constant_result_congruence_typed Sigma Gamma g A B G x y q checked A_type B_type A_gap
    (fun t => formed_higher_reflexivity_typed _ _ _ _ _ _ t B_type) G_type x_type y_type q_type) as step.
  change (derivable Sigma (j_tm Gamma (inner_action y q) (eqT B (inner_image x) (inner_image y)))) in step.
  rewrite (formed_higher_equality_type Sigma Gamma g B0 b b' _ _ B_type) in step.
  pose proof (constant_result_congruence_typed Sigma Gamma g B C F (inner_image x) (inner_image y) (inner_action y q)
    checked B_type C_type B_gap (fun t => formed_higher_reflexivity_typed _ _ _ _ _ _ t C_type)
    F_type (image_type _ x_type) (image_type _ y_type) step) as second.
  pose proof (compose_open_terms_typed Sigma Gamma A B C F G checked F_type G_type) as G_F_type.
  pose proof (constant_result_congruence_typed Sigma Gamma g A C composite x y q checked A_type C_type A_gap
    (fun t => formed_higher_reflexivity_typed _ _ _ _ _ _ t C_type) G_F_type x_type y_type q_type) as first.
  unfold composite in first. rewrite !compose_open_terms_instance in first.
  unfold comparison_at,range_at,outer_image,inner_image.
  apply equality_type_formation_at_last_gap; [|exact first|exact second].
  exact (Logic.proj2 (term_presupposition _ _ _ _ checked second)).
Qed.

Local Lemma center_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_ty Gamma A) ->
  derivable Sigma (j_ty Gamma B) ->
  derivable Sigma (j_ty Gamma C) ->
  derivable Sigma (j_tm Gamma x A) ->
  derivable Sigma (j_tm (A :: Gamma) G (wk_ty 1 B)) ->
  derivable Sigma (j_tm (B :: Gamma) F (wk_ty 1 C)) ->
  derivable Sigma (j_tm Gamma center (comparison_at x idx)).
Proof.
  intros checked A_type B_type C_type x_type G_type F_type.
  assert (A_gap : derivable Sigma (j_side (s_gap Eq g A)))
    by (eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]).
  assert (B_gap : derivable Sigma (j_side (s_gap Eq g B)))
    by (eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]).
  assert (A_at : derivable Sigma (j_ty Gamma (cell Eq g A x x))).
  { apply reflexivity_cell_formation; try assumption. now apply derivable_side_holds in A_gap. }
  pose proof (refl_at_typed Sigma Gamma g A x x A_at) as id_type.
  pose proof (constant_body_instance Sigma Gamma A B G x checked G_type x_type) as inner_type.
  pose proof (constant_body_instance Sigma Gamma B C F (inner_image x) checked F_type inner_type) as outer_type.
  pose proof (constant_result_congruence_typed Sigma Gamma g A B G x x idx checked A_type B_type A_gap
    (fun t => formed_higher_reflexivity_typed _ _ _ _ _ _ t B_type) G_type x_type x_type id_type) as inner.
  pose proof (constant_result_congruence_beta_from_typed _ _ _ _ _ _ _ _ _ _ inner) as beta_inner.
  assert (B_shape : forall t t', eqT B t t' = cell Eq g B t t')
    by (intros; exact (formed_higher_equality_type Sigma Gamma g B0 b b' _ _ B_type)).
  assert (B_refl : forall t, reflT B t = refl (inverse_hom g B) t).
  { intro t. unfold B,reflT,inverse_hom,last_gap. cbn [view with_face set_gap faces]. now destruct (faces (view B0)). }
  change (derivable Sigma (j_tm Gamma (inner_action x idx) (eqT B (inner_image x) (inner_image x)))) in inner.
  change (derivable Sigma (j_tm Gamma inner_beta
    (eqT (eqT B (inner_image x) (inner_image x)) (inner_action x idx) (reflT B (inner_image x))))) in beta_inner.
  rewrite B_shape,B_refl in beta_inner. rewrite B_shape in inner.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked inner)) as B_at.
  pose proof (refl_at_typed Sigma Gamma g B (inner_image x) (inner_image x) B_at) as id_inner_type.
  pose proof (constant_result_congruence_typed Sigma Gamma g B C F (inner_image x) (inner_image x) (inner_action x idx)
    checked B_type C_type B_gap (fun t => formed_higher_reflexivity_typed _ _ _ _ _ _ t C_type)
    F_type inner_type inner_type inner) as iterated_type.
  pose proof (constant_result_congruence_typed Sigma Gamma g B C F (inner_image x) (inner_image x) id_inner
    checked B_type C_type B_gap (fun t => formed_higher_reflexivity_typed _ _ _ _ _ _ t C_type)
    F_type inner_type inner_type id_inner_type) as middle_type.
  pose proof (constant_result_congruence_beta_from_typed _ _ _ _ _ _ _ _ _ _ middle_type) as beta_outer.
  pose proof (compose_open_terms_typed Sigma Gamma A B C F G checked F_type G_type) as composite_type.
  pose proof (constant_result_congruence_typed Sigma Gamma g A C composite x x idx
    checked A_type C_type A_gap (fun t => formed_higher_reflexivity_typed _ _ _ _ _ _ t C_type)
    composite_type x_type x_type id_type) as applied_type.
  pose proof (constant_result_congruence_beta_from_typed _ _ _ _ _ _ _ _ _ _ applied_type) as beta_comp.
  assert (C_shape : forall t t', eqT C t t' = cell Eq g C t t')
    by (intros; exact (formed_higher_equality_type Sigma Gamma g C0 c c' _ _ C_type)).
  assert (C_refl_shift : forall t, derivable Sigma (j_tm (cell Eq g B (inner_image x) (inner_image x) :: Gamma) t (wk_ty 1 C)) ->
    derivable Sigma (j_tm (cell Eq g B (inner_image x) (inner_image x) :: Gamma)
      (reflT (wk_ty 1 C) t) (eqT (wk_ty 1 C) t t))).
  { intros t t_type.
    assert (C_typed : derivable Sigma (j_ty (cell Eq g B (inner_image x) (inner_image x) :: Gamma) (wk_ty 1 C)))
      by exact (Logic.proj2 (term_presupposition _ _ _ _ checked t_type)).
    unfold wk_ty,C in *. eapply formed_higher_reflexivity_typed; eassumption. }
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked iterated_type)) as range_type.
  assert (range_shape : forall t t', eqT (range_at x) t t' = cell Eq g (range_at x) t t').
  { intros. unfold range_at. rewrite C_shape.
    eapply formed_higher_equality_type. rewrite C_shape in range_type. exact range_type. }
  assert (range_gap : derivable Sigma (j_side (s_gap Eq g (range_at x)))).
  { unfold range_at. rewrite C_shape. eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]. }
  assert (range_refl : forall t, derivable Sigma (j_tm Gamma t (range_at x)) ->
    derivable Sigma (j_tm Gamma (reflT (range_at x) t) (eqT (range_at x) t t))).
  { intros t t_type. unfold range_at in *. rewrite C_shape in *.
    eapply formed_higher_reflexivity_typed; eassumption. }
  pose proof (constant_result_path_change_typed g B C (inner_image x) (inner_image x) F Sigma Gamma
    (inner_action x idx) id_inner inner_beta checked B_type C_type B_gap
    (fun t => formed_higher_reflexivity_typed _ _ _ _ _ _ t C_type) C_refl_shift range_refl
    F_type inner_type inner_type inner id_inner_type beta_inner) as right_first.
  assert (id_outer_type : derivable Sigma (j_tm Gamma id_outer (range_at x))).
  { exact (formed_higher_reflexivity_typed _ _ _ _ _ _ _ C_type outer_type). }
  change (derivable Sigma (j_tm Gamma (composite_action x idx)
    (eqT C (composite[! [x]]) (composite[! [x]])))) in applied_type.
  change (derivable Sigma (j_tm Gamma (constant_result_congruence_beta g A C composite x)
    (eqT (eqT C (composite[! [x]]) (composite[! [x]])) (composite_action x idx) (reflT C (composite[! [x]]))))) in beta_comp.
  unfold composite in applied_type,beta_comp. rewrite !compose_open_terms_instance in applied_type,beta_comp.
  change (derivable Sigma (j_tm Gamma right_begin (eqT (range_at x) (iterated_action x idx) middle))) in right_first.
  change (derivable Sigma (j_tm Gamma right_end (eqT (range_at x) middle id_outer))) in beta_outer.
  change (derivable Sigma (j_tm Gamma (constant_result_congruence_beta g A C composite x)
    (eqT (range_at x) (composite_action x idx) id_outer))) in beta_comp.
  unfold center,right_beta,comparison_at. rewrite range_shape in right_first,beta_outer,beta_comp |- *.
  eapply equality_path_rebase_typed; try eassumption.
  eapply equality_path_rebase_typed; eassumption.
Qed.
End Compare.

Local Lemma comparison_action rho g A0 B0 C0 a a' b b' c c' F G x y q :
  sub_ty rho (comparison_at g A0 B0 C0 a a' b b' c c' F G x y q) =
  comparison_at g (sub_ty rho A0) (sub_ty rho B0) (sub_ty rho C0)
    (sub rho a) (sub rho a') (sub rho b) (sub rho b') (sub rho c) (sub rho c')
    (sub (up_sub 1 rho) F) (sub (up_sub 1 rho) G) (sub rho x) (sub rho y) (sub rho q).
Proof.
  unfold comparison_at,range_at,outer_image,inner_image,composite_action,iterated_action,inner_action,composite,A,B,C.
  assert (cell_action : forall T u v, sub_ty rho (cell Eq g T u v) =
    cell Eq g (sub_ty rho T) (sub rho u) (sub rho v)) by reflexivity.
  rewrite !subst_eqT, !constant_result_congruence_substitution, !cell_action,
    compose_open_terms_substitution, !SourceSubstitution.subst_instantiated_source.
  unfold inner_image, sub_args. cbn [map length]. now rewrite !SourceSubstitution.subst_instantiated_source.
Qed.

Section Eliminate.
Context (g : nat) (A0 B0 C0 : ty) (a a' b b' c c' F G x : tm).
Local Definition T := cell Eq g A0 a a'.
Local Definition U := cell Eq g B0 b b'.
Local Definition V := cell Eq g C0 c c'.
Local Definition E := [eq_point_type true g T x;T].
Local Definition lift F0 := sub (up_sub 1 (fun i => var (2+i))) F0.
Local Definition motive :=
  comparison_at g (wk_ty 2 A0) (wk_ty 2 B0) (wk_ty 2 C0)
    (wk 2 a) (wk 2 a') (wk 2 b) (wk 2 b') (wk 2 c) (wk 2 c')
    (lift F) (lift G) (wk 2 x) (var 1) (var 0).
Definition constant_result_congruence_composition y q :=
  con (ordinary_motive (ePt true g T x)) motive (center g A0 B0 C0 a a' b b' c c' F G x) [q;y].

Local Lemma motive_at y q : motive[^ [q;y]] = comparison_at g A0 B0 C0 a a' b b' c c' F G x y q.
Proof.
  unfold motive. rewrite comparison_action.
  assert (drop_type : forall X, (wk_ty 2 X)[^ [q;y]] = X).
  { intro X. unfold wk_ty. rewrite ren_ty_as_sub. transitivity (sub_ty var X).
    - apply sub_ty_comp. intro i. exact (SourceSubstitution.subst_args_cancel_wk [q;y] (var i)).
    - apply sub_ty_identity. intro i. reflexivity. }
  assert (drop_open : forall t, sub (up_sub 1 (at_ [q;y])) (lift t) = t).
  { intro t. unfold lift. transitivity (sub (up_sub 1 var) t).
    - apply sub_tm_comp, up_sub_comp. intro i. exact (SourceSubstitution.subst_args_cancel_wk [q;y] (var i)).
    - apply sub_tm_identity,up_sub_identity. intros i; reflexivity. }
  now rewrite !drop_type,!drop_open,!(SourceSubstitution.subst_args_cancel_wk [q;y]).
Qed.

Theorem constant_result_congruence_composition_typed Sigma Gamma y q :
  definitions_ok Sigma ->
  derivable Sigma (j_ty Gamma T) ->
  derivable Sigma (j_ty Gamma U) ->
  derivable Sigma (j_ty Gamma V) ->
  derivable Sigma (j_tm Gamma x T) ->
  derivable Sigma (j_tm Gamma y T) ->
  derivable Sigma (j_tm Gamma q (cell Eq g T x y)) ->
  derivable Sigma (j_tm (T :: Gamma) G (wk_ty 1 U)) ->
  derivable Sigma (j_tm (U :: Gamma) F (wk_ty 1 V)) ->
  derivable Sigma (j_tm Gamma (constant_result_congruence_composition y q)
    (comparison_at g A0 B0 C0 a a' b b' c c' F G x y q)).
Proof.
  intros checked T_type U_type V_type x_type y_type q_type G_type F_type.
  assert (gap : derivable Sigma (j_side (s_gap Eq g T)))
    by (eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]).
  pose proof (equality_point_argument_action Sigma Gamma true g T x y q
    checked T_type x_type gap y_type q_type) as [frame _].
  change (derivable Sigma (j_ctx (E ++ Gamma))) in frame.
  pose proof (weaken_typed_term_aligned _ _ E _ _ checked frame x_type) as x'.
  pose proof (variable_derivable Sigma (E ++ Gamma) 1 T frame eq_refl) as y'.
  pose proof (variable_derivable Sigma (E ++ Gamma) 0 (eq_point_type true g T x) frame eq_refl) as q'.
  change (derivable Sigma (j_tm (E ++ Gamma) (var 1) (wk_ty 2 T))) in y'.
  change (derivable Sigma (j_tm (E ++ Gamma) (var 0)
    (cell Eq g (wk_ty 1 (wk_ty 1 T)) (wk 1 (wk 1 x)) (var 1)))) in q'.
  rewrite (wk_ty_plus 1 1 T), (wk_add 1 1 x) in q'.
  pose proof (constant_body_weaken_under_input Sigma Gamma E T U G checked frame G_type) as G'.
  pose proof (constant_body_weaken_under_input Sigma Gamma E U V F checked frame F_type) as F'.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked y')) as T'.
  pose proof (SimultaneousWhiskDiskTyping.weaken_type_checked Sigma Gamma E U checked frame U_type) as U'.
  pose proof (SimultaneousWhiskDiskTyping.weaken_type_checked Sigma Gamma E V checked frame V_type) as V'.
  assert (M : derivable Sigma (j_ty (E ++ Gamma) motive)).
  { unfold motive. apply comparison_formed; assumption. }
  assert (guard : derivable Sigma (j_side (s_cells motive)))
    by (eapply derive; [apply r_side|constructor]; discriminate).
  assert (at_center : derivable Sigma (j_tm Gamma (center g A0 B0 C0 a a' b b' c c' F G x) (motive[^ eq_point_data g T x]))).
  { unfold eq_point_data. rewrite motive_at. now apply center_typed. }
  unfold constant_result_congruence_composition. rewrite <- motive_at.
  now apply equality_point_elimination_typed.
Qed.
End Eliminate.
