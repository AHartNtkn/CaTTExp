(* Native cube posting agrees with equality action of the open square posting. *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ConeSubstitution ContractionReflexivity ContractionReflexivityTyping
  DiagonalPathSubstitution DiagonalRetractionPasting EqualityActionComputation EqualityPathTransport
  EqualityPointElimination EqualityTelescopeFormation PasteSubstitution PostCubeReflexivity PostUnaryCube PostUnaryEqComparison
  Presupposition RenamingInduction RenamingSound RenamingSyntax RenamingSubstitution ResultTypeFormation SourceSubstitution
  SquareResultCongruence TermFormation TypedRenaming.
Import ListNotations.
Local Opaque thenm postc glue pull_sg cone_beta.

Lemma mapT_weakening_substitution n x y :
  sub_ty (fun i => var (n+i)) (mapT x y) = mapT (wk n x) (wk n y).
Proof.
  change (mapT (sub (fun i => var (n+i)) x) (sub (fun i => var (n+i)) y) = mapT (wk n x) (wk n y)).
  now rewrite <- !wk_as_sub.
Qed.
Section Typing.
Context (W X B p a b l r : tm).
Local Definition U := eqq W X a b l r.
Local Definition K := eqq W B (thenm W X B a p) (thenm W X B b p)
  (DiagonalRetractionPasting.post W X B a b p l) (DiagonalRetractionPasting.post W X B a b p r).
Local Definition image t := term (post_unary_eq_comparison W X B a b l r t p).
Definition post_square_body :=
  term (post_unary_eq_comparison (wk 1 W) (wk 1 X) (wk 1 B) (wk 1 a) (wk 1 b) (wk 1 l) (wk 1 r) (var 0) (wk 1 p)).
Local Definition native x y c := term (post_unary_cube W X B a b l r x y c p).
Local Definition action x y c := square_result_congruence 1 U K post_square_body x y c.
Definition post_cube_as_congruence_type x y c := eqT (eqT K (image x) (image y)) (native x y c) (action x y c).
Lemma post_cube_as_congruence_type_expansion x y c :
  post_cube_as_congruence_type x y c =
    eqT (eqT K (image x) (image y)) (native x y c)
      (square_result_congruence 1 U K post_square_body x y c).
Proof. reflexivity. Qed.

Local Definition identity x := reflT U x.
Local Definition center x := equality_path_rebase false 1 (eqT K (image x) (image x))
  (native x x (identity x)) (reflT K (image x)) (action x x (identity x))
  (post_cube_reflexivity W X B p a b l r x) (constant_result_congruence_beta 1 U K post_square_body x).

Lemma post_square_body_at x : post_square_body[! [x]] = image x.
Proof.
  unfold post_square_body,image. rewrite post_square_term_substitution.
  now rewrite !(SourceSubstitution.subst_args_cancel_wk [x]).
Qed.

Local Lemma native_action rho x y c :
  sub rho (native x y c) =
  term (post_unary_cube (sub rho W) (sub rho X) (sub rho B) (sub rho a) (sub rho b)
    (sub rho l) (sub rho r) (sub rho x) (sub rho y) (sub rho c) (sub rho p)).
Proof. exact (f_equal term (post_unary_cube_substitution rho W X B a b l r x y c p)). Qed.

Local Lemma body_action rho :
  sub (up_sub 1 rho) post_square_body =
  term (post_unary_eq_comparison (wk 1 (sub rho W)) (wk 1 (sub rho X)) (wk 1 (sub rho B))
    (wk 1 (sub rho a)) (wk 1 (sub rho b)) (wk 1 (sub rho l)) (wk 1 (sub rho r)) (var 0) (wk 1 (sub rho p))).
Proof. unfold post_square_body. now rewrite post_square_term_substitution, !sub_wk_ambient. Qed.

Section Derive.
Context (Sigma : list opaque) (Gamma : list ty).
Context (checked : definitions_ok Sigma)
  (W_type : derivable Sigma (j_tm Gamma W star)) (X_type : derivable Sigma (j_tm Gamma X star))
  (B_type : derivable Sigma (j_tm Gamma B star)) (p_type : derivable Sigma (j_tm Gamma p (mapT X B)))
  (a_type : derivable Sigma (j_tm Gamma a (mapT W X))) (b_type : derivable Sigma (j_tm Gamma b (mapT W X)))
  (l_type : derivable Sigma (j_tm Gamma l (eqm W X a b))) (r_type : derivable Sigma (j_tm Gamma r (eqm W X a b))).

Local Lemma image_type x : derivable Sigma (j_tm Gamma x U) -> derivable Sigma (j_tm Gamma (image x) K).
Proof.
  intros H. pose proof (post_unary_eq_comparison_typed Sigma Gamma W X B a b l r x p
    checked W_type X_type B_type p_type a_type b_type l_type r_type H) as P.
  cbn zeta in P. now rewrite post_unary_eq_comparison_type in P.
Qed.
Local Lemma native_type x y c :
  derivable Sigma (j_tm Gamma x U) -> derivable Sigma (j_tm Gamma y U) ->
  derivable Sigma (j_tm Gamma c (eqT U x y)) ->
  derivable Sigma (j_tm Gamma (native x y c) (eqT K (image x) (image y))).
Proof.
  intros Hx Hy Hc. pose proof (post_unary_cube_typed Sigma Gamma W X B a b l r x y c p
    checked W_type X_type B_type p_type a_type b_type l_type r_type Hx Hy Hc) as P.
  cbn zeta in P. now rewrite post_unary_cube_type,post_unary_eq_comparison_type in P.
Qed.

Lemma post_square_body_typed :
  derivable Sigma (j_ty Gamma U) ->
  derivable Sigma (j_tm (U :: Gamma) post_square_body (wk_ty 1 K)).
Proof.
  intros U_type.
  assert (frame : derivable Sigma (j_ctx (U :: Gamma))) by now apply reflexivity_context_extend.
  pose proof (weaken_typed_term_aligned _ _ [U] _ _ checked frame W_type) as W1.
  pose proof (weaken_typed_term_aligned _ _ [U] _ _ checked frame X_type) as X1.
  pose proof (weaken_typed_term_aligned _ _ [U] _ _ checked frame B_type) as B1.
  pose proof (weaken_typed_term_aligned _ _ [U] _ _ checked frame p_type) as p1.
  pose proof (weaken_typed_term_aligned _ _ [U] _ _ checked frame a_type) as a1.
  pose proof (weaken_typed_term_aligned _ _ [U] _ _ checked frame b_type) as b1.
  pose proof (weaken_typed_term_aligned _ _ [U] _ _ checked frame l_type) as l1.
  pose proof (weaken_typed_term_aligned _ _ [U] _ _ checked frame r_type) as r1.
  pose proof (variable_derivable Sigma (U :: Gamma) 0 U frame eq_refl) as var1.
  cbn [length] in W1,X1,B1,p1,a1,b1,l1,r1.
  unfold wk_ty in p1,a1,b1,l1,r1,var1. rewrite !ren_ty_as_sub in p1,a1,b1,l1,r1,var1.
  rewrite !subst_eqm, <- !wk_as_sub in l1,r1.
  unfold U in var1. rewrite subst_eqq, <- !wk_as_sub in var1.
  rewrite mapT_weakening_substitution in p1,a1,b1.
  pose proof (post_unary_eq_comparison_typed Sigma (U :: Gamma) (wk 1 W) (wk 1 X) (wk 1 B)
    (wk 1 a) (wk 1 b) (wk 1 l) (wk 1 r) (var 0) (wk 1 p)
    checked W1 X1 B1 p1 a1 b1 l1 r1 var1) as P.
  cbn zeta in P. rewrite post_unary_eq_comparison_type in P.
  unfold wk_ty,K,DiagonalRetractionPasting.post. rewrite ren_ty_as_sub, subst_eqq,!subst_thenm,!DiagonalPathSubstitution.post_equation_substitution, <- !wk_as_sub.
  exact P.
Qed.

Local Lemma post_square_action_typed x y c :
  derivable Sigma (j_tm Gamma x U) -> derivable Sigma (j_tm Gamma y U) ->
  derivable Sigma (j_tm Gamma c (eqT U x y)) ->
  derivable Sigma (j_tm Gamma (action x y c) (eqT K (image x) (image y))).
Proof.
  intros Hx Hy Hc.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked Hx)) as U_type.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked (image_type _ Hx))) as K_type.
  assert (gap : derivable Sigma (j_side (s_gap Eq 1 U)))
    by (eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]).
  change (derivable Sigma (j_tm Gamma c (cell Eq 1 U x y))) in Hc.
  pose proof (constant_result_congruence_typed Sigma Gamma 1 U K post_square_body x y c
    checked U_type K_type gap (fun z => formed_higher_reflexivity_typed _ _ _ _ _ _ z K_type)
    (post_square_body_typed U_type) Hx Hy Hc) as act.
  now rewrite !post_square_body_at in act.
Qed.

Local Lemma comparison_formed x y c :
  derivable Sigma (j_tm Gamma x U) -> derivable Sigma (j_tm Gamma y U) ->
  derivable Sigma (j_tm Gamma c (eqT U x y)) ->
  derivable Sigma (j_ty Gamma (post_cube_as_congruence_type x y c)).
Proof.
  intros Hx Hy Hc. unfold post_cube_as_congruence_type.
  pose proof (native_type _ _ _ Hx Hy Hc) as actual.
  apply equality_type_formation_at_last_gap.
  - exact (Logic.proj2 (term_presupposition _ _ _ _ checked actual)).
  - exact actual.
  - now apply post_square_action_typed.
Qed.

Local Lemma center_typed x :
  derivable Sigma (j_tm Gamma x U) ->
  derivable Sigma (j_tm Gamma (center x) (post_cube_as_congruence_type x x (identity x))).
Proof.
  intros Hx.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked Hx)) as U_type.
  pose proof (image_type _ Hx) as ix.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked ix)) as K_type.
  pose proof (formed_higher_reflexivity_typed _ _ _ _ _ _ _ U_type Hx) as id_type.
  pose proof (native_type x x (identity x) Hx Hx id_type) as native_id.
  pose proof (formed_higher_reflexivity_typed _ _ _ _ _ _ _ K_type ix) as id_image.
  assert (gap : derivable Sigma (j_side (s_gap Eq 1 U)))
    by (eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]).
  change (derivable Sigma (j_tm Gamma (refl (inverse_hom 1 U) x) (cell Eq 1 U x x))) in id_type.
  pose proof (constant_result_congruence_typed Sigma Gamma 1 U K post_square_body x x (identity x)
    checked U_type K_type gap (fun z => formed_higher_reflexivity_typed _ _ _ _ _ _ z K_type)
    (post_square_body_typed U_type) Hx Hx id_type) as act.
  pose proof (constant_result_congruence_beta_from_typed _ _ _ _ _ _ _ _ _ _ act) as congruence_beta.
  pose proof (post_cube_reflexivity_typed Sigma Gamma W X B p a b l r x
    W_type X_type B_type p_type a_type b_type l_type r_type Hx) as native_beta.
  rewrite !post_square_body_at in act,congruence_beta.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked native_id)) as span_type.
  assert (span_gap : derivable Sigma (j_side (s_gap Eq 1 (eqT K (image x) (image x)))))
    by (eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]).
  unfold center,post_cube_as_congruence_type.
  apply equality_path_rebase_typed; eassumption.
Qed.
End Derive.
End Typing.

Local Lemma comparison_action rho W X B p a b l r x y c :
  sub_ty rho (post_cube_as_congruence_type W X B p a b l r x y c) =
  post_cube_as_congruence_type (sub rho W) (sub rho X) (sub rho B) (sub rho p) (sub rho a) (sub rho b)
    (sub rho l) (sub rho r) (sub rho x) (sub rho y) (sub rho c).
Proof.
  unfold post_cube_as_congruence_type,action,U,K,image,DiagonalRetractionPasting.post.
  now rewrite !subst_eqT, native_action, constant_result_congruence_substitution, body_action,
    !subst_eqq,!subst_thenm,!DiagonalPathSubstitution.post_equation_substitution,!post_square_term_substitution.
Qed.

Section Eliminate.
Context (W X B p a b l r x : tm).
Local Definition T := U W X a b l r.
Local Definition E := [eq_point_type true 1 T x;T].
Local Definition motive :=
  post_cube_as_congruence_type (wk 2 W) (wk 2 X) (wk 2 B) (wk 2 p) (wk 2 a) (wk 2 b) (wk 2 l) (wk 2 r)
    (wk 2 x) (var 1) (var 0).
Definition post_cube_as_congruence y c :=
  con (ordinary_motive (ePt true 1 T x)) motive (center W X B p a b l r x) [c;y].

Local Lemma motive_at y c : motive[^ [c;y]] = post_cube_as_congruence_type W X B p a b l r x y c.
Proof.
  unfold motive. rewrite comparison_action.
  now rewrite !(SourceSubstitution.subst_args_cancel_wk [c;y]).
Qed.

Theorem post_cube_as_congruence_typed Sigma Gamma y c :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) ->
  derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma B star) ->
  derivable Sigma (j_tm Gamma p (mapT X B)) ->
  derivable Sigma (j_tm Gamma a (mapT W X)) ->
  derivable Sigma (j_tm Gamma b (mapT W X)) ->
  derivable Sigma (j_tm Gamma l (eqm W X a b)) ->
  derivable Sigma (j_tm Gamma r (eqm W X a b)) ->
  derivable Sigma (j_tm Gamma x T) ->
  derivable Sigma (j_tm Gamma y T) ->
  derivable Sigma (j_tm Gamma c (eqT T x y)) ->
  derivable Sigma (j_tm Gamma (post_cube_as_congruence y c) (post_cube_as_congruence_type W X B p a b l r x y c)).
Proof.
  intros checked W_type X_type B_type p_type a_type b_type l_type r_type x_type y_type c_type.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked x_type)) as T_type.
  assert (gap : derivable Sigma (j_side (s_gap Eq 1 T)))
    by (eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]).
  change (derivable Sigma (j_tm Gamma c (cell Eq 1 T x y))) in c_type.
  pose proof (equality_point_argument_action Sigma Gamma true 1 T x y c checked T_type x_type gap y_type c_type)
    as [frame _].
  change (derivable Sigma (j_ctx (E ++ Gamma))) in frame.
  pose proof (weaken_typed_term_aligned _ _ E _ _ checked frame W_type) as W'.
  pose proof (weaken_typed_term_aligned _ _ E _ _ checked frame X_type) as X'.
  pose proof (weaken_typed_term_aligned _ _ E _ _ checked frame B_type) as B'.
  pose proof (weaken_typed_term_aligned _ _ E _ _ checked frame p_type) as p'.
  pose proof (weaken_typed_term_aligned _ _ E _ _ checked frame a_type) as a'.
  pose proof (weaken_typed_term_aligned _ _ E _ _ checked frame b_type) as b'.
  pose proof (weaken_typed_term_aligned _ _ E _ _ checked frame l_type) as l'.
  pose proof (weaken_typed_term_aligned _ _ E _ _ checked frame r_type) as r'.
  pose proof (weaken_typed_term_aligned _ _ E _ _ checked frame x_type) as x'.
  pose proof (variable_derivable Sigma (E ++ Gamma) 1 T frame eq_refl) as y'.
  pose proof (variable_derivable Sigma (E ++ Gamma) 0 (eq_point_type true 1 T x) frame eq_refl) as c'.
  change (derivable Sigma (j_tm (E ++ Gamma) (var 1) (wk_ty 2 T))) in y'.
  change (derivable Sigma (j_tm (E ++ Gamma) (var 0)
    (cell Eq 1 (wk_ty 1 (wk_ty 1 T)) (wk 1 (wk 1 x)) (var 1)))) in c'.
  rewrite wk_ty_plus,wk_add in c'.
  cbn [E length] in W',X',B',p',a',b',l',r',x'.
  unfold wk_ty in p',a',b',l',r',x',y',c'.
  rewrite !ren_ty_as_sub in p',a',b',l',r',x',y',c'.
  rewrite !subst_eqm, <- !wk_as_sub in l',r'.
  unfold T,U in x',y',c'. rewrite !subst_eqq, <- !wk_as_sub in x',y',c'.
  rewrite mapT_weakening_substitution in p',a',b'.
  assert (M : derivable Sigma (j_ty (E ++ Gamma) motive)).
  { unfold motive. apply comparison_formed; assumption. }
  assert (guard : derivable Sigma (j_side (s_cells motive)))
    by (eapply derive; [apply r_side|constructor]; discriminate).
  assert (point : derivable Sigma (j_tm Gamma (center W X B p a b l r x) (motive[^ eq_point_data 1 T x]))).
  { unfold eq_point_data. rewrite motive_at. now apply center_typed. }
  unfold post_cube_as_congruence. rewrite <- motive_at.
  now apply equality_point_elimination_typed.
Qed.
End Eliminate.
