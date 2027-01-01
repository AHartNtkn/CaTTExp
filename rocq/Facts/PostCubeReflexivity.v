(* Native unary posting preserves reflexivity of equality squares. *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ConeSubstitution DiagonalPathSubstitution DiagonalRetractionPasting
  PasteSubstitution PostUnaryCube PostUnaryEqComparison Presupposition
  PullbackSquarePastingLaws RenamingSyntax SubstitutionJudgment.
Import ListNotations.
Local Opaque thenm postc glue pull_sg.
Local Abbreviation v := var.

Local Definition post_cube W X B p a b x y e f c :=
  term (post_unary_cube W X B a b x y e f c p).

Local Lemma post_cube_substitution rho W X B p a b x y e f c :
  sub rho (post_cube W X B p a b x y e f c) =
  post_cube (sub rho W) (sub rho X) (sub rho B) (sub rho p) (sub rho a) (sub rho b)
    (sub rho x) (sub rho y) (sub rho e) (sub rho f) (sub rho c).
Proof.
  exact (f_equal term (post_unary_cube_substitution rho W X B a b x y e f c p)).
Qed.

Local Definition parameters :=
  [star; star; star; mapT (v 1) (v 2); mapT (v 0) (v 1); mapT (v 0) (v 1);
   eqm (v 0) (v 1) (v 4) (v 5); eqm (v 0) (v 1) (v 4) (v 5);
   eqq (v 0) (v 1) (v 4) (v 5) (v 6) (v 7)].

Definition post_cube_reflexivity_type W X B p a b x y e :=
  let A := eqq W X a b x y in
  let xp := DiagonalRetractionPasting.post W X B a b p x in
  let yp := DiagonalRetractionPasting.post W X B a b p y in
  let A' := eqq W B (thenm W X B a p) (thenm W X B b p) xp yp in
  let ep := term (post_unary_eq_comparison W X B a b x y e p) in
  eqT (eqT A' ep ep) (post_cube W X B p a b x y e e (reflT A e)) (reflT A' ep).

Lemma post_square_term_substitution rho W X B p a b x y e :
  sub rho (term (post_unary_eq_comparison W X B a b x y e p)) =
  term (post_unary_eq_comparison (sub rho W) (sub rho X) (sub rho B) (sub rho a) (sub rho b)
    (sub rho x) (sub rho y) (sub rho e) (sub rho p)).
Proof.
  exact (f_equal term (post_unary_eq_comparison_substitution rho W X B a b x y e p)).
Qed.

Lemma post_cube_reflexivity_type_substitution rho W X B p a b x y e :
  sub_ty rho (post_cube_reflexivity_type W X B p a b x y e) =
  post_cube_reflexivity_type (sub rho W) (sub rho X) (sub rho B) (sub rho p) (sub rho a) (sub rho b)
    (sub rho x) (sub rho y) (sub rho e).
Proof.
  unfold post_cube_reflexivity_type. cbv zeta.
  unfold DiagonalRetractionPasting.post.
  now rewrite !subst_eqT, !subst_reflT, !subst_eqq, !subst_thenm,
    !post_square_term_substitution, post_cube_substitution, !subst_reflT, !subst_eqq,
    !DiagonalPathSubstitution.post_equation_substitution.
Qed.

Definition post_cube_reflexivity W X B p a b x y e :=
  gencoh parameters
    (post_cube_reflexivity_type (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8))
    [W;X;B;p;a;b;x;y;e].

Theorem post_cube_reflexivity_typed Sigma Gamma W X B p a b x y e :
  derivable Sigma (j_tm Gamma W star) ->
  derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma B star) ->
  derivable Sigma (j_tm Gamma p (mapT X B)) ->
  derivable Sigma (j_tm Gamma a (mapT W X)) ->
  derivable Sigma (j_tm Gamma b (mapT W X)) ->
  derivable Sigma (j_tm Gamma x (eqm W X a b)) ->
  derivable Sigma (j_tm Gamma y (eqm W X a b)) ->
  derivable Sigma (j_tm Gamma e (eqq W X a b x y)) ->
  derivable Sigma (j_tm Gamma (post_cube_reflexivity W X B p a b x y e)
    (post_cube_reflexivity_type W X B p a b x y e)).
Proof.
  intros W_type X_type B_type p_type a_type b_type x_type y_type e_type.
  set (D := tel_ctx parameters).
  set (T := post_cube_reflexivity_type (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0)).
  set (args := [e;y;x;b;a;p;B;X;W]).
  assert (specialize : T[^ args] = post_cube_reflexivity_type W X B p a b x y e).
  { unfold T. rewrite post_cube_reflexivity_type_substitution. reflexivity. }
  rewrite <- specialize.
  unfold post_cube_reflexivity, gencoh.
  change (derivable Sigma (j_tm Gamma
    (coh D (lower_ty 9 (post_cube_reflexivity_type (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8))) args)
    (T[^ args]))).
  unfold lower_ty. rewrite ren_ty_as_sub, post_cube_reflexivity_type_substitution.
  change (derivable Sigma (j_tm Gamma (coh D T args) (T[^ args]))).
  apply (PullbackSquarePastingLaws.checked_pasting_coherence Sigma Gamma D T args 42 28).
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - repeat (apply arguments_ext_iff; split; [|assumption]).
    apply arguments_empty_iff. exact (term_context _ _ _ _ W_type).
Qed.
