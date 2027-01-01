(* Associativity and prefix congruence for compositions of square comparisons. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CoherenceSound ContractionReflexivityTyping Presupposition
  CubeComposition DiagonalPathComparison PullbackConeComparison ResultTypeFormation RunSound SubstitutionJudgment TermFormation.
From CaTTExp.Facts Require Import PullbackSquarePastingLaws.
Import ListNotations.
Local Abbreviation v := var.
Definition compose_square := PullbackConeComparison.square_chain.
Local Ltac check_template Sigma Gamma D C args W_type :=
  change (derivable Sigma (j_tm Gamma (coh D C args) (C[^ args])));
  apply (checked_pasting_coherence Sigma Gamma D C args 30 24);
  [vm_compute; reflexivity | vm_compute; reflexivity |];
  repeat (apply arguments_ext_iff; split; [|assumption]);
  apply arguments_empty_iff; exact (@term_context _ _ _ _ W_type).

Local Definition assoc_parameters :=
  [star;star;mapT (v 0) (v 1);mapT (v 0) (v 1);
   eqm (v 0) (v 1) (v 2) (v 3);eqm (v 0) (v 1) (v 2) (v 3);
   eqm (v 0) (v 1) (v 2) (v 3);eqm (v 0) (v 1) (v 2) (v 3);
   eqq (v 0) (v 1) (v 2) (v 3) (v 4) (v 5);
   eqq (v 0) (v 1) (v 2) (v 3) (v 5) (v 6);
   eqq (v 0) (v 1) (v 2) (v 3) (v 6) (v 7)].
Local Definition assoc_type W B a b x y z w e f g :=
  eqT (eqq W B a b x w)
    (compose_square W B a b x z w (compose_square W B a b x y z e f) g)
    (compose_square W B a b x y w e (compose_square W B a b y z w f g)).
Definition square_assoc W B a b x y z w e f g :=
  gencoh assoc_parameters (assoc_type (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) (v 9) (v 10))
    [W;B;a;b;x;y;z;w;e;f;g].
Theorem square_assoc_typed Sigma Gamma W B a b x y z w e f g :
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma B star) ->
  derivable Sigma (j_tm Gamma a (mapT W B)) -> derivable Sigma (j_tm Gamma b (mapT W B)) ->
  derivable Sigma (j_tm Gamma x (eqm W B a b)) -> derivable Sigma (j_tm Gamma y (eqm W B a b)) ->
  derivable Sigma (j_tm Gamma z (eqm W B a b)) -> derivable Sigma (j_tm Gamma w (eqm W B a b)) ->
  derivable Sigma (j_tm Gamma e (eqq W B a b x y)) -> derivable Sigma (j_tm Gamma f (eqq W B a b y z)) ->
  derivable Sigma (j_tm Gamma g (eqq W B a b z w)) ->
  derivable Sigma (j_tm Gamma (square_assoc W B a b x y z w e f g) (assoc_type W B a b x y z w e f g)).
Proof.
  intros W_type B_type a_type b_type x_type y_type z_type w_type e_type f_type g_type.
  set (D := tel_ctx assoc_parameters).
  set (C := assoc_type (v 10) (v 9) (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0)).
  set (args := [g;f;e;w;z;y;x;b;a;B;W]).
  check_template Sigma Gamma D C args W_type.
Qed.

Local Definition prepend_parameters :=
  [star;star;mapT (v 0) (v 1);mapT (v 0) (v 1);
   eqm (v 0) (v 1) (v 2) (v 3);eqm (v 0) (v 1) (v 2) (v 3);eqm (v 0) (v 1) (v 2) (v 3);
   eqq (v 0) (v 1) (v 2) (v 3) (v 4) (v 5);
   eqq (v 0) (v 1) (v 2) (v 3) (v 5) (v 6);eqq (v 0) (v 1) (v 2) (v 3) (v 5) (v 6);
   eqT (eqq (v 0) (v 1) (v 2) (v 3) (v 5) (v 6)) (v 8) (v 9)].
Local Definition prepend_type W B a b x y z L e f :=
  eqT (eqq W B a b x z) (compose_square W B a b x y z L e) (compose_square W B a b x y z L f).
Definition cube_prepend W B a b x y z L e f h :=
  gencoh prepend_parameters
    (prepend_type (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) (v 9))
    [W;B;a;b;x;y;z;L;e;f;h].
Theorem cube_prepend_typed Sigma Gamma W B a b x y z L e f h :
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma B star) ->
  derivable Sigma (j_tm Gamma a (mapT W B)) -> derivable Sigma (j_tm Gamma b (mapT W B)) ->
  derivable Sigma (j_tm Gamma x (eqm W B a b)) -> derivable Sigma (j_tm Gamma y (eqm W B a b)) ->
  derivable Sigma (j_tm Gamma z (eqm W B a b)) ->
  derivable Sigma (j_tm Gamma L (eqq W B a b x y)) ->
  derivable Sigma (j_tm Gamma e (eqq W B a b y z)) -> derivable Sigma (j_tm Gamma f (eqq W B a b y z)) ->
  derivable Sigma (j_tm Gamma h (eqT (eqq W B a b y z) e f)) ->
  derivable Sigma (j_tm Gamma (cube_prepend W B a b x y z L e f h) (prepend_type W B a b x y z L e f)).
Proof.
  intros W_type B_type a_type b_type x_type y_type z_type L_type e_type f_type h_type.
  set (D := tel_ctx prepend_parameters).
  set (C := prepend_type (v 10) (v 9) (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 2) (v 1)).
  set (args := [h;f;e;L;z;y;x;b;a;B;W]).
  check_template Sigma Gamma D C args W_type.
Qed.

Local Definition unprepend_parameters := firstn 9 prepend_parameters.
Local Definition unprepend_type W B a b x y z L e :=
  eqT (eqq W B a b y z)
    (compose_square W B a b y x z (reverse_path_comparison W B a b x y L)
      (compose_square W B a b x y z L e)) e.
Local Definition unprepend W B a b x y z L e :=
  gencoh unprepend_parameters
    (unprepend_type (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8))
    [W;B;a;b;x;y;z;L;e].
Local Lemma unprepend_typed Sigma Gamma W B a b x y z L e :
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma B star) ->
  derivable Sigma (j_tm Gamma a (mapT W B)) -> derivable Sigma (j_tm Gamma b (mapT W B)) ->
  derivable Sigma (j_tm Gamma x (eqm W B a b)) -> derivable Sigma (j_tm Gamma y (eqm W B a b)) ->
  derivable Sigma (j_tm Gamma z (eqm W B a b)) ->
  derivable Sigma (j_tm Gamma L (eqq W B a b x y)) ->
  derivable Sigma (j_tm Gamma e (eqq W B a b y z)) ->
  derivable Sigma (j_tm Gamma (unprepend W B a b x y z L e) (unprepend_type W B a b x y z L e)).
Proof.
  intros W_type B_type a_type b_type x_type y_type z_type L_type e_type.
  set (D := tel_ctx unprepend_parameters).
  set (C := unprepend_type (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0)).
  set (args := [e;L;z;y;x;b;a;B;W]).
  check_template Sigma Gamma D C args W_type.
Qed.

Local Ltac endpoints checked h lhs rhs :=
  destruct (typed_cell_endpoints _ _ _ _ _ _ _
    (Logic.proj2 (term_presupposition _ _ _ _ checked h))) as [lhs rhs].
Theorem cube_cancel_prefix Sigma Gamma W B a b x y z L e f h :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma B star) ->
  derivable Sigma (j_tm Gamma a (mapT W B)) -> derivable Sigma (j_tm Gamma b (mapT W B)) ->
  derivable Sigma (j_tm Gamma x (eqm W B a b)) -> derivable Sigma (j_tm Gamma y (eqm W B a b)) ->
  derivable Sigma (j_tm Gamma z (eqm W B a b)) ->
  derivable Sigma (j_tm Gamma L (eqq W B a b x y)) ->
  derivable Sigma (j_tm Gamma e (eqq W B a b y z)) -> derivable Sigma (j_tm Gamma f (eqq W B a b y z)) ->
  derivable Sigma (j_tm Gamma h (prepend_type W B a b x y z L e f)) ->
  exists result, derivable Sigma (j_tm Gamma result (eqT (eqq W B a b y z) e f)).
Proof.
  intros checked W_type B_type a_type b_type x_type y_type z_type L_type e_type f_type h_type.
  unfold prepend_type in h_type.
  endpoints checked h_type left_type right_type.
  pose proof (reverse_path_comparison_typed _ _ _ _ _ _ _ _ _
    W_type B_type a_type b_type x_type y_type L_type) as rev.
  pose proof (cube_prepend_typed _ _ _ _ _ _ _ _ _ _ _ _ _ W_type B_type a_type b_type
    y_type x_type z_type rev left_type right_type h_type) as lift.
  unfold prepend_type in lift.
  endpoints checked lift lifted_left lifted_right.
  pose proof (unprepend_typed _ _ _ _ _ _ _ _ _ _ _ W_type B_type a_type b_type
    x_type y_type z_type L_type e_type) as cancel_e.
  pose proof (unprepend_typed _ _ _ _ _ _ _ _ _ _ _ W_type B_type a_type b_type
    x_type y_type z_type L_type f_type) as cancel_f.
  pose proof (cube_reverse_typed _ _ _ _ _ _ _ _ _ _ _ W_type B_type a_type b_type
    y_type z_type lifted_left e_type cancel_e) as start.
  pose proof (cube_chain_typed _ _ _ _ _ _ _ _ _ _ _ _ _ W_type B_type a_type b_type
    y_type z_type e_type lifted_left lifted_right start lift) as middle.
  eexists. exact (cube_chain_typed _ _ _ _ _ _ _ _ _ _ _ _ _ W_type B_type a_type b_type
    y_type z_type e_type lifted_right f_type middle cancel_f).
Qed.

Local Definition conjugate_parameters :=
  [star;star;mapT (v 0) (v 1);mapT (v 0) (v 1);
   eqm (v 0) (v 1) (v 2) (v 3);eqm (v 0) (v 1) (v 2) (v 3);
   eqm (v 0) (v 1) (v 2) (v 3);eqm (v 0) (v 1) (v 2) (v 3);
   eqq (v 0) (v 1) (v 2) (v 3) (v 4) (v 5);
   eqq (v 0) (v 1) (v 2) (v 3) (v 6) (v 7);
   eqq (v 0) (v 1) (v 2) (v 3) (v 5) (v 7)].
Local Definition conjugate_type W B a b x X y Y L R f :=
  let conjugate := compose_square W B a b x X y L
    (compose_square W B a b X Y y f (reverse_path_comparison W B a b y Y R)) in
  eqT (eqq W B a b x Y)
    (compose_square W B a b x y Y conjugate R)
    (compose_square W B a b x X Y L f).
Definition square_conjugate_comparison W B a b x X y Y L R f :=
  gencoh conjugate_parameters
    (conjugate_type (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) (v 9) (v 10))
    [W;B;a;b;x;X;y;Y;L;R;f].
Theorem square_conjugate_comparison_typed Sigma Gamma W B a b x X y Y L R f :
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma B star) ->
  derivable Sigma (j_tm Gamma a (mapT W B)) -> derivable Sigma (j_tm Gamma b (mapT W B)) ->
  derivable Sigma (j_tm Gamma x (eqm W B a b)) -> derivable Sigma (j_tm Gamma X (eqm W B a b)) ->
  derivable Sigma (j_tm Gamma y (eqm W B a b)) -> derivable Sigma (j_tm Gamma Y (eqm W B a b)) ->
  derivable Sigma (j_tm Gamma L (eqq W B a b x X)) -> derivable Sigma (j_tm Gamma R (eqq W B a b y Y)) ->
  derivable Sigma (j_tm Gamma f (eqq W B a b X Y)) ->
  derivable Sigma (j_tm Gamma (square_conjugate_comparison W B a b x X y Y L R f)
    (conjugate_type W B a b x X y Y L R f)).
Proof.
  intros W_type B_type a_type b_type x_type X_type y_type Y_type L_type R_type f_type.
  set (D := tel_ctx conjugate_parameters).
  set (C := conjugate_type (v 10) (v 9) (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0)).
  set (args := [f;R;L;Y;y;X;x;b;a;B;W]).
  check_template Sigma Gamma D C args W_type.
Qed.

Local Definition unappend_parameters :=
  [star;star;mapT (v 0) (v 1);mapT (v 0) (v 1);
   eqm (v 0) (v 1) (v 2) (v 3);eqm (v 0) (v 1) (v 2) (v 3);eqm (v 0) (v 1) (v 2) (v 3);
   eqq (v 0) (v 1) (v 2) (v 3) (v 5) (v 6);
   eqq (v 0) (v 1) (v 2) (v 3) (v 4) (v 5)].
Local Definition unappend_type W B a b x y z R e :=
  eqT (eqq W B a b x y)
    (compose_square W B a b x z y (compose_square W B a b x y z e R)
      (reverse_path_comparison W B a b y z R)) e.
Local Definition unappend W B a b x y z R e :=
  gencoh unappend_parameters
    (unappend_type (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8))
    [W;B;a;b;x;y;z;R;e].
Local Lemma unappend_typed Sigma Gamma W B a b x y z R e :
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma B star) ->
  derivable Sigma (j_tm Gamma a (mapT W B)) -> derivable Sigma (j_tm Gamma b (mapT W B)) ->
  derivable Sigma (j_tm Gamma x (eqm W B a b)) -> derivable Sigma (j_tm Gamma y (eqm W B a b)) ->
  derivable Sigma (j_tm Gamma z (eqm W B a b)) ->
  derivable Sigma (j_tm Gamma R (eqq W B a b y z)) ->
  derivable Sigma (j_tm Gamma e (eqq W B a b x y)) ->
  derivable Sigma (j_tm Gamma (unappend W B a b x y z R e) (unappend_type W B a b x y z R e)).
Proof.
  intros W_type B_type a_type b_type x_type y_type z_type R_type e_type.
  set (D := tel_ctx unappend_parameters).
  set (C := unappend_type (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0)).
  set (args := [e;R;z;y;x;b;a;B;W]).
  check_template Sigma Gamma D C args W_type.
Qed.
Theorem cube_cancel_suffix Sigma Gamma W B a b x y z R e f h :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma B star) ->
  derivable Sigma (j_tm Gamma a (mapT W B)) -> derivable Sigma (j_tm Gamma b (mapT W B)) ->
  derivable Sigma (j_tm Gamma x (eqm W B a b)) -> derivable Sigma (j_tm Gamma y (eqm W B a b)) ->
  derivable Sigma (j_tm Gamma z (eqm W B a b)) ->
  derivable Sigma (j_tm Gamma R (eqq W B a b y z)) ->
  derivable Sigma (j_tm Gamma e (eqq W B a b x y)) -> derivable Sigma (j_tm Gamma f (eqq W B a b x y)) ->
  derivable Sigma (j_tm Gamma h (cube_append_type W B a b x y z R e f)) ->
  exists result, derivable Sigma (j_tm Gamma result (eqT (eqq W B a b x y) e f)).
Proof.
  intros checked W_type B_type a_type b_type x_type y_type z_type R_type e_type f_type h_type.
  unfold cube_append_type in h_type.
  endpoints checked h_type left_type right_type.
  pose proof (reverse_path_comparison_typed _ _ _ _ _ _ _ _ _
    W_type B_type a_type b_type y_type z_type R_type) as rev.
  pose proof (cube_append_typed _ _ _ _ _ _ _ _ _ _ _ _ _ W_type B_type a_type b_type
    x_type z_type y_type rev left_type right_type h_type) as lift.
  unfold cube_append_type in lift.
  endpoints checked lift lifted_left lifted_right.
  pose proof (unappend_typed _ _ _ _ _ _ _ _ _ _ _ W_type B_type a_type b_type
    x_type y_type z_type R_type e_type) as cancel_e.
  pose proof (unappend_typed _ _ _ _ _ _ _ _ _ _ _ W_type B_type a_type b_type
    x_type y_type z_type R_type f_type) as cancel_f.
  pose proof (cube_reverse_typed _ _ _ _ _ _ _ _ _ _ _ W_type B_type a_type b_type
    x_type y_type lifted_left e_type cancel_e) as start.
  pose proof (cube_chain_typed _ _ _ _ _ _ _ _ _ _ _ _ _ W_type B_type a_type b_type
    x_type y_type e_type lifted_left lifted_right start lift) as middle.
  eexists. exact (cube_chain_typed _ _ _ _ _ _ _ _ _ _ _ _ _ W_type B_type a_type b_type
    x_type y_type e_type lifted_right f_type middle cancel_f).
Qed.
