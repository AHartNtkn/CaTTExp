(* Compare the normalized base squares of two paths from comparison fields. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CoherenceSound CommonStartReflexiveComparison ContractionReflexivityTyping DiagonalPathComparison
  DiagonalRetractionPasting PostUnaryEqComparison Presupposition PullbackConeComparison
  RunSound SubstitutionJudgment TermFormation EqualityTelescopeFormation ResultTypeFormation
  ProductProjectionTyping SphereBridgeTyping PullbackFormation RelativeZeroBaseComparison
  RelativeZeroFieldTransport RelativeZeroInnerTransport RelativeZeroOverTransport RelativeZeroProjectionBeta NamedTermSubstitution ConeSubstitution PasteSubstitution DiagonalPathSubstitution.
Import ListNotations.
Local Abbreviation v := var.
Local Definition post := DiagonalRetractionPasting.post.
Local Definition chain := PullbackConeComparison.square_chain.
Local Definition sent W X B p a b u w e :=
  term (post_unary_eq_comparison W X B a b u w e p).
Local Definition eta_type W X B p a b u w e lambda :=
  eqT (eqq W B (thenm W X B a p) (thenm W X B b p)
    (post W X B a b p u) (post W X B a b p w))
    (sent W X B p a b u w e) lambda.

Definition compare_other_leg W X a b u w x y e_k e_z beta :=
  chain W X a b w u y (reverse_path_comparison W X a b u w e_k)
    (chain W X a b u x y beta e_z).

Local Definition square_type W X B p a b u w x y e_k e_z beta lambda_k lambda_z :=
  let A := thenm W X B a p in let C := thenm W X B b p in
  let U := post W X B a b p u in let V := post W X B a b p w in
  let M := post W X B a b p x in let N := post W X B a b p y in
  let other := compare_other_leg W X a b u w x y e_k e_z beta in
  eqT (eqq W B A C U N)
    (chain W B A C U V N lambda_k (sent W X B p a b w y other))
    (chain W B A C U M N (sent W X B p a b u x beta) lambda_z).

Local Definition parameters :=
  [star;star;star;mapT (v 1) (v 2);mapT (v 0) (v 1);mapT (v 0) (v 1);
   eqm (v 0) (v 1) (v 4) (v 5);eqm (v 0) (v 1) (v 4) (v 5);
   eqm (v 0) (v 1) (v 4) (v 5);eqm (v 0) (v 1) (v 4) (v 5);
   eqq (v 0) (v 1) (v 4) (v 5) (v 6) (v 7);
   eqq (v 0) (v 1) (v 4) (v 5) (v 8) (v 9);
   eqq (v 0) (v 1) (v 4) (v 5) (v 6) (v 8);
   eqq (v 0) (v 2) (thenm (v 0) (v 1) (v 2) (v 4) (v 3)) (thenm (v 0) (v 1) (v 2) (v 5) (v 3))
     (post (v 0) (v 1) (v 2) (v 4) (v 5) (v 3) (v 6)) (post (v 0) (v 1) (v 2) (v 4) (v 5) (v 3) (v 7));
   eqq (v 0) (v 2) (thenm (v 0) (v 1) (v 2) (v 4) (v 3)) (thenm (v 0) (v 1) (v 2) (v 5) (v 3))
     (post (v 0) (v 1) (v 2) (v 4) (v 5) (v 3) (v 8)) (post (v 0) (v 1) (v 2) (v 4) (v 5) (v 3) (v 9));
   eta_type (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 10) (v 13);
   eta_type (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 8) (v 9) (v 11) (v 14)].
Local Definition square_context :=
  eta_type (v 15) (v 14) (v 13) (v 12) (v 11) (v 10) (v 7) (v 6) (v 4) (v 1) ::
  eta_type (v 14) (v 13) (v 12) (v 11) (v 10) (v 9) (v 8) (v 7) (v 4) (v 1) ::
  tel_ctx (firstn 15 parameters).

Local Definition square_template_type :=
  square_type (v 16) (v 15) (v 14) (v 13) (v 12) (v 11) (v 10)
    (v 9) (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 2).

Definition compare_normalized_squares W X B p a b u w x y e_k e_z beta lambda_k lambda_z eta_k eta_z :=
  coh square_context square_template_type
    [eta_z;eta_k;lambda_z;lambda_k;beta;e_z;e_k;y;x;w;u;b;a;p;B;X;W].

Local Definition sub_chain := CommonStartReflexiveComparison.sub_square_chain.
Local Definition sub_rev := CommonStartReflexiveComparison.sub_reverse_comparison.
Local Definition sub_post := DiagonalPathSubstitution.post_equation_substitution.

Local Lemma sub_sent f W X B p a b u w e :
  sub f (sent W X B p a b u w e) =
  sent (sub f W) (sub f X) (sub f B) (sub f p) (sub f a) (sub f b) (sub f u) (sub f w) (sub f e).
Proof.
  unfold sent.
  change (term (sub_cel f (post_unary_eq_comparison W X B a b u w e p)) =
    term (post_unary_eq_comparison (sub f W) (sub f X) (sub f B)
      (sub f a) (sub f b) (sub f u) (sub f w) (sub f e) (sub f p))).
  now rewrite post_unary_eq_comparison_substitution.
Qed.

Local Lemma sub_square f W X B p a b u w x y e_k e_z beta lambda_k lambda_z :
  sub_ty f (square_type W X B p a b u w x y e_k e_z beta lambda_k lambda_z) =
  square_type (sub f W) (sub f X) (sub f B) (sub f p) (sub f a) (sub f b) (sub f u) (sub f w)
    (sub f x) (sub f y) (sub f e_k) (sub f e_z) (sub f beta) (sub f lambda_k) (sub f lambda_z).
Proof.
  unfold square_type; cbv zeta.
  rewrite subst_eqT, subst_eqq, !sub_chain, !sub_sent.
  unfold compare_other_leg.
  rewrite !sub_chain, sub_rev.
  unfold post, DiagonalRetractionPasting.post. now rewrite !sub_post, !subst_thenm.
Qed.

Local Lemma empty_context : derivable [] (j_ctx []).
Proof. eapply derive; [apply r_empty|constructor]. Qed.

Local Lemma square_type_formed Sigma Gamma W X B p a b u w x y e_k e_z beta lambda_k lambda_z :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma B star) -> derivable Sigma (j_tm Gamma p (mapT X B)) ->
  derivable Sigma (j_tm Gamma a (mapT W X)) -> derivable Sigma (j_tm Gamma b (mapT W X)) ->
  derivable Sigma (j_tm Gamma u (eqm W X a b)) -> derivable Sigma (j_tm Gamma w (eqm W X a b)) ->
  derivable Sigma (j_tm Gamma x (eqm W X a b)) -> derivable Sigma (j_tm Gamma y (eqm W X a b)) ->
  derivable Sigma (j_tm Gamma e_k (eqq W X a b u w)) -> derivable Sigma (j_tm Gamma e_z (eqq W X a b x y)) ->
  derivable Sigma (j_tm Gamma beta (eqq W X a b u x)) ->
  derivable Sigma (j_tm Gamma lambda_k (eqq W B (thenm W X B a p) (thenm W X B b p)
    (post W X B a b p u) (post W X B a b p w))) ->
  derivable Sigma (j_tm Gamma lambda_z (eqq W B (thenm W X B a p) (thenm W X B b p)
    (post W X B a b p x) (post W X B a b p y))) ->
  derivable Sigma (j_ty Gamma (square_type W X B p a b u w x y e_k e_z beta lambda_k lambda_z)).
Proof.
  intros checked W_type X_type B_type p_type a_type b_type u_type w_type x_type y_type
    e_k_type e_z_type beta_type lambda_k_type lambda_z_type.
  pose proof (thenm_typed _ _ _ _ _ _ _ W_type X_type B_type a_type p_type) as A_type.
  pose proof (thenm_typed _ _ _ _ _ _ _ W_type X_type B_type b_type p_type) as C_type.
  pose proof (sphere_post_equation_typed _ _ _ _ _ _ _ _ _ checked W_type X_type B_type
    a_type b_type u_type p_type) as U_type.
  pose proof (sphere_post_equation_typed _ _ _ _ _ _ _ _ _ checked W_type X_type B_type
    a_type b_type w_type p_type) as V_type.
  pose proof (sphere_post_equation_typed _ _ _ _ _ _ _ _ _ checked W_type X_type B_type
    a_type b_type x_type p_type) as M_type.
  pose proof (sphere_post_equation_typed _ _ _ _ _ _ _ _ _ checked W_type X_type B_type
    a_type b_type y_type p_type) as N_type.
  pose proof (reverse_path_comparison_typed _ _ _ _ _ _ _ _ _
    W_type X_type a_type b_type u_type w_type e_k_type) as rev.
  pose proof (PullbackConeComparison.square_chain_typed _ _ _ _ _ _ _ _ _ _ _
    W_type X_type a_type b_type u_type x_type y_type beta_type e_z_type) as next.
  pose proof (PullbackConeComparison.square_chain_typed _ _ _ _ _ _ _ _ _ _ _
    W_type X_type a_type b_type w_type u_type y_type rev next) as other.
  pose proof (post_unary_eq_comparison_typed _ _ _ _ _ _ _ _ _ _ _ checked
    W_type X_type B_type p_type a_type b_type w_type y_type other) as other_post.
  pose proof (post_unary_eq_comparison_typed _ _ _ _ _ _ _ _ _ _ _ checked
    W_type X_type B_type p_type a_type b_type u_type x_type beta_type) as beta_post.
  cbv zeta in other_post, beta_post.
  rewrite post_unary_eq_comparison_type in other_post, beta_post.
  pose proof (PullbackConeComparison.square_chain_typed _ _ _ _ _ _ _ _ _ _ _
    W_type B_type A_type C_type U_type V_type N_type lambda_k_type other_post) as lhs.
  pose proof (PullbackConeComparison.square_chain_typed _ _ _ _ _ _ _ _ _ _ _
    W_type B_type A_type C_type U_type M_type N_type beta_post lambda_z_type) as rhs.
  unfold square_type. cbv zeta.
  eapply equality_type_formation_at_last_gap.
  - exact (Logic.proj2 (term_presupposition _ _ _ _ checked lhs)).
  - exact lhs.
  - exact rhs.
Qed.

Local Lemma sub_eta f W X B p a b u w e lambda :
  sub_ty f (eta_type W X B p a b u w e lambda) =
  eta_type (sub f W) (sub f X) (sub f B) (sub f p) (sub f a) (sub f b)
    (sub f u) (sub f w) (sub f e) (sub f lambda).
Proof.
  unfold eta_type, post, DiagonalRetractionPasting.post.
  now rewrite subst_eqT, subst_eqq, sub_sent, !sub_post, !subst_thenm.
Qed.
Local Opaque post_unary_eq_comparison compare_other_leg.
Theorem compare_normalized_squares_typed Sigma Gamma W X B p a b u w x y e_k e_z beta lambda_k lambda_z eta_k eta_z :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma B star) -> derivable Sigma (j_tm Gamma p (mapT X B)) ->
  derivable Sigma (j_tm Gamma a (mapT W X)) -> derivable Sigma (j_tm Gamma b (mapT W X)) ->
  derivable Sigma (j_tm Gamma u (eqm W X a b)) -> derivable Sigma (j_tm Gamma w (eqm W X a b)) ->
  derivable Sigma (j_tm Gamma x (eqm W X a b)) -> derivable Sigma (j_tm Gamma y (eqm W X a b)) ->
  derivable Sigma (j_tm Gamma e_k (eqq W X a b u w)) -> derivable Sigma (j_tm Gamma e_z (eqq W X a b x y)) ->
  derivable Sigma (j_tm Gamma beta (eqq W X a b u x)) ->
  derivable Sigma (j_tm Gamma lambda_k (eqq W B (thenm W X B a p) (thenm W X B b p)
    (post W X B a b p u) (post W X B a b p w))) ->
  derivable Sigma (j_tm Gamma lambda_z (eqq W B (thenm W X B a p) (thenm W X B b p)
    (post W X B a b p x) (post W X B a b p y))) ->
  derivable Sigma (j_tm Gamma eta_k (eta_type W X B p a b u w e_k lambda_k)) ->
  derivable Sigma (j_tm Gamma eta_z (eta_type W X B p a b x y e_z lambda_z)) ->
  derivable Sigma (j_tm Gamma (compare_normalized_squares W X B p a b u w x y e_k e_z beta lambda_k lambda_z eta_k eta_z)
    (square_type W X B p a b u w x y e_k e_z beta lambda_k lambda_z)).
Proof.
  intros checked W_type X_type B_type p_type a_type b_type u_type w_type x_type y_type
    e_k_type e_z_type beta_type lambda_k_type lambda_z_type eta_k_type eta_z_type.
  set (D := square_context).
  set (C := square_type (v 16) (v 15) (v 14) (v 13) (v 12) (v 11) (v 10)
    (v 9) (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 2)).
  set (args := [eta_z;eta_k;lambda_z;lambda_k;beta;e_z;e_k;y;x;w;u;b;a;p;B;X;W]).
  assert (formed : derivable Sigma (j_ty D C)).
  { unfold C. apply square_type_formed; [exact checked|..].
    all: change Sigma with ([] ++ Sigma); apply derivable_registry_extension;
      apply (run_sound [] 24 [] _ empty_context); vm_compute; reflexivity. }
  unfold compare_normalized_squares.
  replace (square_type W X B p a b u w x y e_k e_z beta lambda_k lambda_z)
    with (square_template_type[^ args]).
  2: unfold square_template_type; rewrite sub_square; reflexivity.
  apply reflexivity_apply_coherence; [exact formed|apply (coherent_b_sound 32); vm_compute; reflexivity|].
  apply substitution_iff. split; [exact (type_context _ _ _ formed)|].
  unfold args.
  apply arguments_ext_iff. split.
  2: change (derivable Sigma (j_tm Gamma eta_z
    (sub_ty (at_ [eta_k;lambda_z;lambda_k;beta;e_z;e_k;y;x;w;u;b;a;p;B;X;W])
      (eta_type (v 15) (v 14) (v 13) (v 12) (v 11) (v 10) (v 7) (v 6) (v 4) (v 1))))).
  2: rewrite sub_eta; exact eta_z_type.
  apply arguments_ext_iff. split.
  2: change (derivable Sigma (j_tm Gamma eta_k
    (sub_ty (at_ [lambda_z;lambda_k;beta;e_z;e_k;y;x;w;u;b;a;p;B;X;W])
      (eta_type (v 14) (v 13) (v 12) (v 11) (v 10) (v 9) (v 8) (v 7) (v 4) (v 1))))).
  2: rewrite sub_eta; exact eta_k_type.
  repeat (apply arguments_ext_iff; split; [|assumption]).
  apply arguments_empty_iff. exact (term_context _ _ _ _ W_type).
Qed.

Local Transparent compare_other_leg.
Theorem relative_zero_reconstructed_normalized_square Sigma Gamma W X B p a b z e eta :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma B star) -> derivable Sigma (j_tm Gamma p (mapT X B)) ->
  derivable Sigma (j_tm Gamma a (mapT W X)) -> derivable Sigma (j_tm Gamma b (mapT W X)) ->
  let D := pull X X B p p in let d := diagonal X B p in
  derivable Sigma (j_tm Gamma z (eqm W D (thenm W X D a d) (thenm W X D b d))) ->
  derivable Sigma (j_tm Gamma e (relative_zero_field_type W X B p a b z)) ->
  derivable Sigma (j_tm Gamma eta (relative_zero_over_type W X B p a b z e)) ->
  let x := relative_zero_first_path W X B p a b z in
  let y := relative_zero_second_path W X B p a b z in
  let k := post W X D a b d x in
  let u := relative_zero_first_path W X B p a b k in
  let w := relative_zero_second_path W X B p a b k in
  exists beta other square,
    derivable Sigma (j_tm Gamma beta (eqq W X a b u x)) /\
    derivable Sigma (j_tm Gamma other (eqq W X a b w y)) /\
    let A := thenm W X B a p in let C := thenm W X B b p in
    let U := post W X B a b p u in let V := post W X B a b p w in
    let M := post W X B a b p x in let N := post W X B a b p y in
    derivable Sigma (j_tm Gamma square
       (eqT (eqq W B A C U N)
         (chain W B A C U V N (relative_zero_base_comparison W X B p a b k) (sent W X B p a b w y other))
         (chain W B A C U M N (sent W X B p a b u x beta) (relative_zero_base_comparison W X B p a b z)))).
Proof.
  intros checked W_type X_type B_type p_type a_type b_type D d z_type e_type eta_type' x y k u w.
  destruct (relative_zero_base_comparison_typed _ _ _ _ _ _ _ _ _
    checked W_type X_type B_type p_type a_type b_type z_type) as [x_type [y_type lambda_z_type]].
  fold x in x_type. fold y in y_type.
  pose proof (pull_typed _ _ _ _ _ _ _ checked X_type X_type B_type p_type p_type) as D_type.
  pose proof (diagonal_typed _ _ _ _ _ checked X_type B_type p_type) as d_type.
  pose proof (sphere_post_equation_typed _ _ _ _ _ _ _ _ _ checked
    W_type X_type D_type a_type b_type x_type d_type) as k_type.
  fold D d k in k_type.
  destruct (relative_zero_base_comparison_typed _ _ _ _ _ _ _ _ _
    checked W_type X_type B_type p_type a_type b_type k_type) as [u_type [w_type lambda_k_type]].
  fold u in u_type. fold w in w_type.
  destruct (relative_zero_fields_from_carrier_path W X B p a Sigma Gamma b x
    checked W_type X_type B_type p_type a_type b_type x_type) as (e_k & eta_k & e_k_type & eta_k_type).
  destruct (normalized_projection_of_posted_path true W X B p a Sigma Gamma b x
    checked W_type X_type B_type p_type a_type b_type x_type) as [beta beta_type].
  pose proof (reverse_path_comparison_typed _ _ _ _ _ _ _ _ _
    W_type X_type a_type b_type u_type w_type e_k_type) as rev.
  pose proof (PullbackConeComparison.square_chain_typed _ _ _ _ _ _ _ _ _ _ _
    W_type X_type a_type b_type u_type x_type y_type beta_type e_type) as next.
  pose proof (PullbackConeComparison.square_chain_typed _ _ _ _ _ _ _ _ _ _ _
    W_type X_type a_type b_type w_type u_type y_type rev next) as other.
  unfold relative_zero_over_type in eta_k_type, eta_type'. cbv zeta in eta_k_type, eta_type'.
  rewrite post_unary_eq_comparison_type in eta_k_type, eta_type'.
  pose proof (compare_normalized_squares_typed _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    checked W_type X_type B_type p_type a_type b_type u_type w_type x_type y_type
    e_k_type e_type beta_type lambda_k_type lambda_z_type eta_k_type eta_type') as compare.
  exists beta, (compare_other_leg W X a b u w x y e_k e beta).
  eexists. exact (conj beta_type (conj other compare)).
Qed.
