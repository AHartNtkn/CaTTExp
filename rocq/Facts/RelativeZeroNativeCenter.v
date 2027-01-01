(* Transport the second comparison field by posting the first-field beta. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ConeSubstitution DiagonalPathSubstitution PasteSubstitution DiagonalRetractionPasting EqualityPathTransport EqualityPointElimination EqualityTransportDifference
  PostUnaryCube PostUnaryEqComparison PullbackFormation RelativeZeroBaseComparison RelativeZeroFieldTransport
  RelativeZeroOverSubstitution RelativeZeroOverTransport ResultTypeFormation Presupposition.
Import ListNotations.
Local Opaque thenm postc glue pull_sg cone_beta.

Section Center.
Context (W X B p a b z e r : tm).
Local Definition D := pull X X B p p.
Local Definition d := diagonal X B p.
Local Definition A := eqm W D (thenm W X D a d) (thenm W X D b d).
Local Definition first_path := relative_zero_first_path W X B p a b z.
Local Definition second_path := relative_zero_second_path W X B p a b z.
Local Definition first0 :=
  relative_zero_field_transport W X B p a b z z (reflT A z) e.
Local Definition beta := relative_zero_field_transport_beta W X B p a b z e.
Local Definition post := fun t => post_unary_eq_comparison W X B a b first_path second_path t p.
Local Definition K :=
  eqq W B (thenm W X B a p) (thenm W X B b p)
    (DiagonalRetractionPasting.post W X B a b p first_path)
    (DiagonalRetractionPasting.post W X B a b p second_path).
Local Lemma native_posted_type t : ty_of (hom_of (post t)) = K.
Proof. unfold post, K. apply post_unary_eq_comparison_type. Qed.
Local Definition base := relative_zero_base_comparison W X B p a b z.
Local Definition in_base := term (post_unary_cube W X B a b first_path second_path first0 e beta p).

Local Lemma posted_beta_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) ->
  derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma B star) ->
  derivable Sigma (j_tm Gamma p (mapT X B)) ->
  derivable Sigma (j_tm Gamma a (mapT W X)) ->
  derivable Sigma (j_tm Gamma b (mapT W X)) ->
  derivable Sigma (j_tm Gamma z A) ->
  derivable Sigma (j_tm Gamma e (relative_zero_field_type W X B p a b z)) ->
  derivable Sigma (j_tm Gamma in_base (eqT K (term (post first0)) (term (post e)))).
Proof.
  intros checked W_type X_type B_type p_type a_type b_type z_type e_type.
  pose proof (relative_zero_field_transport_beta_typed W X B p a b Sigma Gamma z e
    checked W_type X_type B_type p_type a_type b_type z_type e_type) as beta_type.
  change (derivable Sigma (j_tm Gamma beta (eqT (eqq W X a b first_path second_path) first0 e))) in beta_type.
  destruct (typed_cell_endpoints _ _ _ _ _ _ _ (Logic.proj2 (term_presupposition _ _ _ _ checked beta_type)))
    as [first_type _].
  destruct (typed_cell_endpoints _ _ _ _ _ _ _ (Logic.proj2 (term_presupposition _ _ _ _ checked e_type)))
    as [left_type right_type].
  pose proof (post_unary_cube_typed Sigma Gamma W X B a b first_path second_path first0 e beta p
    checked W_type X_type B_type p_type a_type b_type left_type right_type first_type e_type beta_type) as posted.
  cbv zeta in posted.
  rewrite post_unary_cube_type, post_unary_eq_comparison_type in posted.
  exact posted.
Qed.

Definition relative_zero_native_center :=
  equality_point_transport false 1 K (term (post e)) (term (post first0)) in_base
    (eq_point_type false 1 K base) r.

Theorem relative_zero_native_center_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) ->
  derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma B star) ->
  derivable Sigma (j_tm Gamma p (mapT X B)) ->
  derivable Sigma (j_tm Gamma a (mapT W X)) ->
  derivable Sigma (j_tm Gamma b (mapT W X)) ->
  derivable Sigma (j_tm Gamma z A) ->
  derivable Sigma (j_tm Gamma e (relative_zero_field_type W X B p a b z)) ->
  derivable Sigma (j_tm Gamma r (relative_zero_over_type W X B p a b z e)) ->
  derivable Sigma (j_tm Gamma relative_zero_native_center (relative_zero_over_type W X B p a b z first0)).
Proof.
  intros checked W_type X_type B_type p_type a_type b_type z_type e_type r_type.
  pose proof (posted_beta_typed Sigma Gamma checked W_type X_type B_type p_type
    a_type b_type z_type e_type) as posted.
  change (derivable Sigma (j_tm Gamma r (eqT (ty_of (hom_of (post e))) (term (post e)) base))) in r_type.
  rewrite native_posted_type in r_type.
  destruct (typed_cell_endpoints _ _ _ _ _ _ _ (Logic.proj2 (term_presupposition _ _ _ _ checked r_type)))
    as [posted_e base_type].
  destruct (typed_cell_endpoints _ _ _ _ _ _ _ (Logic.proj2 (term_presupposition _ _ _ _ checked posted)))
    as [posted_first _].
  assert (K_type : derivable Sigma (j_ty Gamma K))
    by exact (Logic.proj2 (term_presupposition _ _ _ _ checked posted_e)).
  assert (gap : derivable Sigma (j_side (s_gap Eq 1 K))).
  { eapply derive; [apply r_side|constructor]. split; [discriminate|reflexivity]. }
  assert (family : derivable Sigma (j_ty (K :: Gamma) (eq_point_type false 1 K base)))
    by exact (equality_point_type_formed _ _ false 1 _ _ checked K_type gap base_type).
  assert (cells : derivable Sigma (j_side (s_cells (wk_ty 1 (eq_point_type false 1 K base))))).
  { eapply derive; [apply r_side|constructor]. discriminate. }
  assert (seed : derivable Sigma (j_tm Gamma r ((eq_point_type false 1 K base)[^ [term (post e)]]))).
  { rewrite EqualityPointElimination.point_argument_type. exact r_type. }
  pose proof (equality_point_transport_typed Sigma Gamma false 1 K
    (term (post e)) (term (post first0)) in_base (eq_point_type false 1 K base) r
    checked K_type posted_e gap family cells seed posted_first posted) as result.
  rewrite EqualityPointElimination.point_argument_type in result.
  change (derivable Sigma (j_tm Gamma relative_zero_native_center
    (eqT (ty_of (hom_of (post first0))) (term (post first0)) base))).
  rewrite native_posted_type. exact result.
Qed.

Local Definition first_image := term (post first0).
Local Definition original_image := term (post e).
Local Definition center_second :=
  relative_zero_transport_with_center W X B p a b z z (reflT A z) e relative_zero_native_center.
Local Definition center_second_beta :=
  relative_zero_transport_with_center_beta W X B p a b z e relative_zero_native_center.
Local Definition compared_base :=
  equality_path_rebase false 1 K first_image base original_image center_second r.
Local Definition center_difference :=
  equality_path_rebase false 1 K first_image base original_image relative_zero_native_center r.
Local Definition span := eqT K first_image original_image.
Local Definition rebase_beta :=
  equality_path_difference_congruence 1 K first_image base original_image r
    center_second relative_zero_native_center center_second_beta.
Local Definition readback_beta :=
  equality_transport_difference 1 K original_image base r first_image in_base.
Local Definition forward :=
  equality_path_rebase true 1 span compared_base center_difference in_base rebase_beta readback_beta.

Definition relative_zero_native_center_comparison :=
  equality_path_rebase false 1 span in_base in_base compared_base (reflT span in_base) forward.

Theorem relative_zero_native_center_comparison_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) ->
  derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma B star) ->
  derivable Sigma (j_tm Gamma p (mapT X B)) ->
  derivable Sigma (j_tm Gamma a (mapT W X)) ->
  derivable Sigma (j_tm Gamma b (mapT W X)) ->
  derivable Sigma (j_tm Gamma z A) ->
  derivable Sigma (j_tm Gamma e (relative_zero_field_type W X B p a b z)) ->
  derivable Sigma (j_tm Gamma r (relative_zero_over_type W X B p a b z e)) ->
  derivable Sigma (j_tm Gamma relative_zero_native_center_comparison (eqT span in_base compared_base)).
Proof.
  intros checked W_type X_type B_type p_type a_type b_type z_type e_type r_type.
  pose proof (relative_zero_native_center_typed Sigma Gamma checked
    W_type X_type B_type p_type a_type b_type z_type e_type r_type) as native_center.
  assert (A_type : derivable Sigma (j_ty Gamma A))
    by exact (Logic.proj2 (term_presupposition _ _ _ _ checked z_type)).
  assert (refl_z : derivable Sigma (j_tm Gamma (reflT A z) (eqT A z z))).
  { unfold A in *. exact (formed_higher_reflexivity_typed _ _ _ _ _ _ _ A_type z_type). }
  destruct (relative_zero_transport_with_center_typed W X B p a b z Sigma Gamma z (reflT A z)
    e relative_zero_native_center checked W_type X_type B_type p_type a_type b_type
    z_type z_type refl_z e_type native_center) as [second second_beta].
  pose proof (posted_beta_typed Sigma Gamma checked W_type X_type B_type p_type
    a_type b_type z_type e_type) as posted.
  change (derivable Sigma (j_tm Gamma r (eqT (ty_of (hom_of (post e))) original_image base))) in r_type.
  rewrite native_posted_type in r_type.
  change (derivable Sigma (j_tm Gamma relative_zero_native_center
    (eqT (ty_of (hom_of (post first0))) first_image base))) in native_center.
  rewrite native_posted_type in native_center.
  change (derivable Sigma (j_tm Gamma center_second
    (eqT (ty_of (hom_of (post first0))) first_image base))) in second.
  rewrite native_posted_type in second.
  change (derivable Sigma (j_tm Gamma center_second_beta
    (eqT (eqT (ty_of (hom_of (post first0))) first_image base)
      center_second relative_zero_native_center))) in second_beta.
  rewrite native_posted_type in second_beta.
  destruct (typed_cell_endpoints _ _ _ _ _ _ _ (Logic.proj2 (term_presupposition _ _ _ _ checked posted)))
    as [first_type original_type].
  destruct (typed_cell_endpoints _ _ _ _ _ _ _ (Logic.proj2 (term_presupposition _ _ _ _ checked r_type)))
    as [_ base_type].
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked original_type)) as K_type.
  assert (gap : derivable Sigma (j_side (s_gap Eq 1 K))).
  { eapply derive; [apply r_side|constructor]. split; [discriminate|reflexivity]. }
  assert (eq_shape : forall l r0, eqT K l r0 = cell Eq 1 K l r0).
  { reflexivity. }
  rewrite (eq_shape original_image base) in r_type.
  rewrite (eq_shape first_image base) in second, native_center, second_beta.
  change (derivable Sigma (j_tm Gamma in_base (eqT K first_image original_image))) in posted.
  rewrite (eq_shape first_image original_image) in posted.
  pose proof (equality_path_difference_congruence_typed 1 K first_image base original_image r
    Sigma Gamma center_second relative_zero_native_center center_second_beta checked
    K_type gap first_type base_type original_type r_type second native_center second_beta) as step.
  pose proof (equality_transport_difference_typed 1 K original_image base r Sigma Gamma first_image in_base
    checked K_type gap first_type original_type base_type r_type posted) as readback.
  pose proof (equality_path_rebase_typed Sigma Gamma false 1 K first_image base original_image center_second r
    checked K_type gap first_type base_type original_type second r_type) as lhs.
  pose proof (equality_path_rebase_typed Sigma Gamma false 1 K first_image base original_image relative_zero_native_center r
    checked K_type gap first_type base_type original_type native_center r_type) as mid.
  assert (span_type : derivable Sigma (j_ty Gamma span)).
  { unfold span. rewrite eq_shape. exact (Logic.proj2 (term_presupposition _ _ _ _ checked posted)). }
  assert (shape : forall l r0, eqT span l r0 = cell Eq 1 span l r0).
  { reflexivity. }
  assert (span_gap : derivable Sigma (j_side (s_gap Eq 1 span))).
  { unfold span. rewrite eq_shape. eapply derive; [apply r_side|constructor]. split; [discriminate|reflexivity]. }
  rewrite <- (eq_shape first_image original_image) in lhs, mid, posted.
  change (derivable Sigma (j_tm Gamma rebase_beta (eqT span compared_base center_difference))) in step.
  change (derivable Sigma (j_tm Gamma readback_beta (eqT span center_difference in_base))) in readback.
  rewrite !shape in step, readback.
  pose proof (equality_path_rebase_typed Sigma Gamma true 1 span compared_base center_difference in_base
    rebase_beta readback_beta checked span_type span_gap lhs mid posted step readback) as composed.
  assert (identity : derivable Sigma (j_tm Gamma (reflT span in_base) (eqT span in_base in_base))).
  { unfold span in *. rewrite eq_shape in span_type, posted |- *.
    exact (formed_higher_reflexivity_typed _ _ _ _ _ _ _ span_type posted). }
  rewrite shape in identity |- *.
  exact (equality_path_rebase_typed Sigma Gamma false 1 span in_base in_base compared_base
    (reflT span in_base) forward checked span_type span_gap posted posted lhs identity composed).
Qed.
End Center.

Local Lemma sub_post_cube rho W X B p a b x y e f c :
  sub rho (term (post_unary_cube W X B a b x y e f c p)) =
  term (post_unary_cube (sub rho W) (sub rho X) (sub rho B) (sub rho a) (sub rho b)
    (sub rho x) (sub rho y) (sub rho e) (sub rho f) (sub rho c) (sub rho p)).
Proof. exact (f_equal term (post_unary_cube_substitution rho W X B a b x y e f c p)). Qed.

Local Lemma sub_post_square rho W X B p a b x y e :
  sub rho (term (post_unary_eq_comparison W X B a b x y e p)) =
  term (post_unary_eq_comparison (sub rho W) (sub rho X) (sub rho B) (sub rho a) (sub rho b)
    (sub rho x) (sub rho y) (sub rho e) (sub rho p)).
Proof. exact (f_equal term (post_unary_eq_comparison_substitution rho W X B a b x y e p)). Qed.

Local Lemma sub_post_path rho W X B a b p t :
  sub rho (DiagonalRetractionPasting.post W X B a b p t) =
  DiagonalRetractionPasting.post (sub rho W) (sub rho X) (sub rho B) (sub rho a) (sub rho b) (sub rho p) (sub rho t).
Proof. apply DiagonalPathSubstitution.post_equation_substitution. Qed.

Lemma relative_zero_native_center_substitution rho W X B p a b z e r :
  sub rho (relative_zero_native_center W X B p a b z e r) =
  relative_zero_native_center (sub rho W) (sub rho X) (sub rho B) (sub rho p)
    (sub rho a) (sub rho b) (sub rho z) (sub rho e) (sub rho r).
Proof.
  unfold relative_zero_native_center, in_base, beta, first0, post, K, first_path, second_path, base, A, D, d.
  rewrite equality_point_transport_substitution, eq_point_type_substitution.
  rewrite sub_post_cube, !sub_post_square, !subst_eqq, !subst_thenm.
  rewrite !sub_post_path.
  rewrite relative_zero_transport_beta_substitution, !relative_zero_field_transport_substitution.
  rewrite !subst_reflT, !subst_eqm, !subst_thenm, !diagonal_substitution, !pull_substitution.
  rewrite relative_zero_base_comparison_substitution.
  pose proof (RelativeZeroFieldTransport.relative_zero_path_substitution rho W X B p a b z true) as left.
  pose proof (RelativeZeroFieldTransport.relative_zero_path_substitution rho W X B p a b z false) as right.
  cbv iota in left, right.
  now rewrite !left, !right.
Qed.

Definition relative_zero_native_transported_fields W X B p a b z' z lambda e r :=
  let branch := relative_zero_native_center W X B p a b z' e r in
  (relative_zero_field_transport W X B p a b z' z lambda e,
   relative_zero_transport_with_center W X B p a b z' z lambda e branch).

Theorem relative_zero_native_transported_fields_typed Sigma Gamma W X B p a b z' z lambda e r :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) ->
  derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma B star) ->
  derivable Sigma (j_tm Gamma p (mapT X B)) ->
  derivable Sigma (j_tm Gamma a (mapT W X)) ->
  derivable Sigma (j_tm Gamma b (mapT W X)) ->
  let D := pull X X B p p in let d := diagonal X B p in
  let A := eqm W D (thenm W X D a d) (thenm W X D b d) in
  derivable Sigma (j_tm Gamma z' A) -> derivable Sigma (j_tm Gamma z A) ->
  derivable Sigma (j_tm Gamma lambda (eqT A z' z)) ->
  derivable Sigma (j_tm Gamma e (relative_zero_field_type W X B p a b z')) ->
  derivable Sigma (j_tm Gamma r (relative_zero_over_type W X B p a b z' e)) ->
  let (f,s) := relative_zero_native_transported_fields W X B p a b z' z lambda e r in
  derivable Sigma (j_tm Gamma f (relative_zero_field_type W X B p a b z)) /\
  derivable Sigma (j_tm Gamma s (relative_zero_over_type W X B p a b z f)).
Proof.
  intros checked W_type X_type B_type p_type a_type b_type D d A z'_type z_type lambda_type e_type r_type.
  pose proof (relative_zero_native_center_typed W X B p a b z' e r Sigma Gamma
    checked W_type X_type B_type p_type a_type b_type z'_type e_type r_type) as branch.
  unfold relative_zero_native_transported_fields. split.
  - exact (relative_zero_field_transport_typed W X B p a b Sigma Gamma z' z lambda e
      checked W_type X_type B_type p_type a_type b_type z'_type z_type lambda_type e_type).
  - exact (Logic.proj1 (relative_zero_transport_with_center_typed W X B p a b z' Sigma Gamma
      z lambda e (relative_zero_native_center W X B p a b z' e r)
      checked W_type X_type B_type p_type a_type b_type z'_type z_type lambda_type e_type branch)).
Qed.

Lemma relative_zero_native_transported_fields_substitution rho W X B p a b z' z lambda e r :
  let pair := relative_zero_native_transported_fields W X B p a b z' z lambda e r in
  (sub rho (fst pair), sub rho (snd pair)) =
  relative_zero_native_transported_fields (sub rho W) (sub rho X) (sub rho B) (sub rho p)
    (sub rho a) (sub rho b) (sub rho z') (sub rho z) (sub rho lambda) (sub rho e) (sub rho r).
Proof.
  unfold relative_zero_native_transported_fields. cbn [fst snd].
  now rewrite relative_zero_field_transport_substitution, relative_zero_transport_with_center_substitution,
    relative_zero_native_center_substitution.
Qed.
