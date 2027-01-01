(* The normalized base squares are natural in an equality of diagonal paths. *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ConeSubstitution DiagonalPathSubstitution DiagonalRetractionPasting
  EqualityActionComputation EqualityEndpointTransport EqualityEndpointTransportActions EqualityPathTransport EqualityPointElimination EqualityTelescopeFormation
  PasteSubstitution PostSquareBoundaryPairPoint PostSquareBoundaryPointCenter PostUnaryCube PostUnaryEqComparison PullbackFormation
  RelativeZeroBaseComparison RelativeZeroFieldTransport RelativeZeroOverSubstitution RelativeZeroProjectionBeta RelativeZeroTransportNormalization
  RenamingSound RenamingSubstitution RenamingSyntax ResultTypeFormation SourceSubstitution SphereBridgeTyping TypedRenaming.
Import ListNotations.
Local Opaque thenm postc glue pull_sg cone_beta.

Section Cube.
Context (W X B p a b z0 : tm).
Local Definition D := pull X X B p p.
Local Definition d := diagonal X B p.
Local Definition T := eqm W D (thenm W X D a d) (thenm W X D b d).
Local Definition U := eqm W X a b.
Local Definition K := eqm W B (thenm W X B a p) (thenm W X B b p).
Local Definition leg which := normalized_projection which W X B p a b.
Local Definition projected which z := DiagonalRetractionPasting.post W X B a b p (leg which z).
Local Definition base := relative_zero_base_comparison W X B p a b.

Definition normalized_base_leg_change which z lambda :=
  term (post_unary_eq_comparison W X B a b (leg which z) (leg which z0)
    (normalized_leg_change W X B p a b z0 which z lambda) p).

Definition normalized_base_move square z lambda :=
  equality_endpoint_transport 1 K (projected true z0) (projected false z0)
    (projected true z) (projected false z) square
    (normalized_base_leg_change true z lambda) (normalized_base_leg_change false z lambda).

Definition normalized_base_transport z lambda := normalized_base_move (base z0) z lambda.

Lemma normalized_base_leg_change_typed Sigma Gamma which z lambda :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) ->
  derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma B star) ->
  derivable Sigma (j_tm Gamma p (mapT X B)) ->
  derivable Sigma (j_tm Gamma a (mapT W X)) ->
  derivable Sigma (j_tm Gamma b (mapT W X)) ->
  derivable Sigma (j_tm Gamma z0 T) ->
  derivable Sigma (j_tm Gamma z T) ->
  derivable Sigma (j_tm Gamma lambda (eqT T z0 z)) ->
  derivable Sigma (j_tm Gamma (normalized_base_leg_change which z lambda)
    (eqT K (projected which z) (projected which z0))).
Proof.
  intros checked W_type X_type B_type p_type a_type b_type z0_type z_type lambda_type.
  pose proof (RelativeZeroProjectionBeta.normalized_projection_typed Sigma Gamma which W X B p a b z0
    checked W_type X_type B_type p_type a_type b_type z0_type) as fixed.
  pose proof (RelativeZeroProjectionBeta.normalized_projection_typed Sigma Gamma which W X B p a b z
    checked W_type X_type B_type p_type a_type b_type z_type) as moving.
  destruct (normalized_leg_change_with_beta W X B p a b z0 Sigma Gamma which z lambda
    checked W_type X_type B_type p_type a_type b_type z0_type z_type lambda_type) as [path _].
  pose proof (post_unary_eq_comparison_typed Sigma Gamma W X B a b (leg which z) (leg which z0) _ p
    checked W_type X_type B_type p_type a_type b_type moving fixed path) as posted.
  cbn zeta in posted. rewrite post_unary_eq_comparison_type in posted.
  exact posted.
Qed.

Local Definition rz := reflT T z0.
Local Definition path_beta which := normalized_leg_beta W X B p a b z0 which.
Local Definition path_at_reflexivity which := normalized_leg_change W X B p a b z0 which z0 rz.

Lemma normalized_base_move_typed Sigma Gamma square z lambda :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) ->
  derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma B star) ->
  derivable Sigma (j_tm Gamma p (mapT X B)) ->
  derivable Sigma (j_tm Gamma a (mapT W X)) ->
  derivable Sigma (j_tm Gamma b (mapT W X)) ->
  derivable Sigma (j_tm Gamma z0 T) ->
  derivable Sigma (j_tm Gamma z T) ->
  derivable Sigma (j_tm Gamma lambda (eqT T z0 z)) ->
  derivable Sigma (j_tm Gamma square (eqT K (projected true z0) (projected false z0))) ->
  derivable Sigma (j_tm Gamma (normalized_base_move square z lambda) (eqT K (projected true z) (projected false z))).
Proof.
  intros checked W_type X_type B_type p_type a_type b_type z0_type z_type lambda_type square_type.
  assert (projected_type : forall which q, derivable Sigma (j_tm Gamma q T) ->
    derivable Sigma (j_tm Gamma (projected which q) K)).
  { intros which q q_type.
    pose proof (RelativeZeroProjectionBeta.normalized_projection_typed Sigma Gamma which W X B p a b q
      checked W_type X_type B_type p_type a_type b_type q_type) as leg_type.
    exact (sphere_post_equation_typed _ _ _ _ _ _ _ _ _ checked
      W_type X_type B_type a_type b_type leg_type p_type). }
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked (projected_type true z0 z0_type))) as K_type.
  assert (gap : derivable Sigma (j_side (s_gap Eq 1 K)))
    by (eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]).
  pose proof (normalized_base_leg_change_typed Sigma Gamma true z lambda
    checked W_type X_type B_type p_type a_type b_type z0_type z_type lambda_type) as left.
  pose proof (normalized_base_leg_change_typed Sigma Gamma false z lambda
    checked W_type X_type B_type p_type a_type b_type z0_type z_type lambda_type) as right.
  exact (equality_endpoint_transport_typed Sigma Gamma 1 K _ _ _ _ square _ _
    checked K_type gap (projected_type true z0 z0_type) (projected_type false z0 z0_type)
    (projected_type true z z_type) (projected_type false z z_type) square_type left right).
Qed.

Local Lemma normalized_base_transport_typed Sigma Gamma z lambda :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) ->
  derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma B star) ->
  derivable Sigma (j_tm Gamma p (mapT X B)) ->
  derivable Sigma (j_tm Gamma a (mapT W X)) ->
  derivable Sigma (j_tm Gamma b (mapT W X)) ->
  derivable Sigma (j_tm Gamma z0 T) ->
  derivable Sigma (j_tm Gamma z T) ->
  derivable Sigma (j_tm Gamma lambda (eqT T z0 z)) ->
  derivable Sigma (j_tm Gamma (normalized_base_transport z lambda) (eqT K (projected true z) (projected false z))).
Proof.
  intros checked W_type X_type B_type p_type a_type b_type z0_type z_type lambda_type.
  destruct (relative_zero_base_comparison_typed W X B p a b z0 Sigma Gamma
    checked W_type X_type B_type p_type a_type b_type z0_type) as [_ [_ base_type]].
  exact (normalized_base_move_typed Sigma Gamma (base z0) z lambda checked
    W_type X_type B_type p_type a_type b_type z0_type z_type lambda_type base_type).
Qed.

Local Definition normalized_base_center :=
  post_square_boundary_point_center W X B p a b (leg true z0) (leg false z0) (base z0)
    (path_at_reflexivity true) (path_at_reflexivity false) (path_beta true) (path_beta false).

Local Lemma normalized_base_center_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) ->
  derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma B star) ->
  derivable Sigma (j_tm Gamma p (mapT X B)) ->
  derivable Sigma (j_tm Gamma a (mapT W X)) ->
  derivable Sigma (j_tm Gamma b (mapT W X)) ->
  derivable Sigma (j_tm Gamma z0 T) ->
  derivable Sigma (j_tm Gamma normalized_base_center
    (eqT (eqT K (projected true z0) (projected false z0)) (normalized_base_transport z0 rz) (base z0))).
Proof.
  intros checked W_type X_type B_type p_type a_type b_type z0_type.
  destruct (relative_zero_base_comparison_typed W X B p a b z0 Sigma Gamma
    checked W_type X_type B_type p_type a_type b_type z0_type) as [l_type [r_type base_type]].
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked z0_type)) as T_type.
  pose proof (formed_higher_reflexivity_typed _ _ _ _ _ _ _ T_type z0_type) as rz_type.
  destruct (normalized_leg_change_with_beta W X B p a b z0 Sigma Gamma true z0 rz
    checked W_type X_type B_type p_type a_type b_type z0_type z0_type rz_type) as [left left_beta].
  destruct (normalized_leg_change_with_beta W X B p a b z0 Sigma Gamma false z0 rz
    checked W_type X_type B_type p_type a_type b_type z0_type z0_type rz_type) as [right right_beta].
  exact (post_square_boundary_point_center_typed W X B p a b (leg true z0) (leg false z0) (base z0)
    Sigma Gamma (path_at_reflexivity true) (path_at_reflexivity false) (path_beta true) (path_beta false)
    checked W_type X_type B_type p_type a_type b_type l_type r_type base_type left right left_beta right_beta).
Qed.
Definition normalized_posted_square z f := term (post_unary_eq_comparison W X B a b (leg true z) (leg false z) f p).
End Cube.

Lemma normalized_base_move_substitution rho W X B p a b z0 square z lambda :
  sub rho (normalized_base_move W X B p a b z0 square z lambda) =
  normalized_base_move (sub rho W) (sub rho X) (sub rho B) (sub rho p)
    (sub rho a) (sub rho b) (sub rho z0) (sub rho square) (sub rho z) (sub rho lambda).
Proof.
  unfold normalized_base_move, K.
  rewrite equality_endpoint_transport_substitution, subst_eqm, !subst_thenm.
  unfold projected, normalized_base_leg_change, leg, DiagonalRetractionPasting.post.
  rewrite !DiagonalPathSubstitution.post_equation_substitution.
  assert (post_square_action : forall t u c,
    sub rho (term (post_unary_eq_comparison W X B a b t u c p)) =
    term (post_unary_eq_comparison (sub rho W) (sub rho X) (sub rho B) (sub rho a) (sub rho b)
      (sub rho t) (sub rho u) (sub rho c) (sub rho p))).
  { intros. exact (f_equal term (post_unary_eq_comparison_substitution rho W X B a b t u c p)). }
  now rewrite !post_square_action, !normalized_leg_change_substitution, !normalized_projection_substitution.
Qed.

Lemma normalized_base_transport_substitution rho W X B p a b z0 z lambda :
  sub rho (normalized_base_transport W X B p a b z0 z lambda) =
  normalized_base_transport (sub rho W) (sub rho X) (sub rho B) (sub rho p)
    (sub rho a) (sub rho b) (sub rho z0) (sub rho z) (sub rho lambda).
Proof.
  unfold normalized_base_transport,base.
  now rewrite normalized_base_move_substitution, relative_zero_base_comparison_substitution.
Qed.

Section Equality.
Context (W X B p a b z0 : tm).
Local Definition Z := pull X X B p p.
Local Definition d0 := diagonal X B p.
Local Definition A := eqm W Z (thenm W X Z a d0) (thenm W X Z b d0).
Local Definition E := diagonal_path_equality_context W X B p a b z0.
Local Definition cube_type z lambda :=
  eqT (eqq W B (thenm W X B a p) (thenm W X B b p)
    (DiagonalRetractionPasting.post W X B a b p (relative_zero_first_path W X B p a b z))
    (DiagonalRetractionPasting.post W X B a b p (relative_zero_second_path W X B p a b z)))
    (normalized_base_transport W X B p a b z0 z lambda) (relative_zero_base_comparison W X B p a b z).
Local Definition type_family :=
  eqT (eqq (wk 2 W) (wk 2 B) (thenm (wk 2 W) (wk 2 X) (wk 2 B) (wk 2 a) (wk 2 p))
    (thenm (wk 2 W) (wk 2 X) (wk 2 B) (wk 2 b) (wk 2 p))
    (DiagonalRetractionPasting.post (wk 2 W) (wk 2 X) (wk 2 B) (wk 2 a) (wk 2 b) (wk 2 p)
      (relative_zero_first_path (wk 2 W) (wk 2 X) (wk 2 B) (wk 2 p) (wk 2 a) (wk 2 b) (var 1)))
    (DiagonalRetractionPasting.post (wk 2 W) (wk 2 X) (wk 2 B) (wk 2 a) (wk 2 b) (wk 2 p)
      (relative_zero_second_path (wk 2 W) (wk 2 X) (wk 2 B) (wk 2 p) (wk 2 a) (wk 2 b) (var 1))))
    (normalized_base_transport (wk 2 W) (wk 2 X) (wk 2 B) (wk 2 p) (wk 2 a) (wk 2 b) (wk 2 z0) (var 1) (var 0))
    (relative_zero_base_comparison (wk 2 W) (wk 2 X) (wk 2 B) (wk 2 p) (wk 2 a) (wk 2 b) (var 1)).

Definition normalized_base_cube z lambda :=
  con (ordinary_motive (ePt true 1 A z0)) type_family (normalized_base_center W X B p a b z0) [lambda;z].

Local Lemma type_family_at z lambda : type_family[^ [lambda;z]] = cube_type z lambda.
Proof.
  unfold type_family,cube_type,DiagonalRetractionPasting.post.
  rewrite subst_eqT, subst_eqq, !subst_thenm, !DiagonalPathSubstitution.post_equation_substitution,
    normalized_base_transport_substitution, relative_zero_base_comparison_substitution.
  pose proof (RelativeZeroFieldTransport.relative_zero_path_substitution (at_ [lambda;z])
    (wk 2 W) (wk 2 X) (wk 2 B) (wk 2 p) (wk 2 a) (wk 2 b) (var 1) true) as first.
  pose proof (RelativeZeroFieldTransport.relative_zero_path_substitution (at_ [lambda;z])
    (wk 2 W) (wk 2 X) (wk 2 B) (wk 2 p) (wk 2 a) (wk 2 b) (var 1) false) as second.
  cbn iota in first,second. rewrite first,second.
  now rewrite !(SourceSubstitution.subst_args_cancel_wk [lambda;z]).
Qed.

Theorem normalized_base_cube_typed Sigma Gamma z lambda :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) ->
  derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma B star) ->
  derivable Sigma (j_tm Gamma p (mapT X B)) ->
  derivable Sigma (j_tm Gamma a (mapT W X)) ->
  derivable Sigma (j_tm Gamma b (mapT W X)) ->
  derivable Sigma (j_tm Gamma z0 A) ->
  derivable Sigma (j_tm Gamma z A) ->
  derivable Sigma (j_tm Gamma lambda (eqT A z0 z)) ->
  derivable Sigma (j_tm Gamma (normalized_base_cube z lambda) (cube_type z lambda)).
Proof.
  intros checked W_type X_type B_type p_type a_type b_type z0_type z_type lambda_type.
  assert (A_type : derivable Sigma (j_ty Gamma A))
    by exact (Logic.proj2 (term_presupposition _ _ _ _ checked z0_type)).
  assert (gap : derivable Sigma (j_side (s_gap Eq 1 A)))
    by (eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]).
  pose proof (equality_point_argument_action Sigma Gamma true 1 A z0 z lambda
    checked A_type z0_type gap z_type lambda_type) as [frame _].
  change (derivable Sigma (j_ctx (E ++ Gamma))) in frame.
  destruct (diagonal_path_equality_context_arguments W X B p a b z0 Sigma Gamma
    checked frame W_type X_type B_type p_type a_type b_type z0_type)
    as (W' & X' & B' & p' & a' & b' & z0' & z' & lambda').
  pose proof (normalized_base_transport_typed (wk 2 W) (wk 2 X) (wk 2 B) (wk 2 p)
    (wk 2 a) (wk 2 b) (wk 2 z0) Sigma (E ++ Gamma) (var 1) (var 0)
    checked W' X' B' p' a' b' z0' z' lambda') as transported.
  destruct (relative_zero_base_comparison_typed (wk 2 W) (wk 2 X) (wk 2 B) (wk 2 p)
    (wk 2 a) (wk 2 b) (var 1) Sigma (E ++ Gamma) checked W' X' B' p' a' b' z') as [_ [_ actual]].
  assert (motive : derivable Sigma (j_ty (E ++ Gamma) type_family)).
  { unfold type_family. apply equality_type_formation_at_last_gap; [|exact transported|exact actual].
    exact (Logic.proj2 (term_presupposition _ _ _ _ checked actual)). }
  assert (motive_cells : derivable Sigma (j_side (s_cells type_family)))
    by (eapply derive; [apply r_side|constructor]; discriminate).
  assert (center : derivable Sigma (j_tm Gamma (normalized_base_center W X B p a b z0)
    (type_family[^ eq_point_data 1 A z0]))).
  { unfold eq_point_data. rewrite type_family_at.
    exact (normalized_base_center_typed W X B p a b z0 Sigma Gamma
      checked W_type X_type B_type p_type a_type b_type z0_type). }
  unfold normalized_base_cube. rewrite <- type_family_at.
  now apply equality_point_elimination_typed.
Qed.
Definition normalized_base_cube_beta :=
  conb (ordinary_motive (ePt true 1 A z0)) type_family (normalized_base_center W X B p a b z0).

Lemma normalized_base_cube_beta_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma B star) -> derivable Sigma (j_tm Gamma p (mapT X B)) ->
  derivable Sigma (j_tm Gamma a (mapT W X)) -> derivable Sigma (j_tm Gamma b (mapT W X)) ->
  derivable Sigma (j_tm Gamma z0 A) ->
  let refl0 := reflT A z0 in
  derivable Sigma (j_tm Gamma normalized_base_cube_beta
    (eqT (cube_type z0 refl0) (normalized_base_cube z0 refl0) (normalized_base_center W X B p a b z0))).
Proof.
  intros checked W_type X_type B_type p_type a_type b_type z0_type refl0.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked z0_type)) as A_type.
  pose proof (formed_higher_reflexivity_typed _ _ _ _ _ _ _ A_type z0_type) as refl_type.
  pose proof (normalized_base_cube_typed Sigma Gamma z0 refl0 checked
    W_type X_type B_type p_type a_type b_type z0_type z0_type refl_type) as actual.
  unfold normalized_base_cube in actual.
  pose proof (equality_point_beta_from_application _ _ _ _ _ _ _ _ _ _ actual) as beta_typed.
  unfold eq_point_data in beta_typed. rewrite type_family_at in beta_typed. exact beta_typed.
Qed.
End Equality.

Lemma normalized_posted_square_substitution rho W X B p a b z f :
  sub rho (normalized_posted_square W X B p a b z f) =
  normalized_posted_square (sub rho W) (sub rho X) (sub rho B) (sub rho p) (sub rho a) (sub rho b) (sub rho z) (sub rho f).
Proof.
  unfold normalized_posted_square.
  change (sub rho (term ?c)) with (term (sub_cel rho c)).
  rewrite post_unary_eq_comparison_substitution. unfold leg.
  now rewrite !normalized_projection_substitution.
Qed.









Lemma post_cube_term_substitution rho W X B a b l r u v e p :
  sub rho (term (post_unary_cube W X B a b l r u v e p)) =
  term (post_unary_cube (sub rho W) (sub rho X) (sub rho B) (sub rho a) (sub rho b)
    (sub rho l) (sub rho r) (sub rho u) (sub rho v) (sub rho e) (sub rho p)).
Proof. exact (f_equal term (post_unary_cube_substitution rho W X B a b l r u v e p)). Qed.

Lemma normalized_base_leg_change_substitution rho W X B p a b z0 which z lambda :
  sub rho (normalized_base_leg_change W X B p a b z0 which z lambda) =
  normalized_base_leg_change (sub rho W) (sub rho X) (sub rho B) (sub rho p) (sub rho a) (sub rho b)
    (sub rho z0) which (sub rho z) (sub rho lambda).
Proof.
  unfold normalized_base_leg_change, leg.
  change (sub rho (term ?c)) with (term (sub_cel rho c)).
  now rewrite post_unary_eq_comparison_substitution, !normalized_projection_substitution, normalized_leg_change_substitution.
Qed.

Local Lemma normalized_base_center_substitution rho W X B p a b z0 :
  sub rho (normalized_base_center W X B p a b z0) =
  normalized_base_center (sub rho W) (sub rho X) (sub rho B) (sub rho p) (sub rho a) (sub rho b) (sub rho z0).
Proof.
  unfold normalized_base_center,path_at_reflexivity,path_beta,leg,base,rz,T,D,d.
  rewrite post_square_boundary_point_center_substitution, !normalized_leg_beta_substitution,
    !normalized_leg_change_substitution.
  now rewrite relative_zero_base_comparison_substitution, subst_reflT, !subst_eqm, !subst_thenm,
    !diagonal_substitution, !pull_substitution, !normalized_projection_substitution.
Qed.

Lemma normalized_base_cube_substitution rho W X B p a b z0 z lambda :
  sub rho (normalized_base_cube W X B p a b z0 z lambda) =
  normalized_base_cube (sub rho W) (sub rho X) (sub rho B) (sub rho p) (sub rho a) (sub rho b)
    (sub rho z0) (sub rho z) (sub rho lambda).
Proof.
  unfold normalized_base_cube.
  rewrite SubstitutionContractions.substitute_con_syntax, normalized_base_center_substitution.
  cbn [motive_tel tel_size sub_args map sub_motive sub_tel].
  change (sub_motive rho (ordinary_motive (ePt true 1 (A W X B p a b) z0))) with
    (ordinary_motive (ePt true 1 (sub_ty rho (A W X B p a b)) (sub rho z0))).
  unfold type_family,A,Z,d0,DiagonalRetractionPasting.post.
  rewrite subst_eqT, subst_eqq, !subst_thenm, !DiagonalPathSubstitution.post_equation_substitution,
    normalized_base_transport_substitution, relative_zero_base_comparison_substitution.
  pose proof (RelativeZeroFieldTransport.relative_zero_path_substitution (up_sub 2 rho)
    (wk 2 W) (wk 2 X) (wk 2 B) (wk 2 p) (wk 2 a) (wk 2 b) (var 1) true) as first.
  pose proof (RelativeZeroFieldTransport.relative_zero_path_substitution (up_sub 2 rho)
    (wk 2 W) (wk 2 X) (wk 2 B) (wk 2 p) (wk 2 a) (wk 2 b) (var 1) false) as second.
  cbn iota in first,second. rewrite first,second,!sub_wk_ambient.
  now rewrite subst_eqm, !subst_thenm, !diagonal_substitution, !pull_substitution.
Qed.

Section IndependentPostedField.
Context (W X B p a b z0 field : tm).
Local Definition D4 := pull X X B p p.
Local Definition d4 := diagonal X B p.
Local Definition A4 := eqm W D4 (thenm W X D4 a d4) (thenm W X D4 b d4).
Local Definition first := normalized_projection true W X B p a b.
Local Definition second := normalized_projection false W X B p a b.
Local Definition move_leg := normalized_leg_change W X B p a b z0.
Local Definition square_at z := eqq W B (thenm W X B a p) (thenm W X B b p)
  (DiagonalRetractionPasting.post W X B a b p (first z)) (DiagonalRetractionPasting.post W X B a b p (second z)).

Definition normalized_posted_field z lambda :=
  post_square_boundary_pair_point W X B p a b (first z0) (second z0) field
    (first z) (second z) (move_leg true z lambda) (move_leg false z lambda).

Theorem normalized_posted_field_typed Sigma Gamma z lambda :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) ->
  derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma B star) ->
  derivable Sigma (j_tm Gamma p (mapT X B)) ->
  derivable Sigma (j_tm Gamma a (mapT W X)) ->
  derivable Sigma (j_tm Gamma b (mapT W X)) ->
  derivable Sigma (j_tm Gamma z0 A4) ->
  derivable Sigma (j_tm Gamma z A4) ->
  derivable Sigma (j_tm Gamma lambda (eqT A4 z0 z)) ->
  derivable Sigma (j_tm Gamma field (relative_zero_field_type W X B p a b z0)) ->
  derivable Sigma (j_tm Gamma (normalized_posted_field z lambda) (eqT (square_at z)
    (normalized_posted_square W X B p a b z (normalized_field_transport W X B p a b z0 field z lambda))
    (normalized_base_move W X B p a b z0 (normalized_posted_square W X B p a b z0 field) z lambda))).
Proof.
  intros checked W_type X_type B_type p_type a_type b_type z0_type z_type lambda_type field_type.
  destruct (relative_zero_base_comparison_typed W X B p a b z0 Sigma Gamma
    checked W_type X_type B_type p_type a_type b_type z0_type) as [l0_type [r0_type _]].
  destruct (relative_zero_base_comparison_typed W X B p a b z Sigma Gamma
    checked W_type X_type B_type p_type a_type b_type z_type) as [l_type [r_type _]].
  destruct (normalized_leg_change_with_beta W X B p a b z0 Sigma Gamma true z lambda
    checked W_type X_type B_type p_type a_type b_type z0_type z_type lambda_type) as [left _].
  destruct (normalized_leg_change_with_beta W X B p a b z0 Sigma Gamma false z lambda
    checked W_type X_type B_type p_type a_type b_type z0_type z_type lambda_type) as [right _].
  exact (post_square_boundary_pair_point_typed W X B p a b (first z0) (second z0) field
    Sigma Gamma (first z) (second z) (move_leg true z lambda) (move_leg false z lambda)
    checked W_type X_type B_type p_type a_type b_type l0_type r0_type field_type l_type r_type left right).
Qed.
End IndependentPostedField.

Lemma normalized_posted_field_substitution rho W X B p a b z0 field z lambda :
  sub rho (normalized_posted_field W X B p a b z0 field z lambda) =
  normalized_posted_field (sub rho W) (sub rho X) (sub rho B) (sub rho p) (sub rho a) (sub rho b)
    (sub rho z0) (sub rho field) (sub rho z) (sub rho lambda).
Proof.
  unfold normalized_posted_field,first,second,move_leg.
  now rewrite post_square_boundary_pair_point_substitution, !normalized_projection_substitution, !normalized_leg_change_substitution.
Qed.
