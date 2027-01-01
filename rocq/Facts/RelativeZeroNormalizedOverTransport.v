(* A base comparison assembled from the normalized data of a diagonal square. *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import DiagonalRetractionPasting EqualityDifferenceReadback EqualityEndpointTransport EqualityPathTransport
  PostUnaryCube PostUnaryEqComparison RelativeZeroBaseComparison RelativeZeroFieldTransport
  RelativeZeroNativeCenter RelativeZeroOverSubstitution RelativeZeroNormalizedBaseCube RelativeZeroOverTransport RelativeZeroProjectionBeta
  RelativeZeroTransportNormalization ResultTypeFormation SphereBridgeTyping.
From CaTTExp.Facts Require Import ContractionReflexivity ContractionReflexivityTyping PostSquareBoundaryPointAlignment PostSquareBoundaryPointCenter PostSquareBoundaryPointNaturality
  EqualityTargetTransportLaws EqualityTelescopeFormation EqualityPointElimination EqualityEndpointTransportActions PostCubeDifference Presupposition
  ConeSubstitution DiagonalPathSubstitution PasteSubstitution PullbackFormation RenamingSound RenamingSyntax RenamingSubstitution SourceSubstitution TypedRenaming
  UnaryPostEqualityAction UnaryPostWhiskSyntax UnaryPostWhiskTemplate.
Import ListNotations.
Local Opaque thenm postc glue pull_sg cone_beta.

Section Over.
Context (W X B p a b z0 field over : tm).
Local Definition D := pull X X B p p.
Local Definition d := diagonal X B p.
Local Definition T := eqm W D (thenm W X D a d) (thenm W X D b d).
Local Definition K := eqm W B (thenm W X B a p) (thenm W X B b p).
Local Definition leg which := normalized_projection which W X B p a b.
Local Definition on_base which z := DiagonalRetractionPasting.post W X B a b p (leg which z).
Local Definition square_type z := eqq W B (thenm W X B a p) (thenm W X B b p) (on_base true z) (on_base false z).
Local Definition post_field := normalized_posted_square W X B p a b.
Local Definition base := relative_zero_base_comparison W X B p a b.
Local Definition normal_move square := normalized_base_move W X B p a b z0 square.
Local Definition initial_post := post_field z0 field.
Context (z lambda : tm).
Local Definition actual := relative_zero_field_transport W X B p a b z0 z lambda field.
Local Definition normalized := normalized_field_transport W X B p a b z0 field z lambda.
Local Definition cube_1 := term (post_unary_cube W X B a b (leg true z) (leg false z) actual normalized
  (relative_zero_transport_normalization W X B p a b z0 field z lambda) p).
Local Definition cube_2 := normalized_posted_field W X B p a b z0 field z lambda.
Local Definition cube_3 :=
  equality_endpoint_transport_path_change 1 K (on_base true z0) (on_base false z0)
    (on_base true z) (on_base false z)
    (normalized_base_leg_change W X B p a b z0 true z lambda)
    (normalized_base_leg_change W X B p a b z0 false z lambda)
    initial_post (base z0) over.
Local Definition cube_4 := normalized_base_cube W X B p a b z0 z lambda.
Local Definition moved_original := normal_move initial_post z lambda.
Local Definition moved_base := normal_move (base z0) z lambda.
Local Definition move_base_witness := target_transport 1 (square_type z)
  moved_original moved_base (base z) cube_3 cube_4.
Definition normalized_over_tail := target_transport 1 (square_type z)
  (post_field z normalized) moved_original (base z) cube_2 move_base_witness.
Definition normalized_over_transport :=
  target_transport 1 (square_type z) (post_field z actual) (post_field z normalized) (base z)
    cube_1 normalized_over_tail.

Theorem normalized_over_components_typed Sigma Gamma :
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
  derivable Sigma (j_tm Gamma field (relative_zero_field_type W X B p a b z0)) ->
  derivable Sigma (j_tm Gamma over (relative_zero_over_type W X B p a b z0 field)) ->
  derivable Sigma (j_tm Gamma normalized_over_tail (relative_zero_over_type W X B p a b z normalized)) /\
  derivable Sigma (j_tm Gamma normalized_over_transport (relative_zero_over_type W X B p a b z actual)).
Proof.
  intros checked W_type X_type B_type p_type a_type b_type z0_type z_type lambda_type field_type over_type.
  destruct (relative_zero_base_comparison_typed W X B p a b z0 Sigma Gamma
    checked W_type X_type B_type p_type a_type b_type z0_type) as [_ [_ base0_type]].
  destruct (relative_zero_base_comparison_typed W X B p a b z Sigma Gamma
    checked W_type X_type B_type p_type a_type b_type z_type) as [l1 [r1 base_type]].
  assert (post_legs : forall which q, derivable Sigma (j_tm Gamma q T) ->
    derivable Sigma (j_tm Gamma (on_base which q) K)).
  { intros which q q_type.
    pose proof (RelativeZeroProjectionBeta.normalized_projection_typed Sigma Gamma which W X B p a b q
      checked W_type X_type B_type p_type a_type b_type q_type) as leg_type.
    exact (sphere_post_equation_typed _ _ _ _ _ _ _ _ _ checked W_type X_type B_type a_type b_type leg_type p_type). }
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked (post_legs true z z_type))) as K_type.
  assert (K_gap : derivable Sigma (j_side (s_gap Eq 1 K)))
    by (eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]).
  assert (post_types : forall q e, derivable Sigma (j_tm Gamma q T) ->
    derivable Sigma (j_tm Gamma e (relative_zero_field_type W X B p a b q)) ->
    derivable Sigma (j_tm Gamma (post_field q e) (square_type q))).
  { intros q e q_type e_type.
    destruct (relative_zero_base_comparison_typed W X B p a b q Sigma Gamma
      checked W_type X_type B_type p_type a_type b_type q_type) as [l_type [r_type _]].
    pose proof (post_unary_eq_comparison_typed Sigma Gamma W X B a b _ _ e p
      checked W_type X_type B_type p_type a_type b_type l_type r_type e_type) as image.
    cbn zeta in image. rewrite post_unary_eq_comparison_type in image. exact image. }
  pose proof (relative_zero_field_transport_typed W X B p a b Sigma Gamma z0 z lambda field
    checked W_type X_type B_type p_type a_type b_type z0_type z_type lambda_type field_type) as actual_type.
  pose proof (normalized_field_transport_typed W X B p a b z0 field Sigma Gamma z lambda
    checked W_type X_type B_type p_type a_type b_type z0_type z_type lambda_type field_type) as norm_type.
  pose proof (relative_zero_transport_normalization_typed W X B p a b z0 field Sigma Gamma z lambda
    checked W_type X_type B_type p_type a_type b_type z0_type z_type lambda_type field_type) as norm_eq.
  pose proof (post_unary_cube_typed Sigma Gamma W X B a b _ _ actual normalized
    (relative_zero_transport_normalization W X B p a b z0 field z lambda) p
    checked W_type X_type B_type p_type a_type b_type l1 r1 actual_type norm_type norm_eq) as first.
  cbn zeta in first. rewrite post_unary_cube_type, post_unary_eq_comparison_type in first.
  pose proof (normalized_posted_field_typed W X B p a b z0 field Sigma Gamma z lambda
    checked W_type X_type B_type p_type a_type b_type z0_type z_type lambda_type field_type) as second.
  pose proof (normalized_base_cube_typed W X B p a b z0 Sigma Gamma z lambda
    checked W_type X_type B_type p_type a_type b_type z0_type z_type lambda_type) as fourth.
  unfold relative_zero_over_type in over_type. cbn zeta in over_type.
  rewrite post_unary_eq_comparison_type in over_type.
  pose proof (RelativeZeroNormalizedBaseCube.normalized_base_leg_change_typed W X B p a b z0 Sigma Gamma true z lambda
    checked W_type X_type B_type p_type a_type b_type z0_type z_type lambda_type) as left.
  pose proof (RelativeZeroNormalizedBaseCube.normalized_base_leg_change_typed W X B p a b z0 Sigma Gamma false z lambda
    checked W_type X_type B_type p_type a_type b_type z0_type z_type lambda_type) as right.
  pose proof (equality_endpoint_transport_path_change_typed 1 K (on_base true z0) (on_base false z0)
    (on_base true z) (on_base false z) _ _ Sigma Gamma initial_post (base z0) over
    checked K_type K_gap (post_legs true z0 z0_type) (post_legs false z0 z0_type)
    (post_legs true z z_type) (post_legs false z z_type) left right
    (post_types z0 field z0_type field_type) base0_type over_type) as third.
  assert (S_type : derivable Sigma (j_ty Gamma (square_type z)))
    by exact (Logic.proj2 (term_presupposition _ _ _ _ checked base_type)).
  assert (S_gap : derivable Sigma (j_side (s_gap Eq 1 (square_type z))))
    by (eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]).
  assert (move_type : forall t, derivable Sigma (j_tm Gamma t (square_type z0)) ->
    derivable Sigma (j_tm Gamma (normal_move t z lambda) (square_type z))).
  { intros t t_type. exact (normalized_base_move_typed W X B p a b z0 Sigma Gamma t z lambda
      checked W_type X_type B_type p_type a_type b_type z0_type z_type lambda_type t_type). }
  change (derivable Sigma (j_tm Gamma cube_1
    (cell Eq 1 (square_type z) (post_field z actual) (post_field z normalized)))) in first.
  change (derivable Sigma (j_tm Gamma cube_2
    (cell Eq 1 (square_type z) (post_field z normalized) (normal_move initial_post z lambda)))) in second.
  change (derivable Sigma (j_tm Gamma cube_3
    (cell Eq 1 (square_type z) (normal_move initial_post z lambda) (normal_move (base z0) z lambda)))) in third.
  change (derivable Sigma (j_tm Gamma cube_4
    (cell Eq 1 (square_type z) (normal_move (base z0) z lambda) (base z)))) in fourth.
  pose proof (target_transport_typed Sigma Gamma 1 (square_type z) moved_original moved_base (base z)
    cube_3 cube_4 checked S_type S_gap
    (move_type initial_post (post_types z0 field z0_type field_type)) (move_type (base z0) base0_type) base_type
    third fourth) as tail.
  pose proof (target_transport_typed Sigma Gamma 1 (square_type z)
    (post_field z normalized) moved_original (base z) cube_2 move_base_witness checked S_type S_gap
    (post_types z normalized z_type norm_type) (move_type initial_post (post_types z0 field z0_type field_type))
    base_type second tail) as middle.
  unfold relative_zero_over_type. cbn zeta. rewrite !post_unary_eq_comparison_type.
  split; [exact middle|].
  exact (target_transport_typed Sigma Gamma 1 (square_type z)
    (post_field z actual) (post_field z normalized) (base z) cube_1 normalized_over_tail
    checked S_type S_gap (post_types z actual z_type actual_type) (post_types z normalized z_type norm_type)
    base_type first middle).
Qed.

Definition normalized_over_transport_typed Sigma Gamma checked W_type X_type B_type p_type a_type b_type
    z0_type z_type lambda_type field_type over_type :=
  Logic.proj2 (normalized_over_components_typed Sigma Gamma checked W_type X_type B_type p_type a_type b_type
    z0_type z_type lambda_type field_type over_type).
End Over.

Section AtReflexivity.
Context (W X B p a b z0 field over : tm).
Local Definition reflexive := reflT (T W X B p a b) z0.
Local Definition square := square_type W X B p a b z0.
Local Definition source := relative_zero_field_type W X B p a b z0.
Local Definition first := actual W X B p a b z0 field z0 reflexive.
Local Definition second := normalized W X B p a b z0 field z0 reflexive.
Local Definition l := leg W X B p a b true z0.
Local Definition r := leg W X B p a b false z0.
Local Definition posting := post_field W X B p a b z0.
Local Definition cube x y c := term (post_unary_cube W X B a b l r x y c p).
Local Definition e := relative_zero_field_transport_beta W X B p a b z0 field.
Local Definition f := normalized_field_transport_reflexivity W X B p a b z0 field.
Local Definition c := relative_zero_transport_normalization W X B p a b z0 field z0 reflexive.
Local Definition cb := relative_zero_transport_normalization_beta W X B p a b z0 field.
Local Definition center_difference := equality_path_rebase false 1 source first field second e f.
Local Definition left_cap := unary_post_equality B p
  (Hom (Some ([W],X)) 1 [(Eq,a,b);(Eq,l,r);(Eq,first,second)])
  c center_difference cb.
Local Definition right_cap := post_cube_difference W X B p a b l r first field e second f.
Local Definition first_difference := equality_path_rebase false 1 square
  (posting first) (posting field) (posting second) (cube first field e) (cube second field f).
Local Definition first_beta := equality_path_rebase true 1 (eqT square (posting first) (posting second))
  (cube first second c) (cube first second center_difference) first_difference left_cap right_cap.
Local Definition moved := normal_move W X B p a b z0 (posting field) z0 reflexive.
Local Definition base0 := base W X B p a b z0.
Local Definition moved_b := normal_move W X B p a b z0 base0 z0 reflexive.
Local Definition base_left := on_base W X B p a b true z0.
Local Definition base_right := on_base W X B p a b false z0.
Local Definition left_change := normalized_base_leg_change W X B p a b z0 true z0 reflexive.
Local Definition right_change := normalized_base_leg_change W X B p a b z0 false z0 reflexive.
Local Definition ql := normalized_leg_change W X B p a b z0 true z0 reflexive.
Local Definition qr := normalized_leg_change W X B p a b z0 false z0 reflexive.
Local Definition lb := normalized_leg_beta W X B p a b z0 true.
Local Definition rb := normalized_leg_beta W X B p a b z0 false.
Local Definition eta t := post_square_boundary_point_center W X B p a b l r t ql qr lb rb.
Local Definition C2_alignment := post_square_boundary_point_alignment W X B p a b l r field ql qr lb rb.
Local Definition C2 := cube_2 W X B p a b z0 field z0 reflexive.
Local Definition C3 := cube_3 W X B p a b z0 field over z0 reflexive.
Local Definition C4 := cube_4 W X B p a b z0 z0 reflexive.
Local Definition tail := move_base_witness W X B p a b z0 field over z0 reflexive.
Local Definition tail1 := target_transport 1 square moved moved_b base0 C3 (eta base0).
Local Definition tail2 := target_transport 1 square moved (posting field) base0 (eta (posting field)) over.
Local Definition tail_beta := equality_path_rebase true 1 (cell Eq 1 square moved base0)
  tail tail1 tail2
  (target_transport_witness_change 1 square moved moved_b base0 C3 C4 (eta base0)
    (normalized_base_cube_beta W X B p a b z0))
  (post_square_boundary_point_naturality W X B p a b l r ql qr lb rb (posting field) base0 over).
Local Definition middle_beta :=
  target_transport_replace_difference 1 square (posting second) moved (posting field) base0
    C2 (cube second field f) (eta (posting field)) over tail
    C2_alignment tail_beta.
Definition normalized_over_transport_center :=
  target_transport_replace_difference 1 square (posting first) (posting second) (posting field) base0
    (cube first second c) (cube first field e) (cube second field f) over
    (normalized_over_tail W X B p a b z0 field over z0 reflexive) first_beta middle_beta.

Lemma normalized_over_transport_center_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) ->
  derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma B star) ->
  derivable Sigma (j_tm Gamma p (mapT X B)) ->
  derivable Sigma (j_tm Gamma a (mapT W X)) ->
  derivable Sigma (j_tm Gamma b (mapT W X)) ->
  derivable Sigma (j_tm Gamma z0 (T W X B p a b)) ->
  derivable Sigma (j_tm Gamma field source) ->
  derivable Sigma (j_tm Gamma over (relative_zero_over_type W X B p a b z0 field)) ->
  derivable Sigma (j_tm Gamma normalized_over_transport_center
    (eqT (relative_zero_over_type W X B p a b z0 first)
      (normalized_over_transport W X B p a b z0 field over z0 reflexive)
      (relative_zero_native_center W X B p a b z0 field over))).
Proof.
  intros checked W_type X_type B_type p_type a_type b_type z_type field_type over_type.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked z_type)) as T_type.
  pose proof (formed_higher_reflexivity_typed _ _ _ _ _ _ _ T_type z_type) as refl_type.
  destruct (relative_zero_base_comparison_typed W X B p a b z0 Sigma Gamma
    checked W_type X_type B_type p_type a_type b_type z_type) as [l_type [r_type base_type]].
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked field_type)) as S_type.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked base_type)) as square_ty.
  assert (S_gap : derivable Sigma (j_side (s_gap Eq 1 source)))
    by (eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]).
  assert (square_gap : derivable Sigma (j_side (s_gap Eq 1 square)))
    by (eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]).
  pose proof (relative_zero_field_transport_typed W X B p a b Sigma Gamma z0 z0 reflexive field
    checked W_type X_type B_type p_type a_type b_type z_type z_type refl_type field_type) as first_type.
  pose proof (normalized_field_transport_typed W X B p a b z0 field Sigma Gamma z0 reflexive
    checked W_type X_type B_type p_type a_type b_type z_type z_type refl_type field_type) as second_type.
  pose proof (relative_zero_field_transport_beta_typed W X B p a b Sigma Gamma z0 field
    checked W_type X_type B_type p_type a_type b_type z_type field_type) as e_type.
  pose proof (normalized_field_transport_reflexivity_typed W X B p a b z0 field Sigma Gamma
    checked W_type X_type B_type p_type a_type b_type z_type field_type) as f_type.
  pose proof (relative_zero_transport_normalization_typed W X B p a b z0 field Sigma Gamma z0 reflexive
    checked W_type X_type B_type p_type a_type b_type z_type z_type refl_type field_type) as c_type.
  pose proof (relative_zero_transport_normalization_beta_typed W X B p a b z0 field Sigma Gamma
    checked W_type X_type B_type p_type a_type b_type z_type field_type) as cb_type.
  assert (posting_type : forall x, derivable Sigma (j_tm Gamma x source) ->
    derivable Sigma (j_tm Gamma (posting x) square)).
  { intros x x_type.
    pose proof (post_unary_eq_comparison_typed Sigma Gamma W X B a b l r x p
      checked W_type X_type B_type p_type a_type b_type l_type r_type x_type) as posted.
    cbn zeta in posted. now rewrite post_unary_eq_comparison_type in posted. }
  assert (cube_typing : forall x y k, derivable Sigma (j_tm Gamma x source) ->
    derivable Sigma (j_tm Gamma y source) -> derivable Sigma (j_tm Gamma k (eqT source x y)) ->
    derivable Sigma (j_tm Gamma (cube x y k) (eqT square (posting x) (posting y)))).
  { intros x y k x_type y_type k_type.
    pose proof (post_unary_cube_typed Sigma Gamma W X B a b l r x y k p
      checked W_type X_type B_type p_type a_type b_type l_type r_type x_type y_type k_type) as posted.
    cbn zeta in posted. now rewrite post_unary_cube_type, post_unary_eq_comparison_type in posted. }
  pose proof (posting_type _ first_type) as post_first.
  pose proof (posting_type _ second_type) as post_second.
  pose proof (posting_type _ field_type) as post_field_type.
  pose proof (cube_typing _ _ _ first_type field_type e_type) as post_e.
  pose proof (cube_typing _ _ _ second_type field_type f_type) as post_f.
  pose proof (cube_typing _ _ _ first_type second_type c_type) as post_c.
  pose proof (equality_path_rebase_typed Sigma Gamma false 1 source first field second e f
    checked S_type S_gap first_type field_type second_type e_type f_type) as diff_type.
  assert (source_shape : forall x y, eqT source x y = cell Eq 1 source x y) by reflexivity.
  rewrite <- source_shape in diff_type.
  pose proof (cube_typing _ _ _ first_type second_type diff_type) as post_diff.
  pose proof (post_cube_difference_typed W X B p a b l r first field e Sigma Gamma second f
    checked W_type X_type B_type p_type a_type b_type l_type r_type first_type second_type field_type e_type f_type)
    as right_cap_type.
  assert (faces_eq : Forall (fun face : kind * tm * tm => fst (fst face) = Eq)
    [(Eq,a,b);(Eq,l,r);(Eq,first,second)]) by (repeat constructor).
  pose proof (unary_post_equality_typed Sigma Gamma W X B 1 _ p c center_difference cb
    checked faces_eq W_type X_type B_type p_type cb_type) as left_cap_type.
  assert (square_shape : forall x y, eqT square x y = cell Eq 1 square x y) by reflexivity.
  assert (first_beta_type : derivable Sigma (j_tm Gamma first_beta
    (eqT (cell Eq 1 square (posting first) (posting second)) (cube first second c) first_difference))).
  { unfold first_beta. rewrite square_shape.
    eapply equality_path_rebase_typed.
    - exact checked.
    - exact (Logic.proj2 (term_presupposition _ _ _ _ checked post_c)).
    - eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity].
    - exact post_c.
    - exact post_diff.
    - exact (equality_path_rebase_typed Sigma Gamma false 1 square _ _ _ _ _
        checked square_ty square_gap post_first post_field_type post_second post_e post_f).
    - exact left_cap_type.
    - exact right_cap_type. }
  destruct (normalized_leg_change_with_beta W X B p a b z0 Sigma Gamma true z0 reflexive
    checked W_type X_type B_type p_type a_type b_type z_type z_type refl_type) as [ql_type lb_type].
  destruct (normalized_leg_change_with_beta W X B p a b z0 Sigma Gamma false z0 reflexive
    checked W_type X_type B_type p_type a_type b_type z_type z_type refl_type) as [qr_type rb_type].
  pose proof (post_square_boundary_point_alignment_typed W X B p a b l r field Sigma Gamma ql qr lb rb
    checked W_type X_type B_type p_type a_type b_type l_type r_type field_type ql_type qr_type lb_type rb_type) as C2_beta.
  pose proof (normalized_base_cube_beta_typed W X B p a b z0 Sigma Gamma
    checked W_type X_type B_type p_type a_type b_type z_type) as C4_beta.
  assert (post_leg_type : forall which, derivable Sigma
    (j_tm Gamma (on_base W X B p a b which z0) (K W X B p a b))).
  { intro which. apply sphere_post_equation_typed; try assumption.
    apply RelativeZeroProjectionBeta.normalized_projection_typed; assumption. }
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked (post_leg_type true))) as K_type.
  assert (K_gap : derivable Sigma (j_side (s_gap Eq 1 (K W X B p a b))))
    by (eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]).
  pose proof (RelativeZeroNormalizedBaseCube.normalized_base_leg_change_typed W X B p a b z0 Sigma Gamma true z0 reflexive
    checked W_type X_type B_type p_type a_type b_type z_type z_type refl_type) as left_type.
  pose proof (RelativeZeroNormalizedBaseCube.normalized_base_leg_change_typed W X B p a b z0 Sigma Gamma false z0 reflexive
    checked W_type X_type B_type p_type a_type b_type z_type z_type refl_type) as right_type.
  unfold relative_zero_over_type in over_type. cbn zeta in over_type.
  rewrite post_unary_eq_comparison_type in over_type.
  assert (over_shape : derivable Sigma (j_tm Gamma over (cell Eq 1 square (posting field) base0)))
    by exact over_type.
  pose proof (post_square_boundary_point_naturality_typed W X B p a b l r ql qr lb rb (posting field)
    Sigma Gamma base0 over checked W_type X_type B_type p_type a_type b_type l_type r_type
    ql_type qr_type lb_type rb_type post_field_type base_type over_shape) as tail_natural.
  assert (move_type : forall x, derivable Sigma (j_tm Gamma x square) ->
    derivable Sigma (j_tm Gamma (normal_move W X B p a b z0 x z0 reflexive) square)).
  { intros x x_type. apply normalized_base_move_typed; assumption. }
  assert (eta_type : forall x, derivable Sigma (j_tm Gamma x square) ->
    derivable Sigma (j_tm Gamma (eta x) (cell Eq 1 square (normal_move W X B p a b z0 x z0 reflexive) x))).
  { intros x x_type. rewrite <- square_shape.
    exact (post_square_boundary_point_center_typed W X B p a b l r x Sigma Gamma ql qr lb rb
      checked W_type X_type B_type p_type a_type b_type l_type r_type x_type ql_type qr_type lb_type rb_type). }
  pose proof (normalized_posted_field_typed W X B p a b z0 field Sigma Gamma z0 reflexive
    checked W_type X_type B_type p_type a_type b_type z_type z_type refl_type field_type) as C2_type.
  pose proof (equality_endpoint_transport_path_change_typed 1 (K W X B p a b) base_left base_right
    base_left base_right left_change right_change Sigma Gamma (posting field) base0 over
    checked K_type K_gap (post_leg_type true) (post_leg_type false) (post_leg_type true) (post_leg_type false)
    left_type right_type post_field_type base_type over_shape) as C3_type.
  pose proof (normalized_base_cube_typed W X B p a b z0 Sigma Gamma z0 reflexive
    checked W_type X_type B_type p_type a_type b_type z_type z_type refl_type) as C4_type.
  pose proof (move_type _ post_field_type) as moved_type.
  pose proof (move_type _ base_type) as moved_b_type.
  pose proof (eta_type _ post_field_type) as eta_first_type.
  pose proof (eta_type _ base_type) as eta_base_type.
  pose proof (target_transport_typed Sigma Gamma 1 square moved moved_b base0 C3 C4
    checked square_ty square_gap moved_type moved_b_type base_type C3_type C4_type) as tail_type.
  pose proof (target_transport_typed Sigma Gamma 1 square moved moved_b base0 C3 (eta base0)
    checked square_ty square_gap moved_type moved_b_type base_type C3_type eta_base_type) as tail1_type.
  pose proof (target_transport_typed Sigma Gamma 1 square moved (posting field) base0 (eta (posting field)) over
    checked square_ty square_gap moved_type post_field_type base_type eta_first_type over_shape) as tail2_type.
  pose proof (target_transport_witness_change_typed 1 square moved moved_b base0 C3 Sigma Gamma C4 (eta base0)
    (normalized_base_cube_beta W X B p a b z0)
    checked square_ty square_gap moved_type moved_b_type base_type C3_type C4_type eta_base_type C4_beta) as tail_change.
  assert (tail_beta_type : derivable Sigma (j_tm Gamma tail_beta (eqT (cell Eq 1 square moved base0) tail tail2))).
  { change (derivable Sigma (j_tm Gamma tail_beta (cell Eq 1 (cell Eq 1 square moved base0) tail tail2))).
    unfold tail_beta.
    eapply equality_path_rebase_typed; try eassumption.
    - exact (Logic.proj2 (term_presupposition _ _ _ _ checked tail_type)).
    - eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]. }
  pose proof (target_transport_replace_difference_typed 1 square (posting second) moved (posting field) base0
    C2 (cube second field f) (eta (posting field)) over tail
    C2_alignment tail_beta Sigma Gamma
    checked square_ty square_gap post_second moved_type post_field_type base_type C2_type post_f eta_first_type
    over_shape tail_type C2_beta tail_beta_type) as middle_beta_type.
  pose proof (target_transport_typed Sigma Gamma 1 square (posting second) moved base0 C2 tail
    checked square_ty square_gap post_second moved_type base_type C2_type tail_type) as middle_type.
  exact (target_transport_replace_difference_typed 1 square (posting first) (posting second) (posting field) base0
    (cube first second c) (cube first field e) (cube second field f) over
    (normalized_over_tail W X B p a b z0 field over z0 reflexive) first_beta middle_beta Sigma Gamma
    checked square_ty square_gap post_first post_second post_field_type base_type post_c post_e post_f
    over_shape middle_type first_beta_type middle_beta_type).
Qed.
End AtReflexivity.

Lemma normalized_over_transport_substitution rho W X B p a b z0 field over z lambda :
  sub rho (normalized_over_transport W X B p a b z0 field over z lambda) =
  normalized_over_transport (sub rho W) (sub rho X) (sub rho B) (sub rho p) (sub rho a) (sub rho b)
    (sub rho z0) (sub rho field) (sub rho over) (sub rho z) (sub rho lambda).
Proof.
  unfold normalized_over_transport, normalized_over_tail, move_base_witness.
  rewrite !target_transport_substitution.
  unfold cube_1,cube_2,cube_3,cube_4,moved_original,moved_base,normal_move,initial_post,actual,normalized.
  rewrite normalized_posted_field_substitution, normalized_base_cube_substitution,
    equality_endpoint_transport_path_change_substitution, !normalized_base_move_substitution.
  unfold post_field,base,square_type,K,on_base,leg,DiagonalRetractionPasting.post.
  rewrite post_cube_term_substitution, relative_zero_transport_normalization_substitution,
    !normalized_posted_square_substitution, !relative_zero_field_transport_substitution,
    !normalized_field_transport_substitution, !normalized_base_leg_change_substitution.
  now rewrite !relative_zero_base_comparison_substitution, !subst_eqm, !subst_eqq, !subst_thenm,
    !DiagonalPathSubstitution.post_equation_substitution, !normalized_projection_substitution.
Qed.

Section Identify.
Context (W X B p a b z0 field over : tm).
Local Definition carrier := T W X B p a b.
Local Definition E := diagonal_path_equality_context W X B p a b z0.
Local Definition closed_branch := relative_zero_native_center W X B p a b z0 field over.
Local Definition over_type z q :=
  relative_zero_over_type W X B p a b z (relative_zero_field_transport W X B p a b z0 z q field).
Local Definition normalized_over z q := normalized_over_transport W X B p a b z0 field over z q.
Local Definition actual_over z q := relative_zero_transport_with_center W X B p a b z0 z q field closed_branch.
Local Definition comparison_type z q := eqT (over_type z q) (normalized_over z q) (actual_over z q).
Local Definition comparison_center :=
  equality_path_rebase false 1 (over_type z0 (reflexive W X B p a b z0))
    (normalized_over z0 (reflexive W X B p a b z0)) closed_branch
    (actual_over z0 (reflexive W X B p a b z0))
    (normalized_over_transport_center W X B p a b z0 field over)
    (relative_zero_transport_with_center_beta W X B p a b z0 field closed_branch).
Local Definition comparison_motive :=
  eqT (relative_zero_over_type (wk 2 W) (wk 2 X) (wk 2 B) (wk 2 p) (wk 2 a) (wk 2 b) (var 1)
        (relative_zero_field_transport (wk 2 W) (wk 2 X) (wk 2 B) (wk 2 p) (wk 2 a) (wk 2 b) (wk 2 z0) (var 1) (var 0) (wk 2 field)))
    (normalized_over_transport (wk 2 W) (wk 2 X) (wk 2 B) (wk 2 p) (wk 2 a) (wk 2 b) (wk 2 z0) (wk 2 field) (wk 2 over) (var 1) (var 0))
    (relative_zero_transport_with_center (wk 2 W) (wk 2 X) (wk 2 B) (wk 2 p) (wk 2 a) (wk 2 b) (wk 2 z0) (var 1) (var 0) (wk 2 field)
       (wk 2 closed_branch)).

Definition normalized_over_transport_agrees z q :=
  con (ordinary_motive (ePt true 1 carrier z0)) comparison_motive comparison_center [q;z].

Local Lemma comparison_at z q : comparison_motive[^ [q;z]] = comparison_type z q.
Proof.
  unfold comparison_motive,comparison_type,over_type,normalized_over,actual_over.
  rewrite subst_eqT, relative_zero_over_type_substitution, relative_zero_field_transport_substitution,
    normalized_over_transport_substitution, relative_zero_transport_with_center_substitution.
  now rewrite !(SourceSubstitution.subst_args_cancel_wk [q;z]).
Qed.

Theorem normalized_over_transport_agrees_typed Sigma Gamma z q :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) ->
  derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma B star) ->
  derivable Sigma (j_tm Gamma p (mapT X B)) ->
  derivable Sigma (j_tm Gamma a (mapT W X)) ->
  derivable Sigma (j_tm Gamma b (mapT W X)) ->
  derivable Sigma (j_tm Gamma z0 carrier) ->
  derivable Sigma (j_tm Gamma z carrier) ->
  derivable Sigma (j_tm Gamma q (eqT carrier z0 z)) ->
  derivable Sigma (j_tm Gamma field (relative_zero_field_type W X B p a b z0)) ->
  derivable Sigma (j_tm Gamma over (relative_zero_over_type W X B p a b z0 field)) ->
  derivable Sigma (j_tm Gamma (normalized_over_transport_agrees z q) (comparison_type z q)).
Proof.
  intros checked W_type X_type B_type p_type a_type b_type z0_type z_type q_type field_type r_type.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked z0_type)) as carrier_type.
  assert (gap : derivable Sigma (j_side (s_gap Eq 1 carrier)))
    by (eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]).
  pose proof (equality_point_argument_action Sigma Gamma true 1 carrier z0 z q
    checked carrier_type z0_type gap z_type q_type) as [frame _].
  change (derivable Sigma (j_ctx (E ++ Gamma))) in frame.
  pose proof (relative_zero_native_center_typed W X B p a b z0 field over Sigma Gamma
    checked W_type X_type B_type p_type a_type b_type z0_type field_type r_type) as branch_type.
  destruct (diagonal_path_equality_context_arguments W X B p a b z0 Sigma Gamma
    checked frame W_type X_type B_type p_type a_type b_type z0_type)
    as (W' & X' & B' & p' & a' & b' & z0' & z' & q').
  pose proof (weaken_typed_term_aligned _ _ E _ _ checked frame field_type) as field'.
  pose proof (weaken_typed_term_aligned _ _ E _ _ checked frame r_type) as r'.
  pose proof (weaken_typed_term_aligned _ _ E _ _ checked frame branch_type) as branch'.
  cbn [E diagonal_path_equality_context length] in field',r',branch'.
  unfold wk_ty in field',r',branch'.
  rewrite ren_ty_as_sub, relative_zero_field_type_substitution, <- !wk_as_sub in field'.
  rewrite ren_ty_as_sub, relative_zero_over_type_substitution, <- !wk_as_sub in r'.
  change (derivable Sigma (j_tm (E ++ Gamma) (wk 2 closed_branch)
    (wk_ty 2 (relative_zero_over_type W X B p a b z0
      (relative_zero_field_transport W X B p a b z0 z0 (reflexive W X B p a b z0) field))))) in branch'.
  unfold wk_ty,reflexive,T,D,d in branch'.
  rewrite ren_ty_as_sub, relative_zero_over_type_substitution, relative_zero_field_transport_substitution,
    subst_reflT, subst_eqm, !subst_thenm, !diagonal_substitution, !pull_substitution, <- !wk_as_sub in branch'.
  pose proof (normalized_over_transport_typed (wk 2 W) (wk 2 X) (wk 2 B) (wk 2 p) (wk 2 a) (wk 2 b)
    (wk 2 z0) (wk 2 field) (wk 2 over) (var 1) (var 0) Sigma (E ++ Gamma)
    checked W' X' B' p' a' b' z0' z' q' field' r') as normal.
  destruct (relative_zero_transport_with_center_typed (wk 2 W) (wk 2 X) (wk 2 B) (wk 2 p) (wk 2 a) (wk 2 b)
    (wk 2 z0) Sigma (E ++ Gamma) (var 1) (var 0) (wk 2 field) (wk 2 closed_branch)
    checked W' X' B' p' a' b' z0' z' q' field' branch') as [actual_typed _].
  assert (motive_type : derivable Sigma (j_ty (E ++ Gamma) comparison_motive)).
  { unfold comparison_motive. apply equality_type_formation_at_last_gap; [|exact normal|exact actual_typed].
    exact (Logic.proj2 (term_presupposition _ _ _ _ checked normal)). }
  assert (motive_cells : derivable Sigma (j_side (s_cells comparison_motive)))
    by (eapply derive; [apply r_side|constructor]; discriminate).
  pose proof (formed_higher_reflexivity_typed _ _ _ _ _ _ _ carrier_type z0_type) as identity.
  destruct (relative_zero_transport_with_center_typed W X B p a b z0 Sigma Gamma z0 (reflexive W X B p a b z0)
    field closed_branch checked W_type X_type B_type p_type a_type b_type z0_type z0_type identity field_type branch_type)
    as [center_actual center_beta].
  pose proof (normalized_over_transport_typed W X B p a b z0 field over z0 (reflexive W X B p a b z0) Sigma Gamma
    checked W_type X_type B_type p_type a_type b_type z0_type z0_type identity field_type r_type) as center_normal.
  pose proof (normalized_over_transport_center_typed W X B p a b z0 field over Sigma Gamma
    checked W_type X_type B_type p_type a_type b_type z0_type field_type r_type) as center_normal_beta.
  assert (center : derivable Sigma (j_tm Gamma comparison_center (comparison_motive[^ eq_point_data 1 carrier z0]))).
  { unfold eq_point_data. rewrite comparison_at.
    change (derivable Sigma (j_tm Gamma comparison_center
      (cell Eq 1 (over_type z0 (reflT carrier z0)) (normalized_over z0 (reflT carrier z0)) (actual_over z0 (reflT carrier z0))))).
    unfold comparison_center. apply equality_path_rebase_typed.
    - exact checked.
    - exact (Logic.proj2 (term_presupposition _ _ _ _ checked center_normal)).
    - eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity].
    - exact center_normal.
    - exact branch_type.
    - exact center_actual.
    - exact center_normal_beta.
    - exact center_beta. }
  unfold normalized_over_transport_agrees. rewrite <- comparison_at.
  now apply equality_point_elimination_typed.
Qed.
End Identify.
