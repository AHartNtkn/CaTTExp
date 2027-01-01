(* Native cube posting preserves composition of paths between squares. *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import DiagonalRetractionPasting EqualityDifferenceReadback EqualityPathTransport
  EqualityTargetTransportLaws EqualityTransportPrefixCancellation PostCubeDifference PostUnaryCube
  PostUnaryEqComparison Presupposition ResultTypeFormation UnaryPostEqualityAction UnaryPostWhiskSyntax UnaryPostWhiskTemplate.
Import ListNotations.
Local Opaque thenm postc glue pull_sg cone_beta.

Section Post.
Context (W X B p a b l r : tm).
Local Definition U := eqq W X a b l r.
Local Definition K := eqq W B (thenm W X B a p) (thenm W X B b p)
  (DiagonalRetractionPasting.post W X B a b p l) (DiagonalRetractionPasting.post W X B a b p r).
Local Definition image t := term (post_unary_eq_comparison W X B a b l r t p).
Local Definition cube x y c := term (post_unary_cube W X B a b l r x y c p).
Local Definition H := Hom (Some ([W], X)) 1 [(Eq,a,b);(Eq,l,r)].

Definition post_cube_path_change u v e f c := unary_post_equality B p (with_face H Eq u v) e f c.

Section Typing.
Context (Sigma : list opaque) (Gamma : list ty).
Context (checked : definitions_ok Sigma)
  (W_type : derivable Sigma (j_tm Gamma W star)) (X_type : derivable Sigma (j_tm Gamma X star))
  (B_type : derivable Sigma (j_tm Gamma B star)) (p_type : derivable Sigma (j_tm Gamma p (mapT X B)))
  (a_type : derivable Sigma (j_tm Gamma a (mapT W X))) (b_type : derivable Sigma (j_tm Gamma b (mapT W X)))
  (l_type : derivable Sigma (j_tm Gamma l (eqm W X a b))) (r_type : derivable Sigma (j_tm Gamma r (eqm W X a b))).

Local Lemma image_type t :
  derivable Sigma (j_tm Gamma t U) -> derivable Sigma (j_tm Gamma (image t) K).
Proof.
  intros t_type. pose proof (post_unary_eq_comparison_typed Sigma Gamma W X B a b l r t p
    checked W_type X_type B_type p_type a_type b_type l_type r_type t_type) as posted.
  cbn zeta in posted. rewrite post_unary_eq_comparison_type in posted. exact posted.
Qed.

Local Lemma cube_type x y c :
  derivable Sigma (j_tm Gamma x U) -> derivable Sigma (j_tm Gamma y U) ->
  derivable Sigma (j_tm Gamma c (eqT U x y)) ->
  derivable Sigma (j_tm Gamma (cube x y c) (eqT K (image x) (image y))).
Proof.
  intros x_type y_type c_type.
  pose proof (post_unary_cube_typed Sigma Gamma W X B a b l r x y c p
    checked W_type X_type B_type p_type a_type b_type l_type r_type x_type y_type c_type) as posted.
  cbn zeta in posted. rewrite post_unary_cube_type, post_unary_eq_comparison_type in posted. exact posted.
Qed.

Lemma post_cube_path_change_typed u v e f c :
  derivable Sigma (j_tm Gamma e (eqT U u v)) ->
  derivable Sigma (j_tm Gamma c (eqT (eqT U u v) e f)) ->
  derivable Sigma (j_tm Gamma (post_cube_path_change u v e f c)
    (eqT (eqT K (image u) (image v)) (cube u v e) (cube u v f))).
Proof.
  intros e_type c_type.
  set (landing := with_face H Eq u v).
  assert (all : Forall (fun face : kind * tm * tm => fst (fst face) = Eq) (faces landing)) by repeat constructor.
  pose proof (unary_post_equality_typed Sigma Gamma W X B 1 (faces landing) p e f c
    checked all W_type X_type B_type p_type c_type) as posted_cap.
  cbn zeta in posted_cap.
  change (derivable Sigma (j_tm Gamma (post_cube_path_change u v e f c)
    (cell Eq 1 (ty_of (unary_post_result_hom B p landing)) (cube u v e) (cube u v f)))) in posted_cap.
  unfold landing in posted_cap.
  rewrite unary_post_result_type_snoc in posted_cap.
  assert (boundary_type : ty_of (unary_post_result_hom B p H) = K).
  { rewrite <- (unary_post_whisk_hom H u B p ltac:(discriminate)).
    change (ty_of (hom_of (post_unary_eq_comparison W X B a b l r u p)) = K).
    apply post_unary_eq_comparison_type. }
  now rewrite boundary_type in posted_cap.
Qed.
End Typing.

Section Compose.
Context (u v w e f : tm).
Local Definition h := target_transport 1 U u v w e f.
Local Definition difference := equality_path_rebase false 1 U u w v h f.
Local Definition readback := equality_difference_readback 1 U u v w h f.
Local Definition prefix := target_transport_cancel_prefix 1 U u v w f difference e readback.
Local Definition mapped_prefix := post_cube_path_change u v difference e prefix.
Local Definition mapped_difference := post_cube_difference W X B p a b l r u w h v f.

Definition post_cube_transport :=
  target_transport_from_two_differences 1 K (image u) (image v) (image w)
    (cube u v e) (cube v w f) (cube u w h) (cube u v difference) mapped_prefix mapped_difference.

Theorem post_cube_transport_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) ->
  derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma B star) ->
  derivable Sigma (j_tm Gamma p (mapT X B)) ->
  derivable Sigma (j_tm Gamma a (mapT W X)) ->
  derivable Sigma (j_tm Gamma b (mapT W X)) ->
  derivable Sigma (j_tm Gamma l (eqm W X a b)) ->
  derivable Sigma (j_tm Gamma r (eqm W X a b)) ->
  derivable Sigma (j_tm Gamma u U) ->
  derivable Sigma (j_tm Gamma v U) ->
  derivable Sigma (j_tm Gamma w U) ->
  derivable Sigma (j_tm Gamma e (eqT U u v)) ->
  derivable Sigma (j_tm Gamma f (eqT U v w)) ->
  derivable Sigma (j_tm Gamma post_cube_transport
    (eqT (eqT K (image u) (image w))
      (target_transport 1 K (image u) (image v) (image w) (cube u v e) (cube v w f))
      (cube u w h))).
Proof.
  intros checked W_type X_type B_type p_type a_type b_type l_type r_type u_type v_type w_type e_type f_type.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked u_type)) as U_type.
  assert (U_gap : derivable Sigma (j_side (s_gap Eq 1 U)))
    by (eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]).
  pose proof (target_transport_typed Sigma Gamma 1 U u v w e f checked U_type U_gap u_type v_type w_type e_type f_type) as h_type.
  pose proof (equality_path_rebase_typed Sigma Gamma false 1 U u w v h f
    checked U_type U_gap u_type w_type v_type h_type f_type) as diff_type.
  pose proof (equality_difference_readback_typed Sigma Gamma 1 U u v w h f
    checked U_type U_gap u_type v_type w_type h_type f_type) as back_type.
  pose proof (target_transport_cancel_prefix_typed 1 U u v w f difference e readback Sigma Gamma
    checked U_type U_gap u_type v_type w_type f_type diff_type e_type back_type) as prefix_type.
  pose proof (post_cube_path_change_typed Sigma Gamma checked W_type X_type B_type p_type _ _ _ _ _
    diff_type prefix_type) as mapped_prefix_type.
  pose proof (post_cube_difference_typed W X B p a b l r u w h Sigma Gamma v f
    checked W_type X_type B_type p_type a_type b_type l_type r_type u_type v_type w_type h_type f_type) as mapped_difference_type.
  pose proof (image_type Sigma Gamma checked W_type X_type B_type p_type a_type b_type l_type r_type) as on_image.
  pose proof (cube_type Sigma Gamma checked W_type X_type B_type p_type a_type b_type l_type r_type) as on_cube.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked (on_image _ u_type))) as K_type.
  assert (K_gap : derivable Sigma (j_side (s_gap Eq 1 K)))
    by (eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]).
  exact (target_transport_from_two_differences_typed 1 K (image u) (image v) (image w)
    (cube u v e) (cube v w f) (cube u w h) (cube u v difference) mapped_prefix mapped_difference Sigma Gamma
    checked K_type K_gap (on_image _ u_type) (on_image _ v_type) (on_image _ w_type)
    (on_cube _ _ _ u_type v_type e_type) (on_cube _ _ _ v_type w_type f_type) (on_cube _ _ _ u_type w_type h_type)
    (on_cube _ _ _ u_type v_type diff_type) mapped_prefix_type mapped_difference_type).
Qed.
End Compose.

Section Compare.
Context (Sigma : list opaque) (Gamma : list ty).
Context (checked : definitions_ok Sigma)
  (W_type : derivable Sigma (j_tm Gamma W star)) (X_type : derivable Sigma (j_tm Gamma X star))
  (B_type : derivable Sigma (j_tm Gamma B star)) (p_type : derivable Sigma (j_tm Gamma p (mapT X B)))
  (a_type : derivable Sigma (j_tm Gamma a (mapT W X))) (b_type : derivable Sigma (j_tm Gamma b (mapT W X)))
  (l_type : derivable Sigma (j_tm Gamma l (eqm W X a b))) (r_type : derivable Sigma (j_tm Gamma r (eqm W X a b))).
Context (x x' n n' h L M c d C cap : tm).
Local Definition delta := equality_path_rebase false 1 U x h x' c d.
Local Definition LC := target_transport 1 U x n n' L C.
Local Definition DM := target_transport 1 U x x' n' delta M.
Local Definition posted_delta := cube x x' delta.
Local Definition base_delta := equality_path_rebase false 1 K (image x) (image h) (image x') (cube x h c) (cube x' h d).
Local Definition posted_left := target_transport 1 K (image x) (image n) (image n') (cube x n L) (cube n n' C).
Local Definition posted_right := target_transport 1 K (image x) (image x') (image n') posted_delta (cube x' n' M).
Local Definition base_right := target_transport 1 K (image x) (image x') (image n') base_delta (cube x' n' M).
Local Definition span := eqT K (image x) (image n').

Theorem post_cube_transport_square_typed :
  derivable Sigma (j_tm Gamma x U) ->
  derivable Sigma (j_tm Gamma x' U) ->
  derivable Sigma (j_tm Gamma n U) ->
  derivable Sigma (j_tm Gamma n' U) ->
  derivable Sigma (j_tm Gamma h U) ->
  derivable Sigma (j_tm Gamma L (eqT U x n)) ->
  derivable Sigma (j_tm Gamma M (eqT U x' n')) ->
  derivable Sigma (j_tm Gamma c (eqT U x h)) ->
  derivable Sigma (j_tm Gamma d (eqT U x' h)) ->
  derivable Sigma (j_tm Gamma C (eqT U n n')) ->
  derivable Sigma (j_tm Gamma cap (eqT (eqT U x n') LC DM)) ->
  exists comparison, derivable Sigma (j_tm Gamma comparison (eqT span posted_left base_right)).
Proof.
  intros x_type x'_type n_type n'_type h_type L_type M_type c_type d_type C_type cap_type.
  pose proof (image_type Sigma Gamma checked W_type X_type B_type p_type a_type b_type l_type r_type) as on_image.
  pose proof (cube_type Sigma Gamma checked W_type X_type B_type p_type a_type b_type l_type r_type) as on_cube.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked x_type)) as U_type.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked (on_image _ x_type))) as K_type.
  assert (U_gap : derivable Sigma (j_side (s_gap Eq 1 U)))
    by (eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]).
  assert (K_gap : derivable Sigma (j_side (s_gap Eq 1 K)))
    by (eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]).
  pose proof (equality_path_rebase_typed Sigma Gamma false 1 U x h x' c d
    checked U_type U_gap x_type h_type x'_type c_type d_type) as delta_type.
  pose proof (target_transport_typed Sigma Gamma 1 U _ _ _ _ _
    checked U_type U_gap x_type n_type n'_type L_type C_type) as LC_type.
  pose proof (target_transport_typed Sigma Gamma 1 U _ _ _ _ _
    checked U_type U_gap x_type x'_type n'_type delta_type M_type) as DM_type.
  pose proof (post_cube_transport_typed x n n' L C Sigma Gamma checked W_type X_type B_type p_type a_type b_type l_type r_type
    x_type n_type n'_type L_type C_type) as left_beta.
  pose proof (post_cube_transport_typed x x' n' delta M Sigma Gamma checked W_type X_type B_type p_type a_type b_type l_type r_type
    x_type x'_type n'_type delta_type M_type) as right_beta.
  pose proof (post_cube_path_change_typed Sigma Gamma checked W_type X_type B_type p_type x n' LC DM cap LC_type cap_type)
    as middle.
  pose proof (post_cube_difference_typed W X B p a b l r x h c Sigma Gamma x' d
    checked W_type X_type B_type p_type a_type b_type l_type r_type x_type x'_type h_type c_type d_type) as diff_beta.
  pose proof (on_image _ x_type) as ix.
  pose proof (on_image _ x'_type) as ix'.
  pose proof (on_image _ n_type) as in_.
  pose proof (on_image _ n'_type) as in'.
  pose proof (on_image _ h_type) as ih.
  pose proof (on_cube _ _ _ x_type x'_type delta_type) as posted_delta_type.
  pose proof (on_cube _ _ _ x'_type n'_type M_type) as posted_M_type.
  pose proof (equality_path_rebase_typed Sigma Gamma false 1 K (image x) (image h) (image x')
    (cube x h c) (cube x' h d) checked K_type K_gap ix ih ix'
    (on_cube _ _ _ x_type h_type c_type) (on_cube _ _ _ x'_type h_type d_type)) as base_delta_type.
  pose proof (target_transport_path_change_typed 1 K (image x) (image x') (image n') (cube x' n' M)
    Sigma Gamma posted_delta base_delta (post_cube_difference W X B p a b l r x h c x' d)
    checked K_type K_gap ix ix' in' posted_M_type posted_delta_type base_delta_type diff_beta) as last.
  pose proof (on_cube _ _ _ x_type n'_type LC_type) as post_LC_type.
  pose proof (on_cube _ _ _ x_type n'_type DM_type) as post_DM_type.
  pose proof (target_transport_typed Sigma Gamma 1 K _ _ _ _ _
    checked K_type K_gap ix in_ in' (on_cube _ _ _ x_type n_type L_type) (on_cube _ _ _ n_type n'_type C_type)) as posted_left_type.
  pose proof (target_transport_typed Sigma Gamma 1 K _ _ _ _ _
    checked K_type K_gap ix ix' in' posted_delta_type posted_M_type) as posted_right_type.
  pose proof (target_transport_typed Sigma Gamma 1 K _ _ _ _ _
    checked K_type K_gap ix ix' in' base_delta_type posted_M_type) as base_right_type.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked post_LC_type)) as span_type.
  assert (span_gap : derivable Sigma (j_side (s_gap Eq 1 span)))
    by (eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]).
  assert (shape : forall x y, eqT span x y = cell Eq 1 span x y) by reflexivity.
  change (derivable Sigma (j_tm Gamma (post_cube_transport x n n' L C)
    (eqT span posted_left (cube x n' LC)))) in left_beta.
  change (derivable Sigma (j_tm Gamma (post_cube_transport x x' n' delta M)
    (eqT span posted_right (cube x n' DM)))) in right_beta.
  change (derivable Sigma (j_tm Gamma (post_cube_path_change x n' LC DM cap)
    (eqT span (cube x n' LC) (cube x n' DM)))) in middle.
  change (derivable Sigma (j_tm Gamma
    (target_transport_path_change 1 K (image x) (image x') (image n') (cube x' n' M)
      posted_delta base_delta (post_cube_difference W X B p a b l r x h c x' d))
    (eqT span posted_right base_right))) in last.
  rewrite shape in left_beta,right_beta,middle,last |- *.
  pose proof (equality_path_rebase_typed Sigma Gamma true 1 span _ _ _ _ _
    checked span_type span_gap posted_left_type post_LC_type post_DM_type left_beta middle) as head.
  pose proof (equality_path_rebase_typed Sigma Gamma false 1 span _ _ _ _ _
    checked span_type span_gap posted_left_type post_DM_type posted_right_type head right_beta) as across.
  eexists. exact (equality_path_rebase_typed Sigma Gamma true 1 span _ _ _ _ _
    checked span_type span_gap posted_left_type posted_right_type base_right_type across last).
Qed.
End Compare.
End Post.
