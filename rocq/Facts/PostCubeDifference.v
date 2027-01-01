(* Native posting preserves the difference of parallel paths of squares. *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ConeSubstitution DiagonalPathSubstitution DiagonalRetractionPasting
  EqualityPathTransport EqualityPointElimination EqualityTargetTransportLaws EqualityTelescopeFormation
  PasteSubstitution PostCubeReflexivity PostUnaryCube PostUnaryEqComparison
  RenamingSound RenamingSyntax RenamingSubstitution ResultTypeFormation SourceSubstitution TypedRenaming UnaryPostEqualityAction UnaryPostWhiskSyntax UnaryPostWhiskTemplate.
Import ListNotations.
Local Opaque thenm postc glue pull_sg.

Section Difference.
Context (W X B p a b l r u w e : tm).
Local Definition U := eqq W X a b l r.
Local Definition K := eqq W B (thenm W X B a p) (thenm W X B b p)
  (DiagonalRetractionPasting.post W X B a b p l) (DiagonalRetractionPasting.post W X B a b p r).
Local Definition image t := term (post_unary_eq_comparison W X B a b l r t p).
Local Definition cube x y c := term (post_unary_cube W X B a b l r x y c p).
Local Definition H := Hom (Some ([W], X)) 1 [(Eq,a,b);(Eq,l,r)].
Local Definition landing := with_face H Eq u w.
Local Definition idw := reflT U w.
Local Definition refl_image := reflT K (image w).
Local Definition outer := eqq W B (thenm W X B a p) (thenm W X B b p)
  (DiagonalRetractionPasting.post W X B a b p l) (DiagonalRetractionPasting.post W X B a b p r).
Local Definition span := eqT outer (image u) (image w).
Local Definition edge := cube u w e.
Local Definition refl_post := cube w w idw.
Local Definition difference := equality_path_rebase false 1 U u w w e idw.
Local Definition at_source := cube u w difference.
Local Definition at_base := equality_path_rebase false 1 K (image u) (image w) (image w) edge refl_post.
Local Definition difference_beta := equality_path_rebase_unit 1 U u w e.
Local Definition left_cap := unary_post_equality B p landing difference e difference_beta.
Local Definition right_cap := equality_path_rebase_from_unit 1 K (image u) (image w) edge refl_post
  (post_cube_reflexivity W X B p a b l r w).
Local Definition center := equality_path_rebase false 1 span at_source edge at_base left_cap right_cap.

Local Lemma center_typed Sigma Gamma :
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
  derivable Sigma (j_tm Gamma w U) ->
  derivable Sigma (j_tm Gamma e (eqT U u w)) ->
  derivable Sigma (j_tm Gamma center (eqT span at_source at_base)).
Proof.
  intros checked W_type X_type B_type p_type a_type b_type l_type r_type u_type w_type e_type.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked w_type)) as U_type.
  assert (U_gap : derivable Sigma (j_side (s_gap Eq 1 U)))
    by (eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]).
  pose proof (formed_higher_reflexivity_typed _ _ _ _ _ _ _ U_type w_type) as id_type.
  pose proof (equality_path_rebase_typed Sigma Gamma false 1 U u w w e idw
    checked U_type U_gap u_type w_type w_type e_type id_type) as diff_type.
  pose proof (equality_path_rebase_unit_typed 1 U u w e Sigma Gamma checked U_type U_gap
    u_type w_type e_type) as diff_beta.
  assert (image_type : forall t, derivable Sigma (j_tm Gamma t U) -> derivable Sigma (j_tm Gamma (image t) K)).
  { intros t t_type.
    pose proof (post_unary_eq_comparison_typed Sigma Gamma W X B a b l r t p
      checked W_type X_type B_type p_type a_type b_type l_type r_type t_type) as posted.
    cbn zeta in posted. rewrite post_unary_eq_comparison_type in posted. exact posted. }
  assert (cube_type : forall x y c, derivable Sigma (j_tm Gamma x U) -> derivable Sigma (j_tm Gamma y U) ->
    derivable Sigma (j_tm Gamma c (eqT U x y)) ->
    derivable Sigma (j_tm Gamma (cube x y c) (eqT K (image x) (image y)))).
  { intros x y c x_type y_type c_type.
    pose proof (post_unary_cube_typed Sigma Gamma W X B a b l r x y c p
      checked W_type X_type B_type p_type a_type b_type l_type r_type x_type y_type c_type) as posted.
    cbn zeta in posted. rewrite post_unary_cube_type, post_unary_eq_comparison_type in posted. exact posted. }
  pose proof (image_type u u_type) as iu.
  pose proof (image_type w w_type) as iw.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked iw)) as K_type.
  assert (K_gap : derivable Sigma (j_side (s_gap Eq 1 K)))
    by (eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]).
  pose proof (cube_type u w e u_type w_type e_type) as edge_type.
  pose proof (cube_type w w idw w_type w_type id_type) as refl_post_type.
  pose proof (cube_type u w difference u_type w_type diff_type) as source_type.
  pose proof (equality_path_rebase_typed Sigma Gamma false 1 K (image u) (image w) (image w) edge refl_post
    checked K_type K_gap iu iw iw edge_type refl_post_type) as base_type.
  assert (all : Forall (fun face : kind * tm * tm => fst (fst face) = Eq) (faces landing))
    by repeat constructor.
  pose proof (unary_post_equality_typed Sigma Gamma W X B 1 (faces landing) p difference e difference_beta
    checked all W_type X_type B_type p_type diff_beta) as posted_cap.
  cbn zeta in posted_cap.
  change (derivable Sigma (j_tm Gamma left_cap (cell Eq 1 (ty_of (unary_post_result_hom B p landing))
    at_source edge))) in posted_cap.
  unfold landing in posted_cap.
  rewrite unary_post_result_type_snoc in posted_cap.
  assert (boundary_type : ty_of (unary_post_result_hom B p H) = K).
  { rewrite <- (unary_post_whisk_hom H w B p ltac:(discriminate)).
    change (ty_of (hom_of (post_unary_eq_comparison W X B a b l r w p)) = K).
    apply post_unary_eq_comparison_type. }
  rewrite boundary_type in posted_cap.
  pose proof (post_cube_reflexivity_typed Sigma Gamma W X B p a b l r w
    W_type X_type B_type p_type a_type b_type l_type r_type w_type) as reflexive.
  pose proof (equality_path_rebase_from_unit_typed 1 K (image u) (image w) edge Sigma Gamma refl_post
    (post_cube_reflexivity W X B p a b l r w) checked K_type K_gap iu iw edge_type refl_post_type reflexive)
    as compare_base.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked edge_type)) as span_type.
  assert (span_gap : derivable Sigma (j_side (s_gap Eq 1 span)))
    by (eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]).
  change (derivable Sigma (j_tm Gamma right_cap (cell Eq 1 span at_base edge))) in compare_base.
  exact (equality_path_rebase_typed Sigma Gamma false 1 span at_source edge at_base left_cap right_cap
    checked span_type span_gap source_type edge_type base_type posted_cap compare_base).
Qed.
End Difference.

Section General.
Context (W X B p a b l r u w e : tm).
Local Definition source := U W X a b l r.
Local Definition output := K W X B p a b l r.
Local Definition action := image W X B p a b l r.
Local Definition sent := cube W X B p a b l r.
Local Definition moved v f := equality_path_rebase false 1 source u w v e f.
Local Definition moved_in_base v f :=
  equality_path_rebase false 1 output (action u) (action w) (action v) (sent u w e) (sent v w f).
Local Definition cube_difference_type v f :=
  eqT (eqT output (action u) (action v)) (sent u v (moved v f)) (moved_in_base v f).

Local Lemma cube_difference_type_formed Sigma Gamma v f :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) ->
  derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma B star) ->
  derivable Sigma (j_tm Gamma p (mapT X B)) ->
  derivable Sigma (j_tm Gamma a (mapT W X)) ->
  derivable Sigma (j_tm Gamma b (mapT W X)) ->
  derivable Sigma (j_tm Gamma l (eqm W X a b)) ->
  derivable Sigma (j_tm Gamma r (eqm W X a b)) ->
  derivable Sigma (j_tm Gamma u source) ->
  derivable Sigma (j_tm Gamma v source) ->
  derivable Sigma (j_tm Gamma w source) ->
  derivable Sigma (j_tm Gamma e (eqT source u w)) ->
  derivable Sigma (j_tm Gamma f (eqT source v w)) ->
  derivable Sigma (j_ty Gamma (cube_difference_type v f)).
Proof.
  intros checked W_type X_type B_type p_type a_type b_type l_type r_type u_type v_type w_type e_type f_type.
  assert (post_type : forall t, derivable Sigma (j_tm Gamma t source) -> derivable Sigma (j_tm Gamma (action t) output)).
  { intros t t_type.
    pose proof (post_unary_eq_comparison_typed Sigma Gamma W X B a b l r t p
      checked W_type X_type B_type p_type a_type b_type l_type r_type t_type) as posted.
    cbn zeta in posted. rewrite post_unary_eq_comparison_type in posted. exact posted. }
  assert (cube_type : forall s t c, derivable Sigma (j_tm Gamma s source) -> derivable Sigma (j_tm Gamma t source) ->
    derivable Sigma (j_tm Gamma c (eqT source s t)) ->
    derivable Sigma (j_tm Gamma (sent s t c) (eqT output (action s) (action t)))).
  { intros s t c s_type t_type c_type.
    pose proof (post_unary_cube_typed Sigma Gamma W X B a b l r s t c p
      checked W_type X_type B_type p_type a_type b_type l_type r_type s_type t_type c_type) as posted.
    cbn zeta in posted. rewrite post_unary_cube_type, post_unary_eq_comparison_type in posted. exact posted. }
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked u_type)) as source_type.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked (post_type u u_type))) as output_type.
  assert (source_gap : derivable Sigma (j_side (s_gap Eq 1 source)))
    by (eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]).
  assert (output_gap : derivable Sigma (j_side (s_gap Eq 1 output)))
    by (eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]).
  pose proof (equality_path_rebase_typed Sigma Gamma false 1 source u w v e f
    checked source_type source_gap u_type w_type v_type e_type f_type) as input_difference.
  pose proof (cube_type u v (moved v f) u_type v_type input_difference) as left.
  pose proof (equality_path_rebase_typed Sigma Gamma false 1 output (action u) (action w) (action v)
    (sent u w e) (sent v w f) checked output_type output_gap
    (post_type u u_type) (post_type w w_type) (post_type v v_type)
    (cube_type u w e u_type w_type e_type) (cube_type v w f v_type w_type f_type)) as right.
  unfold cube_difference_type. apply equality_type_formation_at_last_gap; [|exact left|exact right].
  exact (Logic.proj2 (term_presupposition _ _ _ _ checked left)).
Qed.
End General.

Local Lemma cube_difference_type_substitution rho W X B p a b l r u w e v f :
  sub_ty rho (cube_difference_type W X B p a b l r u w e v f) =
  cube_difference_type (sub rho W) (sub rho X) (sub rho B) (sub rho p) (sub rho a) (sub rho b) (sub rho l) (sub rho r)
    (sub rho u) (sub rho w) (sub rho e) (sub rho v) (sub rho f).
Proof.
  unfold cube_difference_type, moved, moved_in_base, action, sent, image, cube.
  assert (square_action : forall t,
    sub rho (term (post_unary_eq_comparison W X B a b l r t p)) =
    term (post_unary_eq_comparison (sub rho W) (sub rho X) (sub rho B) (sub rho a) (sub rho b) (sub rho l) (sub rho r) (sub rho t) (sub rho p))).
  { intros. exact (f_equal term (post_unary_eq_comparison_substitution rho W X B a b l r t p)). }
  assert (cube_action : forall t v h,
    sub rho (term (post_unary_cube W X B a b l r t v h p)) =
    term (post_unary_cube (sub rho W) (sub rho X) (sub rho B) (sub rho a) (sub rho b) (sub rho l) (sub rho r)
      (sub rho t) (sub rho v) (sub rho h) (sub rho p))).
  { intros t vv h. exact (f_equal term (post_unary_cube_substitution rho W X B a b l r t vv h p)). }
  rewrite !subst_eqT, !cube_action, !equality_path_rebase_substitution, !cube_action, !square_action.
  unfold source,output,U,K,DiagonalRetractionPasting.post.
  now rewrite !subst_eqq, !subst_thenm, !DiagonalPathSubstitution.post_equation_substitution.
Qed.

Section Eliminate.
Context (W X B p a b l r u w e : tm).
Local Definition A := U W X a b l r.
Local Definition F := [eq_point_type false 1 A w;A].
Local Definition motive :=
  cube_difference_type (wk 2 W) (wk 2 X) (wk 2 B) (wk 2 p) (wk 2 a) (wk 2 b) (wk 2 l) (wk 2 r)
    (wk 2 u) (wk 2 w) (wk 2 e) (var 1) (var 0).

Definition post_cube_difference v f :=
  con (ordinary_motive (ePt false 1 A w)) motive (center W X B p a b l r u w e) [f;v].

Local Lemma motive_at v f :
  motive[^ [f;v]] = cube_difference_type W X B p a b l r u w e v f.
Proof.
  unfold motive. rewrite cube_difference_type_substitution.
  now rewrite !(SourceSubstitution.subst_args_cancel_wk [f;v]).
Qed.

Theorem post_cube_difference_typed Sigma Gamma v f :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) ->
  derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma B star) ->
  derivable Sigma (j_tm Gamma p (mapT X B)) ->
  derivable Sigma (j_tm Gamma a (mapT W X)) ->
  derivable Sigma (j_tm Gamma b (mapT W X)) ->
  derivable Sigma (j_tm Gamma l (eqm W X a b)) ->
  derivable Sigma (j_tm Gamma r (eqm W X a b)) ->
  derivable Sigma (j_tm Gamma u A) ->
  derivable Sigma (j_tm Gamma v A) ->
  derivable Sigma (j_tm Gamma w A) ->
  derivable Sigma (j_tm Gamma e (eqT A u w)) ->
  derivable Sigma (j_tm Gamma f (eqT A v w)) ->
  derivable Sigma (j_tm Gamma (post_cube_difference v f)
    (cube_difference_type W X B p a b l r u w e v f)).
Proof.
  intros checked W_type X_type B_type p_type a_type b_type l_type r_type u_type v_type w_type e_type f_type.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked w_type)) as A_type.
  assert (gap : derivable Sigma (j_side (s_gap Eq 1 A)))
    by (eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]).
  pose proof (equality_point_argument_action Sigma Gamma false 1 A w v f
    checked A_type w_type gap v_type f_type) as [frame _].
  change (derivable Sigma (j_ctx (F ++ Gamma))) in frame.
  pose proof (weaken_typed_term_aligned _ _ F _ _ checked frame W_type) as W'.
  pose proof (weaken_typed_term_aligned _ _ F _ _ checked frame X_type) as X'.
  pose proof (weaken_typed_term_aligned _ _ F _ _ checked frame B_type) as B'.
  pose proof (weaken_typed_term_aligned _ _ F _ _ checked frame p_type) as p'.
  pose proof (weaken_typed_term_aligned _ _ F _ _ checked frame a_type) as a'.
  pose proof (weaken_typed_term_aligned _ _ F _ _ checked frame b_type) as b'.
  pose proof (weaken_typed_term_aligned _ _ F _ _ checked frame l_type) as l'.
  pose proof (weaken_typed_term_aligned _ _ F _ _ checked frame r_type) as r'.
  pose proof (weaken_typed_term_aligned _ _ F _ _ checked frame u_type) as u'.
  pose proof (weaken_typed_term_aligned _ _ F _ _ checked frame w_type) as w'.
  pose proof (weaken_typed_term_aligned _ _ F _ _ checked frame e_type) as e'.
  pose proof (variable_derivable Sigma (F ++ Gamma) 1 A frame eq_refl) as v'.
  pose proof (variable_derivable Sigma (F ++ Gamma) 0 _ frame eq_refl) as f'.
  change (derivable Sigma (j_tm (F ++ Gamma) (var 0)
    (cell Eq 1 (wk_ty 1 (wk_ty 1 A)) (var 1) (wk 1 (wk 1 w))))) in f'.
  rewrite wk_ty_plus, wk_add in f'.
  change (derivable Sigma (j_tm (F ++ Gamma) (var 0)
    (cell Eq 1 (wk_ty 2 A) (var 1) (wk 2 w)))) in f'.
  cbn [F length] in W',X',B',p',a',b',l',r',u',w',e'.
  unfold A,U in u',v',w',e',f'.
  unfold wk_ty in p',a',b',l',r',u',v',w',e',f'.
  rewrite !ren_ty_as_sub in p',a',b',l',r',u',v',w',e',f'.
  rewrite subst_eqT in e'.
  rewrite !subst_eqq, <- !wk_as_sub in u',v',w',e',f'.
  rewrite <- (wk_as_sub 2 u), <- (wk_as_sub 2 w) in e'.
  rewrite !subst_eqm, <- !wk_as_sub in l',r'.
  assert (map_action : forall s t,
    sub_ty (fun i => var (2+i)) (mapT s t) = mapT (wk 2 s) (wk 2 t)).
  { intros s t. change (mapT (sub (fun i => var (2+i)) s) (sub (fun i => var (2+i)) t) = mapT (wk 2 s) (wk 2 t)).
    now rewrite <- !wk_as_sub. }
  rewrite map_action in p',a',b'.
  assert (motive_type : derivable Sigma (j_ty (F ++ Gamma) motive)).
  { exact (cube_difference_type_formed (wk 2 W) (wk 2 X) (wk 2 B) (wk 2 p) (wk 2 a) (wk 2 b) (wk 2 l) (wk 2 r)
      (wk 2 u) (wk 2 w) (wk 2 e) Sigma (F ++ Gamma) (var 1) (var 0)
      checked W' X' B' p' a' b' l' r' u' v' w' e' f'). }
  assert (guard : derivable Sigma (j_side (s_cells motive)))
    by (eapply derive; [apply r_side|constructor]; discriminate).
  assert (at_center : derivable Sigma (j_tm Gamma (center W X B p a b l r u w e)
    (motive[^ eq_point_data 1 A w]))).
  { unfold eq_point_data. rewrite motive_at.
    exact (center_typed W X B p a b l r u w e Sigma Gamma checked W_type X_type B_type p_type
      a_type b_type l_type r_type u_type w_type e_type). }
  unfold post_cube_difference. rewrite <- motive_at.
  now apply equality_point_elimination_typed.
Qed.
End Eliminate.
