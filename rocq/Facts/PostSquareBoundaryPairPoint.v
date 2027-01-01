(* Native boundary transport with a common pointed computation. *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ConeSubstitution ContractionReflexivity ContractionReflexivityTyping DiagonalPathSubstitution
  DiagonalRetractionPasting EqualityDifferenceReadback EqualityEndpointTransport EqualityEndpointTransportActions EqualityIndependentPoints
  EqualityPathTransport EqualityPointElimination EqualityTelescopeFormation PasteSubstitution
  PostSquareBoundaryPointCenter PostUnaryCube PostUnaryEqComparison
  Presupposition RenamingInduction RenamingSound RenamingSyntax RenamingSubstitution ResultTypeFormation
  SourceSubstitution SphereBridgeTyping TypedRenaming.
Import ListNotations.
Local Opaque thenm postc glue pull_sg cone_beta.

Section Formula.
Context (W X B p a b l r e : tm).
Local Definition A := eqm W X a b.
Local Definition K := eqm W B (thenm W X B a p) (thenm W X B b p).
Local Definition P := DiagonalRetractionPasting.post W X B a b p.
Local Definition Q l0 r0 v := term (post_unary_eq_comparison W X B a b l0 r0 v p).
Local Definition S l0 r0 := eqq W B (thenm W X B a p) (thenm W X B b p) (P l0) (P r0).
Local Definition moved l0 r0 ql qr := equality_endpoint_transport 1 A l r l0 r0 e ql qr.
Local Definition base_move l0 r0 ql qr := equality_endpoint_transport 1 K (P l) (P r) (P l0) (P r0)
  (Q l r e) (Q l0 l ql) (Q r0 r qr).
Local Definition result l0 r0 ql qr :=
  eqT (S l0 r0) (Q l0 r0 (moved l0 r0 ql qr)) (base_move l0 r0 ql qr).
Local Definition rl := reflT A l.
Local Definition rr := reflT A r.
Local Definition source_beta := equality_endpoint_transport_beta 1 A l r e.
Local Definition mapped_source_beta :=
  term (post_unary_cube W X B a b l r (moved l r rl rr) e source_beta p).
Local Definition base_beta := posted_boundary_identity_transport W X B p a b l r (Q l r e).
Local Definition center := equality_path_rebase false 1 (S l r)
  (Q l r (moved l r rl rr)) (Q l r e) (base_move l r rl rr) mapped_source_beta base_beta.

Local Lemma center_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) ->
  derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma B star) ->
  derivable Sigma (j_tm Gamma p (mapT X B)) ->
  derivable Sigma (j_tm Gamma a (mapT W X)) ->
  derivable Sigma (j_tm Gamma b (mapT W X)) ->
  derivable Sigma (j_tm Gamma l A) ->
  derivable Sigma (j_tm Gamma r A) ->
  derivable Sigma (j_tm Gamma e (eqq W X a b l r)) ->
  derivable Sigma (j_tm Gamma center (result l r rl rr)).
Proof.
  intros checked W_type X_type B_type p_type a_type b_type l_type r_type e_type.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked l_type)) as A_type.
  assert (A_gap : derivable Sigma (j_side (s_gap Eq 1 A)))
    by (eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]).
  pose proof (formed_higher_reflexivity_typed _ _ _ _ _ _ _ A_type l_type) as rl_type.
  pose proof (formed_higher_reflexivity_typed _ _ _ _ _ _ _ A_type r_type) as rr_type.
  pose proof (equality_endpoint_transport_typed Sigma Gamma 1 A l r l r e rl rr
    checked A_type A_gap l_type r_type l_type r_type e_type rl_type rr_type) as source_type.
  pose proof (equality_endpoint_transport_beta_typed 1 A l r e Sigma Gamma
    checked A_type A_gap l_type r_type e_type) as source_beta_type.
  pose proof (post_unary_cube_typed Sigma Gamma W X B a b l r (moved l r rl rr) e source_beta p
    checked W_type X_type B_type p_type a_type b_type l_type r_type source_type e_type source_beta_type) as first.
  cbn zeta in first. rewrite post_unary_cube_type, post_unary_eq_comparison_type in first.
  assert (post_type : forall l0 r0 v, derivable Sigma (j_tm Gamma l0 A) -> derivable Sigma (j_tm Gamma r0 A) ->
    derivable Sigma (j_tm Gamma v (eqq W X a b l0 r0)) -> derivable Sigma (j_tm Gamma (Q l0 r0 v) (S l0 r0))).
  { intros l0 r0 v lt rt vt.
    pose proof (post_unary_eq_comparison_typed Sigma Gamma W X B a b l0 r0 v p
      checked W_type X_type B_type p_type a_type b_type lt rt vt) as mapped.
    cbn zeta in mapped. now rewrite post_unary_eq_comparison_type in mapped. }
  pose proof (post_type _ _ _ l_type r_type e_type) as post_e.
  pose proof (post_type _ _ _ l_type r_type source_type) as post_source.
  pose proof (post_type _ _ _ l_type l_type rl_type) as pl.
  pose proof (post_type _ _ _ r_type r_type rr_type) as pr.
  pose proof (posted_boundary_identity_transport_typed W X B p a b l r (Q l r e) Sigma Gamma
    checked W_type X_type B_type p_type a_type b_type l_type r_type post_e) as second.
  pose proof (sphere_post_equation_typed _ _ _ _ _ _ _ _ _ checked W_type X_type B_type a_type b_type l_type p_type) as l_post.
  pose proof (sphere_post_equation_typed _ _ _ _ _ _ _ _ _ checked W_type X_type B_type a_type b_type r_type p_type) as r_post.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked l_post)) as K_type.
  assert (K_gap : derivable Sigma (j_side (s_gap Eq 1 K)))
    by (eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]).
  pose proof (equality_endpoint_transport_typed Sigma Gamma 1 K (P l) (P r) (P l) (P r) (Q l r e) (Q l l rl) (Q r r rr)
    checked K_type K_gap l_post r_post l_post r_post post_e pl pr) as base_type.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked post_e)) as S_type.
  assert (S_gap : derivable Sigma (j_side (s_gap Eq 1 (S l r))))
    by (eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]).
  assert (shape : forall x y, eqT (S l r) x y = cell Eq 1 (S l r) x y) by reflexivity.
  change (derivable Sigma (j_tm Gamma mapped_source_beta (eqT (S l r) (Q l r (moved l r rl rr)) (Q l r e)))) in first.
  change (derivable Sigma (j_tm Gamma base_beta (eqT (S l r) (base_move l r rl rr) (Q l r e)))) in second.
  unfold center,result. rewrite shape in first,second |- *.
  eapply equality_path_rebase_typed; eassumption.
Qed.
End Formula.

Local Lemma result_action rho W X B p a b l r e l0 r0 ql qr :
  sub_ty rho (result W X B p a b l r e l0 r0 ql qr) =
  result (sub rho W) (sub rho X) (sub rho B) (sub rho p) (sub rho a) (sub rho b)
    (sub rho l) (sub rho r) (sub rho e) (sub rho l0) (sub rho r0) (sub rho ql) (sub rho qr).
Proof.
  unfold result,moved,base_move,S,P,Q,K,A,DiagonalRetractionPasting.post.
  rewrite subst_eqT,subst_eqq,!subst_thenm,!DiagonalPathSubstitution.post_equation_substitution.
  assert (post_action : forall u v c, sub rho (term (post_unary_eq_comparison W X B a b u v c p)) =
    term (post_unary_eq_comparison (sub rho W) (sub rho X) (sub rho B) (sub rho a) (sub rho b)
      (sub rho u) (sub rho v) (sub rho c) (sub rho p))).
  { intros. exact (f_equal term (post_unary_eq_comparison_substitution rho W X B a b u v c p)). }
  rewrite equality_endpoint_transport_substitution, !post_action,
    equality_endpoint_transport_substitution, subst_eqm.
  now rewrite subst_eqm,!subst_thenm,!DiagonalPathSubstitution.post_equation_substitution.
Qed.

Section Pair.
Context (W X B p a b l r e : tm).
Local Definition U := A W X a b.
Local Definition F := second_point_frame false 1 U r ++ [eq_point_type false 1 U l;U].
Local Definition M :=
  result (wk 4 W) (wk 4 X) (wk 4 B) (wk 4 p) (wk 4 a) (wk 4 b) (wk 4 l) (wk 4 r) (wk 4 e)
    (var 3) (var 1) (var 2) (var 0).
Definition post_square_boundary_pair_point l0 r0 ql qr :=
  equality_independent_points false false 1 1 U U l r M (center W X B p a b l r e) l0 ql r0 qr.

Local Lemma M_at l0 r0 ql qr :
  M[^ [qr;r0;ql;l0]] = result W X B p a b l r e l0 r0 ql qr.
Proof. unfold M. rewrite result_action. now rewrite !(SourceSubstitution.subst_args_cancel_wk [qr;r0;ql;l0]). Qed.

Theorem post_square_boundary_pair_point_typed Sigma Gamma l0 r0 ql qr :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) ->
  derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma B star) ->
  derivable Sigma (j_tm Gamma p (mapT X B)) ->
  derivable Sigma (j_tm Gamma a (mapT W X)) ->
  derivable Sigma (j_tm Gamma b (mapT W X)) ->
  derivable Sigma (j_tm Gamma l U) ->
  derivable Sigma (j_tm Gamma r U) ->
  derivable Sigma (j_tm Gamma e (eqq W X a b l r)) ->
  derivable Sigma (j_tm Gamma l0 U) ->
  derivable Sigma (j_tm Gamma r0 U) ->
  derivable Sigma (j_tm Gamma ql (eqq W X a b l0 l)) ->
  derivable Sigma (j_tm Gamma qr (eqq W X a b r0 r)) ->
  derivable Sigma (j_tm Gamma (post_square_boundary_pair_point l0 r0 ql qr)
    (result W X B p a b l r e l0 r0 ql qr)).
Proof.
  intros checked W_type X_type B_type p_type a_type b_type l_type r_type e_type l0_type r0_type ql_type qr_type.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked l_type)) as U_type.
  assert (gap : derivable Sigma (j_side (s_gap Eq 1 U)))
    by (eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]).
  pose proof (equality_independent_points_context_typed Sigma Gamma false false 1 1 U U l r
    checked U_type U_type l_type r_type gap gap) as frame.
  change (derivable Sigma (j_ctx (F ++ Gamma))) in frame.
  pose proof (weaken_typed_term_aligned _ _ F _ _ checked frame W_type) as W'.
  pose proof (weaken_typed_term_aligned _ _ F _ _ checked frame X_type) as X'.
  pose proof (weaken_typed_term_aligned _ _ F _ _ checked frame B_type) as B'.
  pose proof (weaken_typed_term_aligned _ _ F _ _ checked frame p_type) as p'.
  pose proof (weaken_typed_term_aligned _ _ F _ _ checked frame a_type) as a'.
  pose proof (weaken_typed_term_aligned _ _ F _ _ checked frame b_type) as b'.
  pose proof (weaken_typed_term_aligned _ _ F _ _ checked frame l_type) as l'.
  pose proof (weaken_typed_term_aligned _ _ F _ _ checked frame r_type) as r'.
  pose proof (weaken_typed_term_aligned _ _ F _ _ checked frame e_type) as e'.
  pose proof (variable_derivable Sigma (F ++ Gamma) 3 U frame eq_refl) as l0'.
  pose proof (variable_derivable Sigma (F ++ Gamma) 1 (wk_ty 2 U) frame eq_refl) as r0'.
  pose proof (variable_derivable Sigma (F ++ Gamma) 2 (eq_point_type false 1 U l) frame eq_refl) as ql'.
  pose proof (variable_derivable Sigma (F ++ Gamma) 0 (eq_point_type false 1 (wk_ty 2 U) (wk 2 r)) frame eq_refl) as qr'.
  change (derivable Sigma (j_tm (F ++ Gamma) (var 1) (wk_ty 2 (wk_ty 2 U)))) in r0'.
  change (derivable Sigma (j_tm (F ++ Gamma) (var 2)
    (cell Eq 1 (wk_ty 3 (wk_ty 1 U)) (var 3) (wk 3 (wk 1 l))))) in ql'.
  change (derivable Sigma (j_tm (F ++ Gamma) (var 0)
    (cell Eq 1 (wk_ty 1 (wk_ty 1 (wk_ty 2 U))) (var 1) (wk 1 (wk 1 (wk 2 r)))))) in qr'.
  rewrite (wk_ty_plus 2 2 U) in r0'.
  rewrite (wk_ty_plus 3 1 U),(wk_add 3 1 l) in ql'.
  rewrite (wk_ty_plus 1 1 (wk_ty 2 U)),(wk_add 1 1 (wk 2 r)) in qr'.
  change (derivable Sigma (j_tm (F ++ Gamma) (var 0)
    (cell Eq 1 (wk_ty 2 (wk_ty 2 U)) (var 1) (wk 2 (wk 2 r))))) in qr'.
  rewrite (wk_ty_plus 2 2 U),(wk_add 2 2 r) in qr'.
  change (derivable Sigma (j_tm (F ++ Gamma) (wk 4 e) (wk_ty 4 (eqq W X a b l r)))) in e'.
  change (derivable Sigma (j_tm (F ++ Gamma) (wk 4 l) (wk_ty 4 U))) in l'.
  change (derivable Sigma (j_tm (F ++ Gamma) (wk 4 r) (wk_ty 4 U))) in r'.
  unfold wk_ty,U,A in l',r',l0',r0',ql',qr',e'.
  rewrite ren_ty_as_sub,subst_eqq, <- !wk_as_sub in e'.
  rewrite ren_ty_as_sub,subst_eqm, <- !wk_as_sub in l',r',l0',r0',ql',qr'.
  assert (typed_M : derivable Sigma (j_ty (F ++ Gamma) M)).
  { set (w:=wk 4 W); set (x:=wk 4 X); set (b0:=wk 4 B); set (p0:=wk 4 p); set (a0:=wk 4 a); set (a1:=wk 4 b).
    set (start_l:=wk 4 l); set (start_r:=wk 4 r).
    pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked l')) as A_type.
    assert (A_gap : derivable Sigma (j_side (s_gap Eq 1 (A w x a0 a1))))
      by (eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]).
    pose proof (equality_endpoint_transport_typed Sigma (F ++ Gamma) 1 (A w x a0 a1) start_l start_r (var 3) (var 1)
      (wk 4 e) (var 2) (var 0) checked A_type A_gap l' r' l0' r0' e' ql' qr') as moved_type.
    assert (mapped_leg : forall t, derivable Sigma (j_tm (F ++ Gamma) t (A w x a0 a1)) ->
      derivable Sigma (j_tm (F ++ Gamma) (P w x b0 p0 a0 a1 t) (K w x b0 p0 a0 a1))).
    { intros. now apply sphere_post_equation_typed. }
    assert (mapped_square : forall f h t, derivable Sigma (j_tm (F ++ Gamma) f (A w x a0 a1)) ->
      derivable Sigma (j_tm (F ++ Gamma) h (A w x a0 a1)) ->
      derivable Sigma (j_tm (F ++ Gamma) t (eqq w x a0 a1 f h)) ->
      derivable Sigma (j_tm (F ++ Gamma) (Q w x b0 p0 a0 a1 f h t) (S w x b0 p0 a0 a1 f h))).
    { intros f h t f_type h_type t_type.
      pose proof (post_unary_eq_comparison_typed Sigma (F ++ Gamma) w x b0 a0 a1 f h t p0
        checked W' X' B' p' a' b' f_type h_type t_type) as mapped.
      cbn zeta in mapped. now rewrite post_unary_eq_comparison_type in mapped. }
    pose proof (mapped_square _ _ _ l0' r0' moved_type) as moved_image.
    pose proof (mapped_square _ _ _ l' r' e') as e_image.
    pose proof (mapped_square _ _ _ l0' l' ql') as ql_image.
    pose proof (mapped_square _ _ _ r0' r' qr') as qr_image.
    pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked (mapped_leg _ l'))) as K_type.
    assert (K_gap : derivable Sigma (j_side (s_gap Eq 1 (K w x b0 p0 a0 a1))))
      by (eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]).
    pose proof (equality_endpoint_transport_typed Sigma (F ++ Gamma) 1 (K w x b0 p0 a0 a1)
      (P w x b0 p0 a0 a1 start_l) (P w x b0 p0 a0 a1 start_r) (P w x b0 p0 a0 a1 (var 3)) (P w x b0 p0 a0 a1 (var 1))
      (Q w x b0 p0 a0 a1 start_l start_r (wk 4 e)) (Q w x b0 p0 a0 a1 (var 3) start_l (var 2)) (Q w x b0 p0 a0 a1 (var 1) start_r (var 0))
      checked K_type K_gap (mapped_leg _ l') (mapped_leg _ r') (mapped_leg _ l0') (mapped_leg _ r0')
      e_image ql_image qr_image) as moved_base.
    unfold M,result. apply equality_type_formation_at_last_gap; [|exact moved_image|exact moved_base].
    exact (Logic.proj2 (term_presupposition _ _ _ _ checked moved_image)). }
  assert (raw_center : derivable Sigma (j_tm Gamma (center W X B p a b l r e) (independent_center_type 1 1 U U l r M))).
  { rewrite independent_center_type_arguments. unfold eq_point_data. cbn [List.app]. rewrite M_at.
    exact (center_typed W X B p a b l r e Sigma Gamma checked W_type X_type B_type p_type a_type b_type l_type r_type e_type). }
  pose proof (equality_independent_points_typed false false 1 1 U U l r M (center W X B p a b l r e)
    Sigma Gamma l0 ql r0 qr checked U_type U_type l_type r_type gap gap l0_type r0_type ql_type qr_type
    typed_M ltac:(discriminate) raw_center) as result_type.
  now rewrite M_at in result_type.
Qed.
Definition post_square_boundary_pair_point_beta :=
  independent_beta_chain false false 1 1 U U l r M (center W X B p a b l r e) 1.

Theorem post_square_boundary_pair_point_beta_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) ->
  derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma B star) ->
  derivable Sigma (j_tm Gamma p (mapT X B)) ->
  derivable Sigma (j_tm Gamma a (mapT W X)) ->
  derivable Sigma (j_tm Gamma b (mapT W X)) ->
  derivable Sigma (j_tm Gamma l U) ->
  derivable Sigma (j_tm Gamma r U) ->
  derivable Sigma (j_tm Gamma e (eqq W X a b l r)) ->
  derivable Sigma (j_tm Gamma post_square_boundary_pair_point_beta
    (eqT (result W X B p a b l r e l r (reflT U l) (reflT U r))
      (post_square_boundary_pair_point l r (reflT U l) (reflT U r)) (center W X B p a b l r e))).
Proof.
  intros checked W_type X_type B_type p_type a_type b_type l_type r_type e_type.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked l_type)) as U_type.
  pose proof (formed_higher_reflexivity_typed _ _ _ _ _ _ _ U_type l_type) as rl_type.
  pose proof (formed_higher_reflexivity_typed _ _ _ _ _ _ _ U_type r_type) as rr_type.
  pose proof (post_square_boundary_pair_point_typed Sigma Gamma l r (reflT U l) (reflT U r)
    checked W_type X_type B_type p_type a_type b_type l_type r_type e_type l_type r_type rl_type rr_type) as app.
  assert (inst : independent_center_type 1 1 U U l r M = result W X B p a b l r e l r (reflT U l) (reflT U r)).
  { rewrite independent_center_type_arguments. unfold eq_point_data. cbn [List.app]. apply M_at. }
  unfold post_square_boundary_pair_point in app |- *.
  rewrite <- inst in app |- *.
  unfold post_square_boundary_pair_point_beta.
  eapply independent_beta_chain_typed; try eassumption.
  - rewrite inst. eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity].
  - rewrite inst. reflexivity.
Qed.
End Pair.

Local Lemma center_substitution rho W X B p a b l r e :
  sub rho (center W X B p a b l r e) =
  center (sub rho W) (sub rho X) (sub rho B) (sub rho p) (sub rho a) (sub rho b)
    (sub rho l) (sub rho r) (sub rho e).
Proof.
  unfold center,mapped_source_beta,source_beta,base_beta,S,moved,base_move,Q,P,K,A,rl,rr,DiagonalRetractionPasting.post.
  rewrite equality_path_rebase_substitution, subst_eqq, !subst_thenm, !DiagonalPathSubstitution.post_equation_substitution,
    posted_boundary_identity_transport_substitution.
  assert (q_action : forall x y t, sub rho (term (post_unary_eq_comparison W X B a b x y t p)) =
    term (post_unary_eq_comparison (sub rho W) (sub rho X) (sub rho B) (sub rho a) (sub rho b)
      (sub rho x) (sub rho y) (sub rho t) (sub rho p))).
  { intros. exact (f_equal term (post_unary_eq_comparison_substitution rho W X B a b x y t p)). }
  assert (cube_action : forall x y u v c, sub rho (term (post_unary_cube W X B a b x y u v c p)) =
    term (post_unary_cube (sub rho W) (sub rho X) (sub rho B) (sub rho a) (sub rho b)
      (sub rho x) (sub rho y) (sub rho u) (sub rho v) (sub rho c) (sub rho p))).
  { intros. exact (f_equal term (post_unary_cube_substitution rho W X B a b x y u v c p)). }
  now rewrite !q_action,cube_action,!equality_endpoint_transport_substitution,!q_action,!subst_reflT,!subst_eqm,
    !subst_thenm,!DiagonalPathSubstitution.post_equation_substitution,
    EqualityEndpointTransportActions.equality_endpoint_transport_beta_substitution.
Qed.

Lemma post_square_boundary_pair_point_substitution rho W X B p a b l r e l0 r0 ql qr :
  sub rho (post_square_boundary_pair_point W X B p a b l r e l0 r0 ql qr) =
  post_square_boundary_pair_point (sub rho W) (sub rho X) (sub rho B) (sub rho p) (sub rho a) (sub rho b)
    (sub rho l) (sub rho r) (sub rho e) (sub rho l0) (sub rho r0) (sub rho ql) (sub rho qr).
Proof.
  unfold post_square_boundary_pair_point,U,A,M.
  rewrite equality_independent_points_substitution, subst_eqm,result_action,center_substitution.
  assert (shift : forall t, sub (up_sub 2 (up_sub 2 rho)) (wk 4 t) = wk 4 (sub rho t)).
  { intro t. replace (wk 4 t) with (wk 2 (wk 2 t)) by exact (wk_add 2 2 t).
    rewrite !sub_wk_ambient. exact (wk_add 2 2 (sub rho t)). }
  now rewrite !shift.
Qed.
