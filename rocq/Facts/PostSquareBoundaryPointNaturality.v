(* Naturality of the posted normalization with respect to the square being moved. *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ConeSubstitution ContractionReflexivityTyping DiagonalPathSubstitution
  DiagonalRetractionPasting EqualityDifferenceReadback EqualityEndpointTransport EqualityNormalizationNaturality
  EqualityTelescopeFormation PasteSubstitution PostSquareBoundaryPointCenter PostUnaryEqComparison Presupposition
  RenamingSound RenamingSyntax RenamingSubstitution ResultTypeFormation SourceSubstitution SphereBridgeTyping
  TermFormation TypedRenaming.
Import ListNotations.
Local Opaque thenm postc glue pull_sg cone_beta.

Section Naturality.
Context (W X B p a b l r ql qr bl br x : tm).
Local Definition A := eqm W X a b.
Local Definition K := eqm W B (thenm W X B a p) (thenm W X B b p).
Local Definition P := DiagonalRetractionPasting.post W X B a b p.
Local Definition S := eqq W B (thenm W X B a p) (thenm W X B b p) (P l) (P r).
Local Definition Q t q := term (post_unary_eq_comparison W X B a b t t q p).
Local Definition move t := posted_boundary_move W X B p a b l r t ql qr.
Local Definition beta t := post_square_boundary_point_center W X B p a b l r t ql qr bl br.
Local Definition move_body :=
  equality_endpoint_transport 1 (wk_ty 1 K)
    (wk 1 (P l)) (wk 1 (P r)) (wk 1 (P l)) (wk 1 (P r)) (var 0) (wk 1 (Q l ql)) (wk 1 (Q r qr)).
Local Definition beta_body :=
  post_square_boundary_point_center (wk 1 W) (wk 1 X) (wk 1 B) (wk 1 p) (wk 1 a) (wk 1 b)
    (wk 1 l) (wk 1 r) (var 0) (wk 1 ql) (wk 1 qr) (wk 1 bl) (wk 1 br).
Local Definition ap y e :=
  equality_endpoint_transport_path_change 1 K (P l) (P r) (P l) (P r) (Q l ql) (Q r qr) x y e.
Local Definition comparison y e :=
  eqT (cell Eq 1 S (move x) y)
    (target_transport 1 S (move x) (move y) y (ap y e) (beta y))
    (target_transport 1 S (move x) x y (beta x) e).
Definition post_square_boundary_point_naturality y e :=
  equality_normalization_naturality 1 K (P l) (P r) move_body beta_body x y e.

Local Lemma move_at t : move_body[! [t]] = move t.
Proof.
  unfold move_body,move,K,P,Q. rewrite posted_boundary_move_expansion.
  rewrite equality_endpoint_transport_substitution, EqualityPointElimination.substitute_at_one_weakening.
  now rewrite !(SourceSubstitution.subst_args_cancel_wk [t]).
Qed.
Local Lemma beta_at t : beta_body[! [t]] = beta t.
Proof.
  unfold beta_body,beta. rewrite post_square_boundary_point_center_substitution.
  now rewrite !(SourceSubstitution.subst_args_cancel_wk [t]).
Qed.

Theorem post_square_boundary_point_naturality_typed Sigma Gamma y e :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) ->
  derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma B star) ->
  derivable Sigma (j_tm Gamma p (mapT X B)) ->
  derivable Sigma (j_tm Gamma a (mapT W X)) ->
  derivable Sigma (j_tm Gamma b (mapT W X)) ->
  derivable Sigma (j_tm Gamma l A) ->
  derivable Sigma (j_tm Gamma r A) ->
  derivable Sigma (j_tm Gamma ql (eqq W X a b l l)) ->
  derivable Sigma (j_tm Gamma qr (eqq W X a b r r)) ->
  derivable Sigma (j_tm Gamma bl (eqT (eqq W X a b l l) ql (reflT A l))) ->
  derivable Sigma (j_tm Gamma br (eqT (eqq W X a b r r) qr (reflT A r))) ->
  derivable Sigma (j_tm Gamma x S) ->
  derivable Sigma (j_tm Gamma y S) ->
  derivable Sigma (j_tm Gamma e (eqT S x y)) ->
  derivable Sigma (j_tm Gamma (post_square_boundary_point_naturality y e) (comparison y e)).
Proof.
  intros checked W_type X_type B_type p_type a_type b_type l_type r_type ql_type qr_type bl_type br_type x_type y_type e_type.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked x_type)) as S_type.
  assert (frame : derivable Sigma (j_ctx (S :: Gamma))) by now apply reflexivity_context_extend.
  pose proof (sphere_post_equation_typed _ _ _ _ _ _ _ _ _ checked W_type X_type B_type a_type b_type l_type p_type) as pl.
  pose proof (sphere_post_equation_typed _ _ _ _ _ _ _ _ _ checked W_type X_type B_type a_type b_type r_type p_type) as pr.
  pose proof (post_unary_eq_comparison_typed Sigma Gamma W X B a b l l ql p
    checked W_type X_type B_type p_type a_type b_type l_type l_type ql_type) as pql.
  pose proof (post_unary_eq_comparison_typed Sigma Gamma W X B a b r r qr p
    checked W_type X_type B_type p_type a_type b_type r_type r_type qr_type) as pqr.
  cbn zeta in pql,pqr. rewrite post_unary_eq_comparison_type in pql,pqr.
  pose proof (weaken_typed_term_aligned _ _ [S] _ _ checked frame pl) as pl'.
  pose proof (weaken_typed_term_aligned _ _ [S] _ _ checked frame pr) as pr'.
  pose proof (weaken_typed_term_aligned _ _ [S] _ _ checked frame pql) as pql'.
  pose proof (weaken_typed_term_aligned _ _ [S] _ _ checked frame pqr) as pqr'.
  pose proof (variable_derivable Sigma (S :: Gamma) 0 S frame eq_refl) as square'.
  change (derivable Sigma (j_tm (S :: Gamma) (var 0) (wk_ty 1 S))) in square'.
  assert (K' : derivable Sigma (j_ty (S :: Gamma) (wk_ty 1 K)))
    by exact (Logic.proj2 (term_presupposition _ _ _ _ checked pl')).
  assert (gap' : derivable Sigma (j_side (s_gap Eq 1 (wk_ty 1 K))))
    by (eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]).
  assert (move_typed : derivable Sigma (j_tm (S :: Gamma) move_body (wk_ty 1 S))).
  { unfold move_body. apply equality_endpoint_transport_typed; eassumption. }
  pose proof (weaken_typed_term_aligned _ _ [S] _ _ checked frame W_type) as W'.
  pose proof (weaken_typed_term_aligned _ _ [S] _ _ checked frame X_type) as X'.
  pose proof (weaken_typed_term_aligned _ _ [S] _ _ checked frame B_type) as B'.
  pose proof (weaken_typed_term_aligned _ _ [S] _ _ checked frame p_type) as p'.
  pose proof (weaken_typed_term_aligned _ _ [S] _ _ checked frame a_type) as a'.
  pose proof (weaken_typed_term_aligned _ _ [S] _ _ checked frame b_type) as b'.
  pose proof (weaken_typed_term_aligned _ _ [S] _ _ checked frame l_type) as l'.
  pose proof (weaken_typed_term_aligned _ _ [S] _ _ checked frame r_type) as r'.
  pose proof (weaken_typed_term_aligned _ _ [S] _ _ checked frame ql_type) as ql'.
  pose proof (weaken_typed_term_aligned _ _ [S] _ _ checked frame qr_type) as qr'.
  pose proof (weaken_typed_term_aligned _ _ [S] _ _ checked frame bl_type) as bl'.
  pose proof (weaken_typed_term_aligned _ _ [S] _ _ checked frame br_type) as br'.
  cbn [length] in l',r',ql',qr',bl',br'.
  unfold wk_ty,A in l',r',ql',qr',bl',br'.
  rewrite ren_ty_as_sub,subst_eqm,<- !wk_as_sub in l',r'.
  rewrite ren_ty_as_sub,subst_eqq,<- !wk_as_sub in ql',qr'.
  rewrite ren_ty_as_sub,subst_eqT,subst_eqq,subst_reflT,subst_eqm,<- !wk_as_sub in bl',br'.
  assert (square_lifted : wk_ty 1 S = eqq (wk 1 W) (wk 1 B) (thenm (wk 1 W) (wk 1 X) (wk 1 B) (wk 1 a) (wk 1 p))
      (thenm (wk 1 W) (wk 1 X) (wk 1 B) (wk 1 b) (wk 1 p))
      (DiagonalRetractionPasting.post (wk 1 W) (wk 1 X) (wk 1 B) (wk 1 a) (wk 1 b) (wk 1 p) (wk 1 l))
      (DiagonalRetractionPasting.post (wk 1 W) (wk 1 X) (wk 1 B) (wk 1 a) (wk 1 b) (wk 1 p) (wk 1 r))).
  { unfold wk_ty,S,P,DiagonalRetractionPasting.post.
    rewrite ren_ty_as_sub,subst_eqq,!subst_thenm,!DiagonalPathSubstitution.post_equation_substitution. now rewrite <- !wk_as_sub. }
  rewrite square_lifted in square'.
  pose proof (post_square_boundary_point_center_typed (wk 1 W) (wk 1 X) (wk 1 B) (wk 1 p) (wk 1 a) (wk 1 b)
    (wk 1 l) (wk 1 r) (var 0) Sigma (S :: Gamma) (wk 1 ql) (wk 1 qr) (wk 1 bl) (wk 1 br)
    checked W' X' B' p' a' b' l' r' square' ql' qr' bl' br') as lifted_beta.
  assert (body_shape : posted_boundary_move (wk 1 W) (wk 1 X) (wk 1 B) (wk 1 p) (wk 1 a) (wk 1 b)
      (wk 1 l) (wk 1 r) (var 0) (wk 1 ql) (wk 1 qr) = move_body).
  { rewrite posted_boundary_move_expansion. unfold move_body,K,P,Q,wk_ty,DiagonalRetractionPasting.post.
    rewrite !wk_as_sub,ren_ty_as_sub,subst_eqm,!subst_thenm,!DiagonalPathSubstitution.post_equation_substitution.
    assert (action : forall rho t q, sub rho (term (post_unary_eq_comparison W X B a b t t q p)) =
      term (post_unary_eq_comparison (sub rho W) (sub rho X) (sub rho B) (sub rho a) (sub rho b)
        (sub rho t) (sub rho t) (sub rho q) (sub rho p))).
    { intros. exact (f_equal term (post_unary_eq_comparison_substitution rho W X B a b t t q p)). }
    now rewrite !action. }
  rewrite posted_boundary_point_comparison_type_expansion, body_shape, <- square_lifted in lifted_beta.
  pose proof (equality_normalization_naturality_typed 1 K (P l) (P r) move_body beta_body x Sigma Gamma y e
    checked S_type x_type y_type e_type move_typed lifted_beta) as result.
  rewrite normalization_naturality_type_expansion in result.
  now rewrite !move_at,!beta_at in result.
Qed.
End Naturality.
