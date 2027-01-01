(* Normalize posted two-boundary transport using the original leg comparisons to identity. *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ConeSubstitution ContractionReflexivity ContractionReflexivityTyping DiagonalPathSubstitution DiagonalRetractionPasting
  EqualityBoundaryLoopContext EqualityEndpointTransport EqualityEndpointTransportActions EqualityIndependentPoints EqualityPathTransport EqualityPointElimination
  EqualityTelescopeFormation NamedTermSubstitution PasteSubstitution PostSquareReflexivity PostUnaryEqComparison Presupposition
  RenamingSound RenamingSyntax RenamingSubstitution ResultTypeFormation SourceSubstitution SphereBridgeTyping TypedRenaming.
Import ListNotations.
Local Opaque thenm postc glue pull_sg cone_beta.

Section Formula.
Context (W X B p a b l r s : tm).
Local Definition A := eqm W X a b.
Local Definition B0 := eqm W B (thenm W X B a p) (thenm W X B b p).
Local Definition P := DiagonalRetractionPasting.post W X B a b p.
Local Definition L := eqq W X a b l l.
Local Definition R := eqq W X a b r r.
Local Definition il := reflT A l.
Local Definition ir := reflT A r.
Local Definition Q x e := term (post_unary_eq_comparison W X B a b x x e p).
Local Definition S := eqq W B (thenm W X B a p) (thenm W X B b p) (P l) (P r).
Definition posted_boundary_move ql qr := equality_endpoint_transport 1 B0 (P l) (P r) (P l) (P r) s (Q l ql) (Q r qr).
Lemma posted_boundary_move_expansion ql qr :
  posted_boundary_move ql qr =
  equality_endpoint_transport 1 (eqm W B (thenm W X B a p) (thenm W X B b p))
    (DiagonalRetractionPasting.post W X B a b p l) (DiagonalRetractionPasting.post W X B a b p r)
    (DiagonalRetractionPasting.post W X B a b p l) (DiagonalRetractionPasting.post W X B a b p r) s
    (term (post_unary_eq_comparison W X B a b l l ql p)) (term (post_unary_eq_comparison W X B a b r r qr p)).
Proof. reflexivity. Qed.
Definition posted_boundary_point_comparison_type ql qr := eqT S (posted_boundary_move ql qr) s.
Lemma posted_boundary_point_comparison_type_expansion ql qr :
  posted_boundary_point_comparison_type ql qr =
  eqT (eqq W B (thenm W X B a p) (thenm W X B b p) (DiagonalRetractionPasting.post W X B a b p l)
    (DiagonalRetractionPasting.post W X B a b p r)) (posted_boundary_move ql qr) s.
Proof. reflexivity. Qed.
Definition posted_boundary_identity_transport :=
  equality_endpoint_transport_beta_aligned 1 B0 (P l) (P r) s (Q l il) (Q r ir)
    (post_square_reflexivity W X B p a b l) (post_square_reflexivity W X B p a b r).

Lemma posted_boundary_identity_transport_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) ->
  derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma B star) ->
  derivable Sigma (j_tm Gamma p (mapT X B)) ->
  derivable Sigma (j_tm Gamma a (mapT W X)) ->
  derivable Sigma (j_tm Gamma b (mapT W X)) ->
  derivable Sigma (j_tm Gamma l A) ->
  derivable Sigma (j_tm Gamma r A) ->
  derivable Sigma (j_tm Gamma s S) ->
  derivable Sigma (j_tm Gamma posted_boundary_identity_transport (posted_boundary_point_comparison_type il ir)).
Proof.
  intros checked W_type X_type B_type p_type a_type b_type l_type r_type s_type.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked l_type)) as A_type.
  pose proof (formed_higher_reflexivity_typed _ _ _ _ _ _ _ A_type l_type) as il_type.
  pose proof (formed_higher_reflexivity_typed _ _ _ _ _ _ _ A_type r_type) as ir_type.
  pose proof (sphere_post_equation_typed _ _ _ _ _ _ _ _ _ checked W_type X_type B_type a_type b_type l_type p_type) as pl.
  pose proof (sphere_post_equation_typed _ _ _ _ _ _ _ _ _ checked W_type X_type B_type a_type b_type r_type p_type) as pr.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked pl)) as B0_type.
  assert (B0_gap : derivable Sigma (j_side (s_gap Eq 1 B0)))
    by (eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]).
  pose proof (post_unary_eq_comparison_typed Sigma Gamma W X B a b l l il p
    checked W_type X_type B_type p_type a_type b_type l_type l_type il_type) as ql_type.
  pose proof (post_unary_eq_comparison_typed Sigma Gamma W X B a b r r ir p
    checked W_type X_type B_type p_type a_type b_type r_type r_type ir_type) as qr_type.
  cbn zeta in ql_type,qr_type. rewrite post_unary_eq_comparison_type in ql_type,qr_type.
  pose proof (post_square_reflexivity_typed Sigma Gamma W X B p a b l W_type X_type B_type p_type a_type b_type l_type)
    as bl_type.
  pose proof (post_square_reflexivity_typed Sigma Gamma W X B p a b r W_type X_type B_type p_type a_type b_type r_type)
    as br_type.
  exact (equality_endpoint_transport_beta_aligned_typed 1 B0 (P l) (P r) s (Q l il) (Q r ir)
    (post_square_reflexivity W X B p a b l) (post_square_reflexivity W X B p a b r) Sigma Gamma
    checked B0_type B0_gap pl pr s_type ql_type qr_type bl_type br_type).
Qed.
End Formula.

Local Lemma motive_result_action rho W X B p a b l r s ql qr :
  sub_ty rho (posted_boundary_point_comparison_type W X B p a b l r s ql qr) =
  posted_boundary_point_comparison_type (sub rho W) (sub rho X) (sub rho B) (sub rho p) (sub rho a) (sub rho b)
    (sub rho l) (sub rho r) (sub rho s) (sub rho ql) (sub rho qr).
Proof.
  unfold posted_boundary_point_comparison_type,posted_boundary_move,S,B0,P,Q,DiagonalRetractionPasting.post.
  rewrite subst_eqT,equality_endpoint_transport_substitution,subst_eqq,subst_eqm,
    !subst_thenm,!DiagonalPathSubstitution.post_equation_substitution.
  assert (post_action : forall t q, sub rho (term (post_unary_eq_comparison W X B a b t t q p)) =
    term (post_unary_eq_comparison (sub rho W) (sub rho X) (sub rho B) (sub rho a) (sub rho b)
      (sub rho t) (sub rho t) (sub rho q) (sub rho p))).
  { intros. exact (f_equal term (post_unary_eq_comparison_substitution rho W X B a b t t q p)). }
  now rewrite !post_action.
Qed.

Section Points.
Context (W X B p a b l r s : tm).
Local Definition F := boundary_loop_context 1 (A W X a b) l r.
Local Definition M :=
  posted_boundary_point_comparison_type (wk 4 W) (wk 4 X) (wk 4 B) (wk 4 p) (wk 4 a) (wk 4 b) (wk 4 l) (wk 4 r) (wk 4 s) (var 3) (var 1).
Definition post_square_boundary_point_center ql qr bl br :=
  equality_independent_points false false 1 1 (L W X a b l) (R W X a b r)
    (il W X a b l) (ir W X a b r) M (posted_boundary_identity_transport W X B p a b l r s) ql bl qr br.
Local Lemma M_at ql qr bl br : M[^ [br;qr;bl;ql]] = posted_boundary_point_comparison_type W X B p a b l r s ql qr.
Proof.
  unfold M. rewrite motive_result_action.
  now rewrite !(SourceSubstitution.subst_args_cancel_wk [br;qr;bl;ql]).
Qed.

Theorem post_square_boundary_point_center_typed Sigma Gamma ql qr bl br :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) ->
  derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma B star) ->
  derivable Sigma (j_tm Gamma p (mapT X B)) ->
  derivable Sigma (j_tm Gamma a (mapT W X)) ->
  derivable Sigma (j_tm Gamma b (mapT W X)) ->
  derivable Sigma (j_tm Gamma l (A W X a b)) ->
  derivable Sigma (j_tm Gamma r (A W X a b)) ->
  derivable Sigma (j_tm Gamma s (S W X B p a b l r)) ->
  derivable Sigma (j_tm Gamma ql (L W X a b l)) ->
  derivable Sigma (j_tm Gamma qr (R W X a b r)) ->
  derivable Sigma (j_tm Gamma bl (eqT (L W X a b l) ql (il W X a b l))) ->
  derivable Sigma (j_tm Gamma br (eqT (R W X a b r) qr (ir W X a b r))) ->
  derivable Sigma (j_tm Gamma (post_square_boundary_point_center ql qr bl br) (posted_boundary_point_comparison_type W X B p a b l r s ql qr)).
Proof.
  intros checked W_type X_type B_type p_type a_type b_type l_type r_type s_type
    ql_type qr_type bl_type br_type.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked l_type)) as A_type.
  assert (A_gap : derivable Sigma (j_side (s_gap Eq 1 (A W X a b))))
    by (eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]).
  pose proof (boundary_loop_context_typed 1 (A W X a b) l r Sigma Gamma
    checked A_type A_gap l_type r_type) as frame.
  destruct (boundary_loop_context_arguments 1 (A W X a b) l r Sigma Gamma
    checked frame l_type r_type) as [l' [r' [ql' [qr' _]]]].
  pose proof (weaken_typed_term_aligned _ _ F _ _ checked frame W_type) as W'.
  pose proof (weaken_typed_term_aligned _ _ F _ _ checked frame X_type) as X'.
  pose proof (weaken_typed_term_aligned _ _ F _ _ checked frame B_type) as B'.
  pose proof (weaken_typed_term_aligned _ _ F _ _ checked frame p_type) as p'.
  pose proof (weaken_typed_term_aligned _ _ F _ _ checked frame a_type) as a'.
  pose proof (weaken_typed_term_aligned _ _ F _ _ checked frame b_type) as b'.
  pose proof (weaken_typed_term_aligned _ _ F _ _ checked frame s_type) as s'.
  cbn [F boundary_loop_context second_point_frame length app] in s'.
  unfold wk_ty,A in l',r',ql',qr'.
  rewrite ren_ty_as_sub,subst_eqm,<- !wk_as_sub in l',r'.
  assert (cell_action : forall rho C u v, sub_ty rho (cell Eq 1 C u v) =
    cell Eq 1 (sub_ty rho C) (sub rho u) (sub rho v)) by reflexivity.
  rewrite ren_ty_as_sub, subst_eqm, <- !wk_as_sub in ql',qr'.
  change (derivable Sigma (j_tm (F ++ Gamma) (wk 4 s) (wk_ty 4 (S W X B p a b l r)))) in s'.
  unfold wk_ty,S,P,DiagonalRetractionPasting.post in s'.
  rewrite ren_ty_as_sub,subst_eqq,!subst_thenm,!DiagonalPathSubstitution.post_equation_substitution,<- !wk_as_sub in s'.
  assert (M_type : derivable Sigma (j_ty (F ++ Gamma) M)).
  { set (w:=wk 4 W); set (x:=wk 4 X); set (b0:=wk 4 B); set (p0:=wk 4 p); set (a0:=wk 4 a); set (a1:=wk 4 b).
    pose proof (sphere_post_equation_typed _ _ _ _ _ _ _ _ _ checked W' X' B' a' b' l' p') as pl.
    pose proof (sphere_post_equation_typed _ _ _ _ _ _ _ _ _ checked W' X' B' a' b' r' p') as pr.
    pose proof (post_unary_eq_comparison_typed Sigma (F ++ Gamma) w x b0 a0 a1 (wk 4 l) (wk 4 l) (var 3) p0
      checked W' X' B' p' a' b' l' l' ql') as ql_post.
    pose proof (post_unary_eq_comparison_typed Sigma (F ++ Gamma) w x b0 a0 a1 (wk 4 r) (wk 4 r) (var 1) p0
      checked W' X' B' p' a' b' r' r' qr') as qr_post.
    cbn zeta in ql_post,qr_post. rewrite post_unary_eq_comparison_type in ql_post,qr_post.
    pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked pl)) as K_type.
    assert (K_gap : derivable Sigma (j_side (s_gap Eq 1 (B0 w x b0 p0 a0 a1))))
      by (eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]).
    pose proof (equality_endpoint_transport_typed Sigma (F ++ Gamma) 1 (B0 w x b0 p0 a0 a1) (P w x b0 p0 a0 a1 (wk 4 l))
      (P w x b0 p0 a0 a1 (wk 4 r)) (P w x b0 p0 a0 a1 (wk 4 l)) (P w x b0 p0 a0 a1 (wk 4 r))
      (wk 4 s) (Q w x b0 p0 a0 a1 (wk 4 l) (var 3)) (Q w x b0 p0 a0 a1 (wk 4 r) (var 1))
      checked K_type K_gap pl pr pl pr s' ql_post qr_post) as transported.
    unfold M,posted_boundary_point_comparison_type. apply equality_type_formation_at_last_gap; [|exact transported|exact s'].
    exact (Logic.proj2 (term_presupposition _ _ _ _ checked transported)). }
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked ql_type)) as L_type.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked qr_type)) as R_type.
  assert (L_gap : derivable Sigma (j_side (s_gap Eq 1 (L W X a b l))))
    by (eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]).
  assert (R_gap : derivable Sigma (j_side (s_gap Eq 1 (R W X a b r))))
    by (eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]).
  pose proof (refl_at_typed Sigma Gamma 1 (A W X a b) l l L_type) as il_type.
  pose proof (refl_at_typed Sigma Gamma 1 (A W X a b) r r R_type) as ir_type.
  assert (raw_beta : derivable Sigma (j_tm Gamma (posted_boundary_identity_transport W X B p a b l r s)
    (independent_center_type 1 1 (L W X a b l) (R W X a b r) (il W X a b l) (ir W X a b r) M))).
  { rewrite independent_center_type_arguments. unfold eq_point_data. cbn [List.app].
    rewrite M_at.
    exact (posted_boundary_identity_transport_typed W X B p a b l r s Sigma Gamma checked W_type X_type B_type p_type a_type b_type l_type r_type s_type). }
  pose proof (equality_independent_points_typed false false 1 1 (L W X a b l) (R W X a b r)
    (il W X a b l) (ir W X a b r) M (posted_boundary_identity_transport W X B p a b l r s) Sigma Gamma ql bl qr br
    checked L_type R_type il_type ir_type L_gap R_gap ql_type qr_type bl_type br_type M_type
    ltac:(discriminate) raw_beta) as actual.
  now rewrite M_at in actual.
Qed.
Local Definition id_l := il W X a b l.
Local Definition id_r := ir W X a b r.
Local Definition beta_l := reflT (L W X a b l) id_l.
Local Definition beta_r := reflT (R W X a b r) id_r.
Definition post_square_boundary_point_center_beta :=
  independent_beta_chain false false 1 1 (L W X a b l) (R W X a b r) id_l id_r M
    (posted_boundary_identity_transport W X B p a b l r s) 1.

Theorem post_square_boundary_point_center_beta_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) ->
  derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma B star) ->
  derivable Sigma (j_tm Gamma p (mapT X B)) ->
  derivable Sigma (j_tm Gamma a (mapT W X)) ->
  derivable Sigma (j_tm Gamma b (mapT W X)) ->
  derivable Sigma (j_tm Gamma l (A W X a b)) ->
  derivable Sigma (j_tm Gamma r (A W X a b)) ->
  derivable Sigma (j_tm Gamma s (S W X B p a b l r)) ->
  derivable Sigma (j_tm Gamma post_square_boundary_point_center_beta
    (eqT (posted_boundary_point_comparison_type W X B p a b l r s id_l id_r)
      (post_square_boundary_point_center id_l id_r beta_l beta_r) (posted_boundary_identity_transport W X B p a b l r s))).
Proof.
  intros checked W_type X_type B_type p_type a_type b_type l_type r_type s_type.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked l_type)) as A_type.
  pose proof (formed_higher_reflexivity_typed _ _ _ _ _ _ _ A_type l_type) as il_type.
  pose proof (formed_higher_reflexivity_typed _ _ _ _ _ _ _ A_type r_type) as ir_type.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked il_type)) as L_type.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked ir_type)) as R_type.
  pose proof (formed_higher_reflexivity_typed _ _ _ _ _ _ _ L_type il_type) as beta_l_type.
  pose proof (formed_higher_reflexivity_typed _ _ _ _ _ _ _ R_type ir_type) as beta_r_type.
  pose proof (post_square_boundary_point_center_typed Sigma Gamma id_l id_r beta_l beta_r
    checked W_type X_type B_type p_type a_type b_type l_type r_type s_type il_type ir_type beta_l_type beta_r_type) as app.
  assert (inst : independent_center_type 1 1 (L W X a b l) (R W X a b r) id_l id_r M =
    posted_boundary_point_comparison_type W X B p a b l r s id_l id_r).
  { rewrite independent_center_type_arguments. unfold eq_point_data. cbn [List.app]. apply M_at. }
  unfold post_square_boundary_point_center in app |- *.
  rewrite <- inst in app |- *.
  unfold post_square_boundary_point_center_beta.
  eapply independent_beta_chain_typed; try eassumption.
  - rewrite inst. eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity].
  - rewrite inst. reflexivity.
Qed.
End Points.

Lemma posted_boundary_identity_transport_substitution rho W X B p a b l r s :
  sub rho (posted_boundary_identity_transport W X B p a b l r s) =
  posted_boundary_identity_transport (sub rho W) (sub rho X) (sub rho B) (sub rho p) (sub rho a) (sub rho b)
    (sub rho l) (sub rho r) (sub rho s).
Proof.
  unfold posted_boundary_identity_transport.
  rewrite EqualityEndpointTransportActions.equality_endpoint_transport_beta_aligned_substitution.
  assert (post_action : forall u q, sub rho (Q W X B p a b u q) =
    Q (sub rho W) (sub rho X) (sub rho B) (sub rho p) (sub rho a) (sub rho b) (sub rho u) (sub rho q)).
  { intros. exact (f_equal term (post_unary_eq_comparison_substitution rho W X B a b u u q p)). }
  rewrite !post_action.
  change (sub rho (post_square_reflexivity ?w ?x ?b ?p ?a ?v ?u))
    with (post_square_reflexivity (sub rho w) (sub rho x) (sub rho b) (sub rho p) (sub rho a) (sub rho v) (sub rho u)).
  change (sub rho (post_square_reflexivity ?w ?x ?b ?p ?a ?v ?u))
    with (post_square_reflexivity (sub rho w) (sub rho x) (sub rho b) (sub rho p) (sub rho a) (sub rho v) (sub rho u)).
  unfold B0,P,il,ir,A,DiagonalRetractionPasting.post.
  now rewrite !subst_reflT,!subst_eqm,!subst_thenm,!DiagonalPathSubstitution.post_equation_substitution.
Qed.

Lemma post_square_boundary_point_center_substitution rho W X B p a b l r s ql qr bl br :
  sub rho (post_square_boundary_point_center W X B p a b l r s ql qr bl br) =
  post_square_boundary_point_center (sub rho W) (sub rho X) (sub rho B) (sub rho p) (sub rho a) (sub rho b)
    (sub rho l) (sub rho r) (sub rho s) (sub rho ql) (sub rho qr) (sub rho bl) (sub rho br).
Proof.
  unfold post_square_boundary_point_center,M,L,R,il,ir,A.
  rewrite equality_independent_points_substitution, !subst_eqq, !subst_reflT, !subst_eqm,
    motive_result_action, posted_boundary_identity_transport_substitution.
  assert (shift : forall t, sub (up_sub 2 (up_sub 2 rho)) (wk 4 t) = wk 4 (sub rho t)).
  { intro t. replace (wk 4 t) with (wk 2 (wk 2 t)) by exact (wk_add 2 2 t).
    rewrite !sub_wk_ambient. exact (wk_add 2 2 (sub rho t)). }
  now rewrite !shift.
Qed.

Lemma posted_boundary_move_substitution rho W X B p a b l r s ql qr :
  sub rho (posted_boundary_move W X B p a b l r s ql qr) =
  posted_boundary_move (sub rho W) (sub rho X) (sub rho B) (sub rho p) (sub rho a) (sub rho b)
    (sub rho l) (sub rho r) (sub rho s) (sub rho ql) (sub rho qr).
Proof.
  unfold posted_boundary_move,B0,P,Q,DiagonalRetractionPasting.post.
  rewrite equality_endpoint_transport_substitution,subst_eqm,!subst_thenm,!DiagonalPathSubstitution.post_equation_substitution.
  assert (action : forall t q, sub rho (term (post_unary_eq_comparison W X B a b t t q p)) =
    term (post_unary_eq_comparison (sub rho W) (sub rho X) (sub rho B) (sub rho a) (sub rho b)
      (sub rho t) (sub rho t) (sub rho q) (sub rho p))).
  { intros. exact (f_equal term (post_unary_eq_comparison_substitution rho W X B a b t t q p)). }
  now rewrite !action.
Qed.
