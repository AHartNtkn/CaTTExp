(* Naturality of the posting comparison in one leg of its endpoint transport. *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ConeSubstitution ContractionReflexivityTyping ComposedConstantResultNaturality ConstantResultComposition ConstantResultPathChange
  DiagonalPathSubstitution DiagonalRetractionPasting EqualityDifferenceReadback EqualityEndpointTransport
  EqualityPathTransport EqualityPointElimination PostCubeAsCongruence PostCubeReflexivity PasteSubstitution PostSquareBoundaryPairPoint PostUnaryCube
  PostUnaryEqComparison Presupposition RenamingInduction RenamingSound RenamingSyntax RenamingSubstitution ResultTypeFormation SphereBridgeTyping SourceSubstitution SquareResultCongruence TypedRenaming.
Import ListNotations.
Local Opaque thenm postc glue pull_sg cone_beta.

Local Lemma transport_body_typed Sigma Gamma (side : bool) g A u v x y path fixed :
  definitions_ok Sigma ->
  derivable Sigma (j_ty Gamma A) ->
  derivable Sigma (j_side (s_gap Eq g A)) ->
  derivable Sigma (j_tm Gamma u A) ->
  derivable Sigma (j_tm Gamma v A) ->
  derivable Sigma (j_tm Gamma x A) ->
  derivable Sigma (j_tm Gamma y A) ->
  derivable Sigma (j_tm Gamma path (cell Eq g A u v)) ->
  derivable Sigma (j_tm Gamma fixed (if side then cell Eq g A y v else cell Eq g A x u)) ->
  let S := if side then cell Eq g A x u else cell Eq g A y v in
  derivable Sigma (j_tm (S :: Gamma)
    (equality_endpoint_transport g (wk_ty 1 A) (wk 1 u) (wk 1 v) (wk 1 x) (wk 1 y) (wk 1 path)
      (if side then var 0 else wk 1 fixed) (if side then wk 1 fixed else var 0))
    (wk_ty 1 (cell Eq g A x y))).
Proof.
  intros checked A_type gap u_type v_type x_type y_type path_type fixed_type S.
  assert (frame : derivable Sigma (j_ctx (S :: Gamma))).
  { apply reflexivity_context_extend. unfold S. destruct side; apply reflexivity_cell_formation; try assumption;
      now apply derivable_side_holds in gap. }
  pose proof (weaken_typed_term_aligned _ _ [S] _ _ checked frame u_type) as u'.
  pose proof (weaken_typed_term_aligned _ _ [S] _ _ checked frame v_type) as v'.
  pose proof (weaken_typed_term_aligned _ _ [S] _ _ checked frame x_type) as x'.
  pose proof (weaken_typed_term_aligned _ _ [S] _ _ checked frame y_type) as y'.
  pose proof (weaken_typed_term_aligned _ _ [S] _ _ checked frame path_type) as path'.
  pose proof (weaken_typed_term_aligned _ _ [S] _ _ checked frame fixed_type) as fixed'.
  pose proof (variable_derivable Sigma (S :: Gamma) 0 S frame eq_refl) as var'.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked u')) as A'.
  assert (gap' : derivable Sigma (j_side (s_gap Eq g (wk_ty 1 A)))).
  { eapply derive; [apply r_side|constructor]. unfold wk_ty. apply rename_gap. now apply derivable_side_holds in gap. }
  unfold S in var' |- *. destruct side; eapply equality_endpoint_transport_typed; eassumption.
Qed.

Section OneLeg.
Context (side : bool) (W X B p a b u v x y field fixed : tm).
Local Definition A := eqm W X a b.
Local Definition K := eqm W B (thenm W X B a p) (thenm W X B b p).
Local Definition P := DiagonalRetractionPasting.post W X B a b p.
Local Definition pair0 := if side then x else y.
Local Definition source0 := if side then u else v.
Local Definition pair1 := if side then y else x.
Local Definition source1 := if side then v else u.
Local Definition left t := if side then t else fixed.
Local Definition right t := if side then fixed else t.
Local Definition S := eqq W X a b pair0 source0.
Local Definition T := eqq W X a b x y.
Local Definition S' := eqq W B (thenm W X B a p) (thenm W X B b p) (P pair0) (P source0).
Local Definition T' := eqq W B (thenm W X B a p) (thenm W X B b p) (P x) (P y).
Local Definition post_square l r t := term (post_unary_eq_comparison W X B a b l r t p).
Local Definition post_cube l r t z c := term (post_unary_cube W X B a b l r t z c p).
Local Definition qt := post_square pair0 source0.
Local Definition ft := post_square pair1 source1 fixed.
Local Definition pp := post_square u v field.
Local Definition move q := equality_endpoint_transport 1 A u v x y field (left q) (right q).
Local Definition move_base q :=
  equality_endpoint_transport 1 K (P u) (P v) (P x) (P y) pp
    (if side then qt q else ft) (if side then ft else qt q).
Local Definition beta q := post_square_boundary_pair_point W X B p a b u v field x y (left q) (right q).
Local Definition source_action s t c := equality_endpoint_transport_change side 1 A u v x y field fixed s t c.
Local Definition base_action s t c := equality_endpoint_transport_change side 1 K (P u) (P v) (P x) (P y)
  pp ft (qt s) (qt t) (post_cube pair0 source0 s t c).
Definition post_square_boundary_pair_naturality_type s t c :=
  eqT (cell Eq 1 T' (post_square x y (move s)) (move_base t))
    (target_transport 1 T' (post_square x y (move s)) (post_square x y (move t)) (move_base t)
      (post_cube x y (move s) (move t) (source_action s t c)) (beta t))
    (target_transport 1 T' (post_square x y (move s)) (move_base s) (move_base t)
      (beta s) (base_action s t c)).
Lemma post_square_boundary_pair_naturality_type_expansion s t c :
  post_square_boundary_pair_naturality_type s t c =
  let A := eqm W X a b in
  let K := eqm W B (thenm W X B a p) (thenm W X B b p) in
  let P := DiagonalRetractionPasting.post W X B a b p in
  let T' := eqq W B (thenm W X B a p) (thenm W X B b p) (P x) (P y) in
  let post_square l r t := term (post_unary_eq_comparison W X B a b l r t p) in
  let post_cube l r t z c := term (post_unary_cube W X B a b l r t z c p) in
  let source q := equality_endpoint_transport 1 A u v x y field
    (if side then q else fixed) (if side then fixed else q) in
  let target q := equality_endpoint_transport 1 K (P u) (P v) (P x) (P y) (post_square u v field)
    (if side then post_square (if side then x else y) (if side then u else v) q
      else post_square (if side then y else x) (if side then v else u) fixed)
    (if side then post_square (if side then y else x) (if side then v else u) fixed
      else post_square (if side then x else y) (if side then u else v) q) in
  let comparison q := post_square_boundary_pair_point W X B p a b u v field x y
    (if side then q else fixed) (if side then fixed else q) in
  let a := equality_endpoint_transport_change side 1 A u v x y field fixed s t c in
  let b := equality_endpoint_transport_change side 1 K (P u) (P v) (P x) (P y) (post_square u v field)
    (post_square (if side then y else x) (if side then v else u) fixed)
    (post_square (if side then x else y) (if side then u else v) s)
    (post_square (if side then x else y) (if side then u else v) t)
    (post_cube (if side then x else y) (if side then u else v) s t c) in
  eqT (cell Eq 1 T' (post_square x y (source s)) (target t))
    (target_transport 1 T' (post_square x y (source s)) (post_square x y (source t)) (target t)
      (post_cube x y (source s) (source t) a) (comparison t))
    (target_transport 1 T' (post_square x y (source s)) (target s) (target t) (comparison s) b).
Proof. reflexivity. Qed.
Local Definition open_left := if side then var 0 else wk 1 fixed.
Local Definition open_right := if side then wk 1 fixed else var 0.
Local Definition F := equality_endpoint_transport 1 (wk_ty 1 A)
  (wk 1 u) (wk 1 v) (wk 1 x) (wk 1 y) (wk 1 field) open_left open_right.
Local Definition G := post_square_body W X B p a b pair0 source0.
Local Definition H := post_square_body W X B p a b x y.
Local Definition I := equality_endpoint_transport 1 (wk_ty 1 K)
  (wk 1 (P u)) (wk 1 (P v)) (wk 1 (P x)) (wk 1 (P y)) (wk 1 pp)
  (if side then var 0 else wk 1 ft) (if side then wk 1 ft else var 0).
Local Definition eta :=
  post_square_boundary_pair_point (wk 1 W) (wk 1 X) (wk 1 B) (wk 1 p) (wk 1 a) (wk 1 b)
    (wk 1 u) (wk 1 v) (wk 1 field) (wk 1 x) (wk 1 y) open_left open_right.

Local Lemma F_at z : F[! [z]] = move z.
Proof.
  unfold F,move,open_left,open_right,left,right.
  rewrite equality_endpoint_transport_substitution, EqualityPointElimination.substitute_at_one_weakening.
  destruct side; now rewrite !(SourceSubstitution.subst_args_cancel_wk [z]).
Qed.
Local Lemma I_at z : I[! [qt z]] = move_base z.
Proof.
  unfold I,move_base.
  rewrite equality_endpoint_transport_substitution, EqualityPointElimination.substitute_at_one_weakening.
  destruct side; now rewrite !(SourceSubstitution.subst_args_cancel_wk [qt z]).
Qed.
Local Lemma eta_at z : eta[! [z]] = beta z.
Proof.
  unfold eta,beta,open_left,open_right,left,right. rewrite post_square_boundary_pair_point_substitution.
  destruct side; now rewrite !(SourceSubstitution.subst_args_cancel_wk [z]).
Qed.

Local Lemma F_post_body :
  compose_open_terms H F =
  term (post_unary_eq_comparison (wk 1 W) (wk 1 X) (wk 1 B) (wk 1 a) (wk 1 b) (wk 1 x) (wk 1 y) F (wk 1 p)).
Proof.
  unfold compose_open_terms,H,post_square_body. rewrite post_square_term_substitution.
  now rewrite !ConstantResultComposition.head_update_keeps_weakening.
Qed.
Local Lemma I_post_body :
  compose_open_terms I G =
  equality_endpoint_transport 1 (wk_ty 1 K) (wk 1 (P u)) (wk 1 (P v)) (wk 1 (P x)) (wk 1 (P y)) (wk 1 pp)
    (if side then G else wk 1 ft) (if side then wk 1 ft else G).
Proof.
  unfold compose_open_terms,I. rewrite equality_endpoint_transport_substitution,
    ConstantResultComposition.head_update_keeps_type_weakening.
  destruct side; now rewrite !ConstantResultComposition.head_update_keeps_weakening.
Qed.
Local Lemma F_post_at z : (compose_open_terms H F)[! [z]] = post_square x y (move z).
Proof. rewrite compose_open_terms_instance,F_at. apply post_square_body_at. Qed.
Local Lemma I_post_at z : (compose_open_terms I G)[! [z]] = move_base z.
Proof. unfold G. rewrite compose_open_terms_instance,post_square_body_at. apply I_at. Qed.

Section Assumptions.
Context (Sigma : list opaque) (Gamma : list ty).
Context (checked : definitions_ok Sigma)
  (W_type : derivable Sigma (j_tm Gamma W star)) (X_type : derivable Sigma (j_tm Gamma X star))
  (B_type : derivable Sigma (j_tm Gamma B star)) (p_type : derivable Sigma (j_tm Gamma p (mapT X B)))
  (a_type : derivable Sigma (j_tm Gamma a (mapT W X))) (b_type : derivable Sigma (j_tm Gamma b (mapT W X)))
  (u_type : derivable Sigma (j_tm Gamma u A)) (v_type : derivable Sigma (j_tm Gamma v A))
  (x_type : derivable Sigma (j_tm Gamma x A)) (y_type : derivable Sigma (j_tm Gamma y A))
  (field_type : derivable Sigma (j_tm Gamma field (eqq W X a b u v)))
  (fixed_type : derivable Sigma (j_tm Gamma fixed (eqq W X a b pair1 source1))).
Local Lemma source0_type : derivable Sigma (j_tm Gamma source0 A).
Proof. unfold source0; destruct side; assumption. Qed.
Local Lemma source1_type : derivable Sigma (j_tm Gamma source1 A).
Proof. unfold source1; destruct side; assumption. Qed.
Local Lemma pair0_type : derivable Sigma (j_tm Gamma pair0 A).
Proof. unfold pair0; destruct side; assumption. Qed.
Local Lemma pair1_type : derivable Sigma (j_tm Gamma pair1 A).
Proof. unfold pair1; destruct side; assumption. Qed.
Local Lemma post_leg_type t :
  derivable Sigma (j_tm Gamma t A) -> derivable Sigma (j_tm Gamma (P t) K).
Proof.
  intros Ht. exact (sphere_post_equation_typed _ _ _ _ _ _ _ _ _
    checked W_type X_type B_type a_type b_type Ht p_type).
Qed.
Local Lemma post_square_typed l r t :
  derivable Sigma (j_tm Gamma l A) ->
  derivable Sigma (j_tm Gamma r A) ->
  derivable Sigma (j_tm Gamma t (eqq W X a b l r)) ->
  derivable Sigma (j_tm Gamma (post_square l r t)
    (eqq W B (thenm W X B a p) (thenm W X B b p) (P l) (P r))).
Proof.
  intros H_l H_r H_t.
  pose proof (post_unary_eq_comparison_typed Sigma Gamma W X B a b l r t p
    checked W_type X_type B_type p_type a_type b_type H_l H_r H_t) as post.
  cbn zeta in post. now rewrite post_unary_eq_comparison_type in post.
Qed.
Local Lemma post_cube_typed l r t z c :
  derivable Sigma (j_tm Gamma l A) ->
  derivable Sigma (j_tm Gamma r A) ->
  derivable Sigma (j_tm Gamma t (eqq W X a b l r)) ->
  derivable Sigma (j_tm Gamma z (eqq W X a b l r)) ->
  derivable Sigma (j_tm Gamma c (eqT (eqq W X a b l r) t z)) ->
  derivable Sigma (j_tm Gamma (post_cube l r t z c)
    (eqT (eqq W B (thenm W X B a p) (thenm W X B b p) (P l) (P r)) (post_square l r t) (post_square l r z))).
Proof.
  intros H_l H_r H_t H_z H_c.
  pose proof (post_unary_cube_typed Sigma Gamma W X B a b l r t z c p
    checked W_type X_type B_type p_type a_type b_type H_l H_r H_t H_z H_c) as post.
  cbn zeta in post. now rewrite post_unary_cube_type,post_unary_eq_comparison_type in post.
Qed.

Local Lemma eta_typed :
  derivable Sigma (j_ty Gamma S) ->
  derivable Sigma (j_tm (S :: Gamma) eta (eqT (wk_ty 1 T') (compose_open_terms H F) (compose_open_terms I G))).
Proof.
  intros S_type.
  assert (frame : derivable Sigma (j_ctx (S :: Gamma))) by now apply reflexivity_context_extend.
  pose proof (weaken_typed_term_aligned _ _ [S] _ _ checked frame W_type) as W'.
  pose proof (weaken_typed_term_aligned _ _ [S] _ _ checked frame X_type) as X'.
  pose proof (weaken_typed_term_aligned _ _ [S] _ _ checked frame B_type) as B'.
  pose proof (weaken_typed_term_aligned _ _ [S] _ _ checked frame p_type) as p'.
  pose proof (weaken_typed_term_aligned _ _ [S] _ _ checked frame a_type) as a'.
  pose proof (weaken_typed_term_aligned _ _ [S] _ _ checked frame b_type) as b'.
  pose proof (weaken_typed_term_aligned _ _ [S] _ _ checked frame u_type) as u'.
  pose proof (weaken_typed_term_aligned _ _ [S] _ _ checked frame v_type) as v'.
  pose proof (weaken_typed_term_aligned _ _ [S] _ _ checked frame x_type) as x'.
  pose proof (weaken_typed_term_aligned _ _ [S] _ _ checked frame y_type) as y'.
  pose proof (weaken_typed_term_aligned _ _ [S] _ _ checked frame field_type) as field'.
  pose proof (weaken_typed_term_aligned _ _ [S] _ _ checked frame fixed_type) as fixed'.
  pose proof (variable_derivable Sigma (S :: Gamma) 0 S frame eq_refl) as q'.
  cbn [length] in W',X',B',p',a',b',u',v',x',y',field',fixed'.
  unfold wk_ty in p',a',b',u',v',x',y',field',fixed',q'.
  rewrite !ren_ty_as_sub in p',a',b',u',v',x',y',field',fixed',q'.
  unfold A in u',v',x',y'. rewrite !subst_eqm, <- !wk_as_sub in u',v',x',y'.
  unfold S in q'. rewrite !subst_eqq, <- !wk_as_sub in field',fixed',q'.
  rewrite mapT_weakening_substitution in p',a',b'.
  assert (left' : derivable Sigma (j_tm (S :: Gamma) open_left
    (eqq (wk 1 W) (wk 1 X) (wk 1 a) (wk 1 b) (wk 1 x) (wk 1 u)))).
  { unfold S,open_left,pair0,source0,pair1,source1 in *. destruct side; assumption. }
  assert (right' : derivable Sigma (j_tm (S :: Gamma) open_right
    (eqq (wk 1 W) (wk 1 X) (wk 1 a) (wk 1 b) (wk 1 y) (wk 1 v)))).
  { unfold S,open_right,pair0,source0,pair1,source1 in *. destruct side; assumption. }
  pose proof (post_square_boundary_pair_point_typed (wk 1 W) (wk 1 X) (wk 1 B) (wk 1 p) (wk 1 a) (wk 1 b)
    (wk 1 u) (wk 1 v) (wk 1 field) Sigma (S :: Gamma) (wk 1 x) (wk 1 y) open_left open_right
    checked W' X' B' p' a' b' u' v' field' x' y' left' right') as posted.
  rewrite F_post_body,I_post_body.
  unfold wk_ty,T',K,P,pp,G,ft,post_square_body,post_square,DiagonalRetractionPasting.post.
  rewrite ren_ty_as_sub, subst_eqq,!subst_thenm,!DiagonalPathSubstitution.post_equation_substitution, <- !wk_as_sub.
  unfold F,wk_ty. rewrite !ren_ty_as_sub.
  unfold A,K,P,DiagonalRetractionPasting.post. rewrite !subst_eqm,!subst_thenm, <- !wk_as_sub.
  rewrite (wk_as_sub 1 (term (post_unary_eq_comparison W X B a b u v field p))),post_square_term_substitution, <- !wk_as_sub.
  rewrite (wk_as_sub 1 (term (post_unary_eq_comparison W X B a b pair1 source1 fixed p))),post_square_term_substitution, <- !wk_as_sub.
  assert (post_weak : forall z, wk 1 (DiagonalRetractionPasting.post W X B a b p z) =
    DiagonalRetractionPasting.post (wk 1 W) (wk 1 X) (wk 1 B) (wk 1 a) (wk 1 b) (wk 1 p) (wk 1 z)).
  { intro z. unfold DiagonalRetractionPasting.post.
    rewrite (wk_as_sub 1 (term (postc (Cel (Hm W X a b) z) B p))).
    now rewrite DiagonalPathSubstitution.post_equation_substitution, <- !wk_as_sub. }
  unfold DiagonalRetractionPasting.post in post_weak. rewrite !post_weak.
  unfold eta,S,pair0,source0,pair1,source1,open_left,open_right in *. destruct side; exact posted.
Qed.

Theorem post_square_boundary_pair_naturality_typed s t c :
  derivable Sigma (j_tm Gamma s S) ->
  derivable Sigma (j_tm Gamma t S) ->
  derivable Sigma (j_tm Gamma c (eqT S s t)) ->
  exists comparison, derivable Sigma (j_tm Gamma comparison (post_square_boundary_pair_naturality_type s t c)).
Proof.
  intros st tt ct.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked st)) as S_type.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked x_type)) as A_type.
  pose proof (post_leg_type _ u_type) as Pu.
  pose proof (post_leg_type _ v_type) as Pv.
  pose proof (post_leg_type _ x_type) as Px.
  pose proof (post_leg_type _ y_type) as Py.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked Px)) as K_type.
  assert (A_gap : derivable Sigma (j_side (s_gap Eq 1 A)))
    by (eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]).
  assert (K_gap : derivable Sigma (j_side (s_gap Eq 1 K)))
    by (eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]).
  pose proof (post_square_typed _ _ _ u_type v_type field_type) as post_field.
  pose proof (post_square_typed _ _ _ pair1_type source1_type fixed_type) as post_fixed.
  pose proof (post_square_typed _ _ _ pair0_type source0_type st) as post_s.
  pose proof (post_square_typed _ _ _ pair0_type source0_type tt) as post_t.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked post_s)) as S'_type.
  assert (T_type : derivable Sigma (j_ty Gamma T)).
  { apply reflexivity_cell_formation; try assumption. now apply derivable_side_holds in A_gap. }
  assert (T'_type : derivable Sigma (j_ty Gamma T')).
  { apply reflexivity_cell_formation; try assumption. now apply derivable_side_holds in K_gap. }
  assert (F_type : derivable Sigma (j_tm (S :: Gamma) F (wk_ty 1 T))).
  { unfold F,open_left,open_right,S,T,pair0,source0,pair1,source1 in *.
    pose proof (transport_body_typed Sigma Gamma side 1 A u v x y field fixed
      checked A_type A_gap u_type v_type x_type y_type field_type) as Hbody.
    destruct side; exact (Hbody fixed_type). }
  assert (I_type : derivable Sigma (j_tm (S' :: Gamma) I (wk_ty 1 T'))).
  { unfold I,S',T',ft,pair0,source0,pair1,source1 in *.
    pose proof (transport_body_typed Sigma Gamma side 1 K (P u) (P v) (P x) (P y) pp
      (post_square (if side then y else x) (if side then v else u) fixed)
      checked K_type K_gap Pu Pv Px Py post_field) as Hbody.
    destruct side; exact (Hbody post_fixed). }
  pose proof (post_square_body_typed W X B p a b pair0 source0 Sigma Gamma
    checked W_type X_type B_type p_type a_type b_type pair0_type source0_type S_type) as G_type.
  pose proof (post_square_body_typed W X B p a b x y Sigma Gamma
    checked W_type X_type B_type p_type a_type b_type x_type y_type T_type) as H_type.
  pose proof (eta_typed S_type) as eta_type.
  assert (move_typed : forall q, derivable Sigma (j_tm Gamma q S) -> derivable Sigma (j_tm Gamma (move q) T)).
  { intros q qt'. unfold move,left,right,S,pair0,source0,pair1,source1 in *.
    destruct side; eapply equality_endpoint_transport_typed; eassumption. }
  assert (beta_typed : forall q, derivable Sigma (j_tm Gamma q S) ->
    derivable Sigma (j_tm Gamma (beta q) (eqT T' (post_square x y (move q)) (move_base q)))).
  { intros q qt'. unfold beta,move,move_base,left,right,S,qt,ft,pair0,source0,pair1,source1 in *.
    destruct side; eapply post_square_boundary_pair_point_typed; eassumption. }
  assert (source_action_type : derivable Sigma (j_tm Gamma (source_action s t c) (eqT T (move s) (move t)))).
  { unfold source_action,move,left,right,S,pair0,source0,pair1,source1 in *.
    destruct side; eapply equality_endpoint_transport_change_typed; eassumption. }
  pose proof (post_cube_typed _ _ _ _ _ pair0_type source0_type st tt ct) as post_c.
  assert (base_action_type : derivable Sigma (j_tm Gamma (base_action s t c) (eqT T' (move_base s) (move_base t)))).
  { unfold base_action,move_base,S,T',ft,qt,pair0,source0,pair1,source1 in *.
    destruct side; eapply equality_endpoint_transport_change_typed; eassumption. }
  pose proof (post_cube_as_congruence_typed W X B p a b x y (move s) Sigma Gamma (move t) (source_action s t c)
    checked W_type X_type B_type p_type a_type b_type x_type y_type
    (move_typed _ st) (move_typed _ tt) source_action_type) as left_cap.
  pose proof (post_cube_as_congruence_typed W X B p a b pair0 source0 s Sigma Gamma t c
    checked W_type X_type B_type p_type a_type b_type pair0_type source0_type st tt ct) as leg_cap.
  rewrite post_cube_as_congruence_type_expansion in leg_cap,left_cap.
  set (iter_base := square_result_congruence 1 S' T' I (qt s) (qt t) (square_result_congruence 1 S S' G s t c)).
  set (native_leg := post_cube pair0 source0 s t c).
  set (cong_leg := square_result_congruence 1 S S' G s t c).
  assert (S'_gap : derivable Sigma (j_side (s_gap Eq 1 S')))
    by (eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]).
  assert (S_gap : derivable Sigma (j_side (s_gap Eq 1 S)))
    by (eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]).
  pose proof ct as c_cell.
  change (derivable Sigma (j_tm Gamma c (cell Eq 1 S s t))) in c_cell.
  pose proof (constant_result_congruence_typed Sigma Gamma 1 S S' G s t c checked S_type S'_type S_gap
    (fun z => formed_higher_reflexivity_typed _ _ _ _ _ _ z S'_type) G_type st tt c_cell) as cong_leg_type.
  change (derivable Sigma (j_tm Gamma cong_leg (eqT S' (G[! [s]]) (G[! [t]])))) in cong_leg_type.
  unfold G in cong_leg_type. rewrite !post_square_body_at in cong_leg_type.
  assert (T'_lift_refl : forall z, derivable Sigma (j_tm (cell Eq 1 S' (qt s) (qt t) :: Gamma) z (wk_ty 1 T')) ->
    derivable Sigma (j_tm (cell Eq 1 S' (qt s) (qt t) :: Gamma) (reflT (wk_ty 1 T') z) (eqT (wk_ty 1 T') z z))).
  { intros z z_type. pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked z_type)) as type.
    unfold wk_ty,T' in *. eapply formed_higher_reflexivity_typed; eassumption. }
  assert (span_refl : forall z, derivable Sigma (j_tm Gamma z (eqT T' (I[! [qt s]]) (I[! [qt t]]))) ->
    derivable Sigma (j_tm Gamma (reflT (eqT T' (I[! [qt s]]) (I[! [qt t]])) z)
      (eqT (eqT T' (I[! [qt s]]) (I[! [qt t]])) z z))).
  { intros z z_type. pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked z_type)) as span_type.
    assert (shape : eqT T' (I[! [qt s]]) (I[! [qt t]]) = cell Eq 1 T' (I[! [qt s]]) (I[! [qt t]])) by reflexivity.
    rewrite shape in z_type,span_type |- *. eapply formed_higher_reflexivity_typed; eassumption. }
  pose proof (constant_result_path_change_typed 1 S' T' (qt s) (qt t) I Sigma Gamma native_leg cong_leg
    (post_cube_as_congruence W X B p a b pair0 source0 s t c)
    checked S'_type T'_type S'_gap
    (fun z => formed_higher_reflexivity_typed _ _ _ _ _ _ z T'_type) T'_lift_refl span_refl
    I_type post_s post_t post_c cong_leg_type leg_cap) as right_cap.
  change (derivable Sigma (j_tm Gamma
    (constant_result_path_change 1 S' T' (qt s) (qt t) I native_leg cong_leg
      (post_cube_as_congruence W X B p a b pair0 source0 s t c))
    (eqT (eqT T' (I[! [qt s]]) (I[! [qt t]]))
      (square_result_congruence 1 S' T' I (qt s) (qt t) native_leg) iter_base))) in right_cap.
  rewrite !I_at in right_cap.
  set (left_path := post_cube x y (move s) (move t) (source_action s t c)).
  set (right_path := base_action s t c).
  assert (shape : forall a b, eqT T' a b = cell Eq 1 T' a b) by reflexivity.
  assert (es : derivable Sigma (j_tm Gamma (eta[! [s]])
    (cell Eq 1 T' ((compose_open_terms H F)[! [s]]) ((compose_open_terms I G)[! [s]])))).
  { rewrite F_post_at,I_post_at,eta_at, <- shape. now apply beta_typed. }
  assert (et : derivable Sigma (j_tm Gamma (eta[! [t]])
    (cell Eq 1 T' ((compose_open_terms H F)[! [t]]) ((compose_open_terms I G)[! [t]])))).
  { rewrite F_post_at,I_post_at,eta_at, <- shape. now apply beta_typed. }
  assert (lp : derivable Sigma (j_tm Gamma left_path
    (cell Eq 1 T' ((compose_open_terms H F)[! [s]]) ((compose_open_terms H F)[! [t]])))).
  { rewrite !F_post_at, <- shape. exact (post_cube_typed _ _ _ _ _ x_type y_type (move_typed _ st) (move_typed _ tt) source_action_type). }
  assert (rp : derivable Sigma (j_tm Gamma right_path
    (cell Eq 1 T' ((compose_open_terms I G)[! [s]]) ((compose_open_terms I G)[! [t]])))).
  { rewrite !I_post_at, <- shape. exact base_action_type. }
  assert (lc :
    derivable Sigma (j_tm Gamma (post_cube_as_congruence W X B p a b x y (move s) (move t) (source_action s t c))
      (eqT (cell Eq 1 T' ((compose_open_terms H F)[! [s]]) ((compose_open_terms H F)[! [t]])) left_path
        (square_result_congruence 1 T T' H (F[! [s]]) (F[! [t]]) (square_result_congruence 1 S T F s t c))))).
  { rewrite !F_post_at,!F_at, <- shape. unfold S,F,open_left,open_right,pair0,source0,source_action in *. destruct side; exact left_cap. }
  assert (rc :
    derivable Sigma (j_tm Gamma
      (constant_result_path_change 1 S' T' (qt s) (qt t) I native_leg cong_leg
        (post_cube_as_congruence W X B p a b pair0 source0 s t c))
      (eqT (cell Eq 1 T' ((compose_open_terms I G)[! [s]]) ((compose_open_terms I G)[! [t]])) right_path
        (square_result_congruence 1 S' T' I (G[! [s]]) (G[! [t]]) (square_result_congruence 1 S S' G s t c))))).
  { rewrite !I_post_at. unfold G. rewrite !post_square_body_at, <- shape. unfold iter_base,cong_leg,native_leg,right_path,base_action,qt,G,S,S',I,ft,pair0,source0,pair1,source1 in *. destruct side; exact right_cap. }
  destruct (composed_constant_result_naturality_typed 1 A A K K pair0 source0 x y (P pair0) (P source0) (P x) (P y)
    F H G I eta s t c left_path right_path Sigma Gamma checked S_type T_type S'_type T'_type F_type H_type G_type I_type
    eta_type st tt c_cell es et lp rp _ _ lc rc) as [naturality naturality_type].
  change (derivable Sigma (j_tm Gamma naturality
    (eqT (cell Eq 1 T' ((compose_open_terms H F)[! [s]]) ((compose_open_terms I G)[! [t]]))
      (target_transport 1 T' ((compose_open_terms H F)[! [s]]) ((compose_open_terms H F)[! [t]])
        ((compose_open_terms I G)[! [t]]) left_path (eta[! [t]]))
      (target_transport 1 T' ((compose_open_terms H F)[! [s]]) ((compose_open_terms I G)[! [s]])
        ((compose_open_terms I G)[! [t]]) (eta[! [s]]) right_path)))) in naturality_type.
  exists naturality. rewrite !F_post_at,!I_post_at,!eta_at in naturality_type.
  exact naturality_type.
Qed.
End Assumptions.
End OneLeg.
