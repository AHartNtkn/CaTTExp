(* Transport the level-one comparison pair along equality of square data. *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ConeSubstitution DiagonalComparedFields DiagonalPathSubstitution
  DiagonalRetractionPasting EqualityPathTransport EqualityPointElimination EqualityPointPairs
  PasteSubstitution ProductProjectionTyping PostSquareReflexivity PostUnaryEqComparison PullbackFormation RelativeZeroFieldTransport RelativeZeroOverTransport RenamingSound RenamingSubstitution ResultTypeFormation
  SourceSubstitution SphereBridgeTyping TermFormation TypedRenaming.
Import ListNotations.
Local Opaque thenm postc glue pull_sg cone_beta.

Local Definition open_diagonal_object X B p := pull (wk 2 X) (wk 2 X) (wk 2 B) (wk 2 p) (wk 2 p).
Local Definition open_diagonal X B p := diagonal (wk 2 X) (wk 2 B) (wk 2 p).
Local Definition open_post W X B p a b :=
  DiagonalRetractionPasting.post (wk 2 W) (wk 2 X) (open_diagonal_object X B p)
    (wk 2 a) (wk 2 b) (open_diagonal X B p).
Local Definition open_end W X B p a :=
  thenm (wk 2 W) (wk 2 X) (open_diagonal_object X B p) (wk 2 a) (open_diagonal X B p).
Local Definition open_boundary W X B p a b h k :=
  eqq (wk 2 W) (open_diagonal_object X B p) (open_end W X B p a) (open_end W X B p b)
    (open_post W X B p a b h) (open_post W X B p a b k).

Section OpenFields.
Context (W X B p a b h e0 r0 k' lambda' : tm).
Local Definition open_center := DiagonalRetractionPasting.post W X (pull X X B p p) a a
  (diagonal X B p) (reflT (mapT W X) a).
Local Definition open_rho := fun i => var (2+i).
Local Definition open_hom := diagonal_compared_seeded_hom (wk 2 W) (wk 2 X) (wk 2 B) (wk 2 p)
  (wk 2 a) (wk 2 b) (wk 2 h) k' lambda' (wk 2 e0) (wk 2 r0).
Local Definition open_type := ty_of open_hom.
Local Definition open_base := diagonal_compared_seeded_base (wk 2 W) (wk 2 X) (wk 2 B) (wk 2 p)
  (wk 2 a) (wk 2 b) (wk 2 h) k' lambda' (wk 2 e0) (wk 2 r0).
Local Definition open_over := diagonal_compared_over (wk 1 (wk 2 B)) (wk 1 (wk 2 p))
  (sub_hom (fun i => var (1+i)) open_hom) (wk 1 open_base) (var 0).

Local Lemma centered_post_action :
  sub open_rho open_center = DiagonalRetractionPasting.post (wk 2 W) (wk 2 X) (open_diagonal_object X B p) (wk 2 a) (wk 2 a) (open_diagonal X B p)
    (reflT (mapT (wk 2 W) (wk 2 X)) (wk 2 a)).
Proof.
  unfold open_center, open_diagonal_object, open_diagonal, DiagonalRetractionPasting.post.
  rewrite DiagonalPathSubstitution.post_equation_substitution, diagonal_substitution, pull_substitution, subst_reflT.
  change (sub_ty open_rho (mapT W X)) with (mapT (sub open_rho W) (sub open_rho X)).
  unfold open_rho. now rewrite <- !wk_as_sub.
Qed.

Local Lemma open_compared_types Sigma Gamma F :
  definitions_ok Sigma ->
  length F = 2 ->
  derivable Sigma (j_ctx (F ++ Gamma)) ->
  derivable Sigma (j_tm Gamma W star) ->
  derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma B star) ->
  derivable Sigma (j_tm Gamma p (mapT X B)) ->
  derivable Sigma (j_tm Gamma a (mapT W X)) ->
  derivable Sigma (j_tm Gamma b (mapT W X)) ->
  derivable Sigma (j_tm Gamma h (eqm W X a b)) ->
  derivable Sigma (j_tm Gamma e0 (relative_zero_field_type W X B p a a open_center)) ->
  derivable Sigma (j_tm Gamma r0 (relative_zero_over_type W X B p a a open_center e0)) ->
  derivable Sigma (j_tm (F ++ Gamma) k' (eqm (wk 2 W) (wk 2 X) (wk 2 a) (wk 2 b))) ->
  derivable Sigma (j_tm (F ++ Gamma) lambda'
    (open_boundary W X B p a b (wk 2 h) k')) ->
  derivable Sigma (j_ty (F ++ Gamma) open_type) /\ derivable Sigma (j_ty (open_type :: F ++ Gamma) open_over).
Proof.
  intros checked size frame W_type X_type B_type p_type a_type b_type h_type e0_type r0_type k_type lambda_type.
  pose proof (weaken_typed_term_aligned _ _ F _ _ checked frame W_type) as W'.
  pose proof (weaken_typed_term_aligned _ _ F _ _ checked frame X_type) as X'.
  pose proof (weaken_typed_term_aligned _ _ F _ _ checked frame B_type) as B'.
  pose proof (weaken_typed_term_aligned _ _ F _ _ checked frame p_type) as p'.
  pose proof (weaken_typed_term_aligned _ _ F _ _ checked frame a_type) as a'.
  pose proof (weaken_typed_term_aligned _ _ F _ _ checked frame b_type) as b'.
  pose proof (weaken_typed_term_aligned _ _ F _ _ checked frame h_type) as h'.
  pose proof (weaken_typed_term_aligned _ _ F _ _ checked frame e0_type) as e0'.
  pose proof (weaken_typed_term_aligned _ _ F _ _ checked frame r0_type) as r0'.
  rewrite size in W', X', B', p', a', b', h', e0', r0'.
  unfold wk_ty in p', a', b', h', e0', r0'.
  rewrite !ren_ty_as_sub in p', a', b', h', e0', r0'.
  rewrite !subst_eqm in h'.
  rewrite relative_zero_field_type_substitution in e0'.
  rewrite relative_zero_over_type_substitution in r0'.
  fold open_rho in e0', r0'.
  rewrite centered_post_action in e0', r0'.
  unfold open_rho in e0', r0'.
  rewrite <- !wk_as_sub in h', e0', r0'.
  rewrite <- (wk_as_sub 2 a) in e0', r0'.
  rewrite <- (wk_as_sub 2 e0) in r0'.
  change (derivable Sigma (j_tm (F ++ Gamma) (wk 2 p)
    (mapT (sub open_rho X) (sub open_rho B)))) in p'.
  change (derivable Sigma (j_tm (F ++ Gamma) (wk 2 a)
    (mapT (sub open_rho W) (sub open_rho X)))) in a'.
  change (derivable Sigma (j_tm (F ++ Gamma) (wk 2 b)
    (mapT (sub open_rho W) (sub open_rho X)))) in b'.
  unfold open_rho in p', a', b'. rewrite <- !wk_as_sub in p', a', b'.
  destruct (diagonal_compared_seeded_fields_typed (wk 2 W) (wk 2 X) (wk 2 B) (wk 2 p)
    (wk 2 a) (wk 2 b) (wk 2 h) k' lambda' (wk 2 e0) (wk 2 r0) Sigma (F ++ Gamma)
    checked W' X' B' p' a' b' h' k_type lambda_type e0' r0') as [T_type P_type].
  fold open_hom open_type in T_type. fold open_hom open_base in P_type.
  assert (R_type : derivable Sigma (j_ty (open_type :: F ++ Gamma) open_over)).
  { unfold open_over. apply (diagonal_compared_over_formed Sigma (F ++ Gamma) (wk 2 W) (wk 2 X)
      (wk 2 B) (wk 2 p) (faces open_hom) open_base checked); try assumption.
    - repeat constructor.
    - discriminate. }
  now split.
Qed.
Local Lemma two_slots u v t : sub (at_ [u;v]) (wk 2 t) = t.
Proof. apply (SourceSubstitution.subst_args_cancel_wk [u;v]). Qed.

Local Lemma three_slots e u v t : sub (at_ [e;u;v]) (wk 1 (wk 2 t)) = t.
Proof. rewrite wk_add. apply (SourceSubstitution.subst_args_cancel_wk [e;u;v]). Qed.

Local Lemma open_first_at u v :
  open_type[^ [u;v]] = ty_of (diagonal_compared_seeded_hom W X B p a b h
    (sub (at_ [u;v]) k') (sub (at_ [u;v]) lambda') e0 r0).
Proof.
  unfold open_type,open_hom.
  rewrite <- ty_of_substitution, diagonal_compared_seeded_hom_substitution.
  now rewrite !two_slots.
Qed.

Local Lemma open_second_at e u v :
  let k := sub (at_ [u;v]) k' in
  let lambda := sub (at_ [u;v]) lambda' in
  open_over[^ [e;u;v]] = diagonal_compared_over B p
    (diagonal_compared_seeded_hom W X B p a b h k lambda e0 r0)
    (diagonal_compared_seeded_base W X B p a b h k lambda e0 r0) e.
Proof.
  cbn zeta. unfold open_over.
  rewrite diagonal_compared_over_substitution by discriminate.
  rewrite !three_slots.
  assert (drop_weak : forall t, sub (at_ [e;u;v]) (wk 1 t) = sub (at_ [u;v]) t).
  { intro t. rewrite wk_as_sub. now apply sub_tm_comp. }
  rewrite drop_weak.
  unfold open_hom,open_base.
  rewrite !diagonal_compared_seeded_hom_substitution, diagonal_compared_seeded_base_substitution.
  now rewrite <- !wk_as_sub, !drop_weak, !two_slots.
Qed.
End OpenFields.

Section Square.
Context (orientation : bool) (W X B p a b h k lambda0 lambda e0 r0 : tm).
Local Definition Z := pull X X B p p.
Local Definition d := diagonal X B p.
Local Definition post := DiagonalRetractionPasting.post W X Z a b d.
Local Definition A := eqq W Z (thenm W X Z a d) (thenm W X Z b d) (post h) (post k).
Local Definition E := [eq_point_type orientation 1 A lambda0;A].
Local Definition rho := fun i => var (2+i).
Local Definition H t := diagonal_compared_seeded_hom W X B p a b h k t e0 r0.
Local Definition base t := diagonal_compared_seeded_base W X B p a b h k t e0 r0.
Local Definition over t c := diagonal_compared_over B p (H t) (base t) c.
Local Definition M := diagonal_compared_seeded_hom (wk 2 W) (wk 2 X) (wk 2 B) (wk 2 p)
  (wk 2 a) (wk 2 b) (wk 2 h) (wk 2 k) (var 1) (wk 2 e0) (wk 2 r0).
Local Definition T := ty_of M.
Local Definition P := diagonal_compared_seeded_base (wk 2 W) (wk 2 X) (wk 2 B) (wk 2 p)
  (wk 2 a) (wk 2 b) (wk 2 h) (wk 2 k) (var 1) (wk 2 e0) (wk 2 r0).
Local Definition R := diagonal_compared_over (wk 1 (wk 2 B)) (wk 1 (wk 2 p))
  (sub_hom (fun i => var (1+i)) M) (wk 1 P) (var 0).

Local Lemma first_at u v :
  T[^ [u;v]] = ty_of (H v).
Proof.
  change ((open_type W X B p a b h e0 r0 (wk 2 k) (var 1))[^ [u;v]] = ty_of (H v)).
  rewrite open_first_at, two_slots. reflexivity.
Qed.

Local Lemma over_at e u v :
  R[^ [e;u;v]] = over v e.
Proof.
  change ((open_over W X B p a b h e0 r0 (wk 2 k) (var 1))[^ [e;u;v]] = over v e).
  rewrite open_second_at. cbn zeta. rewrite two_slots. reflexivity.
Qed.

Local Definition center := open_center W X B p a.

Definition relative_one_pair_transport change_lambda e r :=
  equality_point_pair orientation 1 A lambda0 T e R r 1 lambda change_lambda.

Theorem relative_one_pair_transport_typed Sigma Gamma change_lambda e r :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) ->
  derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma B star) ->
  derivable Sigma (j_tm Gamma p (mapT X B)) ->
  derivable Sigma (j_tm Gamma a (mapT W X)) ->
  derivable Sigma (j_tm Gamma b (mapT W X)) ->
  derivable Sigma (j_tm Gamma h (eqm W X a b)) ->
  derivable Sigma (j_tm Gamma k (eqm W X a b)) ->
  derivable Sigma (j_tm Gamma lambda0 A) ->
  derivable Sigma (j_tm Gamma lambda A) ->
  derivable Sigma (j_tm Gamma change_lambda (if orientation then eqT A lambda0 lambda else eqT A lambda lambda0)) ->
  derivable Sigma (j_tm Gamma e0 (relative_zero_field_type W X B p a a center)) ->
  derivable Sigma (j_tm Gamma r0 (relative_zero_over_type W X B p a a center e0)) ->
  derivable Sigma (j_tm Gamma e (ty_of (H lambda0))) ->
  derivable Sigma (j_tm Gamma r (over lambda0 e)) ->
  let (f,s) := relative_one_pair_transport change_lambda e r in
  derivable Sigma (j_tm Gamma f (ty_of (H lambda))) /\
  derivable Sigma (j_tm Gamma s (over lambda f)).
Proof.
  unfold relative_one_pair_transport.
  intros checked W_type X_type B_type p_type a_type b_type h_type k_type lambda0_type lambda_type path_type
    e0_type r0_type e_type r_type.
  assert (A_type : derivable Sigma (j_ty Gamma A))
    by exact (Logic.proj2 (term_presupposition _ _ _ _ checked lambda0_type)).
  assert (gap : derivable Sigma (j_side (s_gap Eq 1 A)))
    by (eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]).
  pose proof (equality_point_argument_action Sigma Gamma orientation 1 A lambda0 lambda change_lambda
    checked A_type lambda0_type gap lambda_type path_type) as action.
  destruct action as [frame _]. fold E in frame.
  pose proof (weaken_typed_term_aligned _ _ E _ _ checked frame k_type) as k'.
  pose proof (variable_derivable Sigma (E ++ Gamma) 1 A frame eq_refl) as lambda'.
  cbn [E length] in k'.
  unfold wk_ty in k', lambda'.
  rewrite !ren_ty_as_sub in k', lambda'.
  rewrite subst_eqm, <- !wk_as_sub in k'.
  assert (lambda_action : sub_ty rho A = open_boundary W X B p a b (wk 2 h) (wk 2 k)).
  { unfold A, post, Z, d, open_boundary, open_end, open_post, open_diagonal_object, open_diagonal,
      DiagonalRetractionPasting.post.
    rewrite subst_eqq, !DiagonalPathSubstitution.post_equation_substitution, !subst_thenm,
      !pull_substitution, !diagonal_substitution.
    unfold rho. now rewrite <- !wk_as_sub. }
  fold rho in lambda'. rewrite lambda_action in lambda'.
  destruct (open_compared_types W X B p a b h e0 r0 (wk 2 k) (var 1)
    Sigma Gamma E checked eq_refl frame W_type X_type B_type p_type a_type b_type h_type e0_type r0_type k' lambda')
    as [T_type R_type].
  change (derivable Sigma (j_ty (E ++ Gamma) T)) in T_type.
  change (derivable Sigma (j_ty (T :: E ++ Gamma) R)) in R_type.
  assert (T_cells : derivable Sigma (j_side (s_cells T)))
    by (eapply derive; [apply r_side|constructor]; discriminate).
  assert (gap0 : derivable Sigma (j_side (s_gap Eq 1 (T[^ eq_point_data 1 A lambda0])))).
  { eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]. }
  assert (shape : forall x y, eqT (T[^ eq_point_data 1 A lambda0]) x y =
    cell Eq 1 (T[^ eq_point_data 1 A lambda0]) x y) by reflexivity.
  assert (e' : derivable Sigma (j_tm Gamma e (T[^ eq_point_data 1 A lambda0]))).
  { unfold eq_point_data. now rewrite first_at. }
  assert (r' : derivable Sigma (j_tm Gamma r (R[^ e :: eq_point_data 1 A lambda0]))).
  { unfold eq_point_data. now rewrite over_at. }
  pose proof (equality_point_pair_typed orientation 1 A lambda0 T e R r Sigma Gamma lambda change_lambda 1
    checked A_type lambda0_type gap lambda_type path_type T_type T_cells R_type
    ltac:(discriminate) e' r' gap0 shape) as result.
  destruct (equality_point_pair orientation 1 A lambda0 T e R r 1 lambda change_lambda) as [f s].
  now rewrite first_at, over_at in result.
Qed.
End Square.

Section PostedReflexivity.
Context (W X B p a b h e0 r0 : tm).
Local Definition Z0 := pull X X B p p.
Local Definition d0 := diagonal X B p.
Local Definition image := DiagonalRetractionPasting.post W X Z0 a b d0 h.
Local Definition A0 := eqm W Z0 (thenm W X Z0 a d0) (thenm W X Z0 b d0).
Local Definition identity := reflT A0 image.
Local Definition posted_identity :=
  term (post_unary_eq_comparison W X Z0 a b h h (reflT (eqm W X a b) h) d0).
Local Definition H0 t := diagonal_compared_seeded_hom W X B p a b h h t e0 r0.
Local Definition base0 t := diagonal_compared_seeded_base W X B p a b h h t e0 r0.
Local Definition center0 := DiagonalRetractionPasting.post W X Z0 a a d0 (reflT (mapT W X) a).

Definition relative_one_posted_reflexivity_fields :=
  relative_one_pair_transport false W X B p a b h h identity posted_identity e0 r0
    (post_square_reflexivity W X Z0 d0 a b h)
    (diagonal_compared_reflexive_witness W X B p a b h e0 r0)
    (diagonal_compared_reflexive_comparison W X B p a b h e0 r0).

Theorem relative_one_posted_reflexivity_fields_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) ->
  derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma B star) ->
  derivable Sigma (j_tm Gamma p (mapT X B)) ->
  derivable Sigma (j_tm Gamma a (mapT W X)) ->
  derivable Sigma (j_tm Gamma b (mapT W X)) ->
  derivable Sigma (j_tm Gamma h (eqm W X a b)) ->
  derivable Sigma (j_tm Gamma e0 (relative_zero_field_type W X B p a a center0)) ->
  derivable Sigma (j_tm Gamma r0 (relative_zero_over_type W X B p a a center0 e0)) ->
  let (e,r) := relative_one_posted_reflexivity_fields in
    derivable Sigma (j_tm Gamma e (ty_of (H0 posted_identity))) /\
    derivable Sigma (j_tm Gamma r (diagonal_compared_over B p (H0 posted_identity) (base0 posted_identity) e)).
Proof.
  intros checked W_type X_type B_type p_type a_type b_type h_type e0_type r0_type.
  assert (Z_type : derivable Sigma (j_tm Gamma Z0 star))
    by exact (pull_typed _ _ _ _ _ _ _ checked X_type X_type B_type p_type p_type).
  assert (d_type : derivable Sigma (j_tm Gamma d0 (mapT X Z0)))
    by exact (diagonal_typed _ _ _ _ _ checked X_type B_type p_type).
  pose proof (sphere_post_equation_typed _ _ _ _ _ _ _ _ _ checked W_type X_type Z_type a_type b_type h_type d_type) as image_type.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked h_type)) as hom_type.
  pose proof (formed_higher_reflexivity_typed _ _ _ _ _ _ _ hom_type h_type) as reflexivity_type.
  pose proof (post_unary_eq_comparison_typed _ _ _ _ _ _ _ _ _ _ _
    checked W_type X_type Z_type d_type a_type b_type h_type h_type reflexivity_type) as posted_type.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked image_type)) as A0_type.
  pose proof (formed_higher_reflexivity_typed _ _ _ _ _ _ _ A0_type image_type) as identity_type.
  pose proof (post_square_reflexivity_typed Sigma Gamma W X Z0 d0 a b h
    W_type X_type Z_type d_type a_type b_type h_type) as actual_path.
  destruct (diagonal_compared_seeded_reflexive_square W X B p a b h e0 r0 Sigma Gamma
    checked W_type X_type B_type p_type a_type b_type h_type e0_type r0_type) as [first second].
  cbn zeta in posted_type.
  rewrite post_unary_eq_comparison_type in posted_type.
  change (derivable Sigma (j_tm Gamma posted_identity (eqT A0 image image))) in posted_type.
  change (derivable Sigma (j_tm Gamma identity (eqT A0 image image))) in identity_type.
  change (derivable Sigma (j_tm Gamma (post_square_reflexivity W X Z0 d0 a b h)
    (eqT (eqT A0 image image) posted_identity identity))) in actual_path.
  pose proof (relative_one_pair_transport_typed false W X B p a b h h identity posted_identity e0 r0 Sigma Gamma
    (post_square_reflexivity W X Z0 d0 a b h)
    (diagonal_compared_reflexive_witness W X B p a b h e0 r0)
    (diagonal_compared_reflexive_comparison W X B p a b h e0 r0)
    checked W_type X_type B_type p_type a_type b_type h_type h_type identity_type posted_type actual_path
    e0_type r0_type first second) as result.
  exact result.
Qed.

Theorem relative_one_posted_reflexivity_inhabited Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) ->
  derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma B star) ->
  derivable Sigma (j_tm Gamma p (mapT X B)) ->
  derivable Sigma (j_tm Gamma a (mapT W X)) ->
  derivable Sigma (j_tm Gamma b (mapT W X)) ->
  derivable Sigma (j_tm Gamma h (eqm W X a b)) ->
  derivable Sigma (j_tm Gamma e0 (relative_zero_field_type W X B p a a center0)) ->
  derivable Sigma (j_tm Gamma r0 (relative_zero_over_type W X B p a a center0 e0)) ->
  exists e r,
    derivable Sigma (j_tm Gamma e (ty_of (H0 posted_identity))) /\
    derivable Sigma (j_tm Gamma r (diagonal_compared_over B p (H0 posted_identity) (base0 posted_identity) e)).
Proof.
  intros checked W_type X_type B_type p_type a_type b_type h_type e0_type r0_type.
  pose proof (relative_one_posted_reflexivity_fields_typed Sigma Gamma
    checked W_type X_type B_type p_type a_type b_type h_type e0_type r0_type) as result.
  cbn zeta in result. destruct relative_one_posted_reflexivity_fields as [e r].
  now exists e, r.
Qed.
End PostedReflexivity.

Section PostedSquare.
Context (W X B p a b h k m e0 r0 : tm).
Local Definition Z1 := pull X X B p p.
Local Definition d1 := diagonal X B p.
Local Definition L := eqm W X a b.
Local Definition G := [eq_point_type true 1 L h;L].
Local Definition posted_square k' m' :=
  term (post_unary_eq_comparison W X Z1 a b h k' m' d1).
Local Definition moving_square :=
  term (post_unary_eq_comparison (wk 2 W) (wk 2 X)
    (pull (wk 2 X) (wk 2 X) (wk 2 B) (wk 2 p) (wk 2 p))
    (wk 2 a) (wk 2 b) (wk 2 h) (var 1) (var 0)
    (diagonal (wk 2 X) (wk 2 B) (wk 2 p))).
Local Definition C := open_type W X B p a b h e0 r0 (var 1) moving_square.
Local Definition Q := open_over W X B p a b h e0 r0 (var 1) moving_square.
Local Definition moved_hom k' m' := diagonal_compared_seeded_hom W X B p a b h k' (posted_square k' m') e0 r0.
Local Definition moved_over k' m' c :=
  diagonal_compared_over B p (moved_hom k' m')
    (diagonal_compared_seeded_base W X B p a b h k' (posted_square k' m') e0 r0) c.

Local Lemma moving_square_at u v :
  sub (at_ [u;v]) moving_square = posted_square v u.
Proof.
  unfold moving_square,posted_square,Z1,d1.
  change (sub (at_ [u;v]) (term (?c))) with (term (sub_cel (at_ [u;v]) c)).
  rewrite post_unary_eq_comparison_substitution, pull_substitution, diagonal_substitution.
  now rewrite !two_slots.
Qed.

Local Lemma moved_at u v : C[^ [u;v]] = ty_of (moved_hom v u).
Proof. unfold C,moved_hom. now rewrite open_first_at, moving_square_at. Qed.
Local Lemma moved_over_at c u v : Q[^ [c;u;v]] = moved_over v u c.
Proof. unfold Q,moved_over,moved_hom. rewrite open_second_at. cbn zeta. now rewrite moving_square_at. Qed.

Definition relative_one_posted_square_fields :=
  let seed := relative_one_posted_reflexivity_fields W X B p a b h e0 r0 in
  equality_point_pair true 1 L h C (fst seed) Q (snd seed) 1 k m.

Theorem relative_one_posted_square_fields_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) ->
  derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma B star) ->
  derivable Sigma (j_tm Gamma p (mapT X B)) ->
  derivable Sigma (j_tm Gamma a (mapT W X)) ->
  derivable Sigma (j_tm Gamma b (mapT W X)) ->
  derivable Sigma (j_tm Gamma h L) ->
  derivable Sigma (j_tm Gamma k L) ->
  derivable Sigma (j_tm Gamma m (eqT L h k)) ->
  derivable Sigma (j_tm Gamma e0 (relative_zero_field_type W X B p a a (open_center W X B p a))) ->
  derivable Sigma (j_tm Gamma r0 (relative_zero_over_type W X B p a a (open_center W X B p a) e0)) ->
  let (e,r) := relative_one_posted_square_fields in
  derivable Sigma (j_tm Gamma e (ty_of (moved_hom k m))) /\
  derivable Sigma (j_tm Gamma r (moved_over k m e)).
Proof.
  intros checked W_type X_type B_type p_type a_type b_type h_type k_type m_type e0_type r0_type.
  assert (L_type : derivable Sigma (j_ty Gamma L))
    by exact (Logic.proj2 (term_presupposition _ _ _ _ checked h_type)).
  assert (gap : derivable Sigma (j_side (s_gap Eq 1 L)))
    by (eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]).
  pose proof (equality_point_argument_action Sigma Gamma true 1 L h k m
    checked L_type h_type gap k_type m_type) as action.
  destruct action as [frame _]. fold G in frame.
  pose proof (weaken_typed_term_aligned _ _ G _ _ checked frame W_type) as W'.
  pose proof (weaken_typed_term_aligned _ _ G _ _ checked frame X_type) as X'.
  pose proof (weaken_typed_term_aligned _ _ G _ _ checked frame B_type) as B'.
  pose proof (weaken_typed_term_aligned _ _ G _ _ checked frame p_type) as p'.
  pose proof (weaken_typed_term_aligned _ _ G _ _ checked frame a_type) as a'.
  pose proof (weaken_typed_term_aligned _ _ G _ _ checked frame b_type) as b'.
  pose proof (weaken_typed_term_aligned _ _ G _ _ checked frame h_type) as h'.
  pose proof (variable_derivable Sigma (G ++ Gamma) 1 L frame eq_refl) as k'.
  pose proof (variable_derivable Sigma (G ++ Gamma) 0 _ frame eq_refl) as m'.
  cbn [G length] in W', X', B', p', a', b', h'.
  change (derivable Sigma (j_tm (G ++ Gamma) (var 0)
    (cell Eq 1 (wk_ty 1 (wk_ty 1 L)) (wk 1 (wk 1 h)) (var 1)))) in m'.
  rewrite wk_ty_plus, wk_add in m'.
  unfold wk_ty in p', a', b', h', k', m'.
  rewrite !ren_ty_as_sub in p', a', b', h', k', m'.
  unfold L in h', k', m'.
  rewrite !subst_eqm, <- !wk_as_sub in h', k', m'.
  assert (map_action : forall s t,
    sub_ty (fun i => var (2+i)) (mapT s t) = mapT (wk 2 s) (wk 2 t)).
  { intros s t. change (mapT (sub (fun i => var (2+i)) s) (sub (fun i => var (2+i)) t) = mapT (wk 2 s) (wk 2 t)).
    now rewrite <- !wk_as_sub. }
  rewrite map_action in p', a', b'.
  pose proof (pull_typed _ _ _ _ _ _ _ checked X' X' B' p' p') as Z_type.
  pose proof (diagonal_typed _ _ _ _ _ checked X' B' p') as d_type.
  pose proof (post_unary_eq_comparison_typed Sigma (G ++ Gamma) (wk 2 W) (wk 2 X) _
    (wk 2 a) (wk 2 b) (wk 2 h) (var 1) (var 0) _
    checked W' X' Z_type d_type a' b' h' k' m') as square_type.
  cbn zeta in square_type.
  rewrite post_unary_eq_comparison_type in square_type.
  destruct (open_compared_types W X B p a b h e0 r0 (var 1) moving_square
    Sigma Gamma G checked eq_refl frame W_type X_type B_type p_type a_type b_type h_type e0_type r0_type
    k' square_type) as [C_type Q_type].
  change (derivable Sigma (j_ty (G ++ Gamma) C)) in C_type.
  change (derivable Sigma (j_ty (C :: G ++ Gamma) Q)) in Q_type.
  assert (C_cells : derivable Sigma (j_side (s_cells C)))
    by (eapply derive; [apply r_side|constructor]; discriminate).
  assert (gap0 : derivable Sigma (j_side (s_gap Eq 1 (C[^ eq_point_data 1 L h]))))
    by (eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]).
  assert (shape : forall x y, eqT (C[^ eq_point_data 1 L h]) x y =
    cell Eq 1 (C[^ eq_point_data 1 L h]) x y) by reflexivity.
  pose proof (relative_one_posted_reflexivity_fields_typed W X B p a b h e0 r0 Sigma Gamma
    checked W_type X_type B_type p_type a_type b_type h_type e0_type r0_type) as seed.
  unfold relative_one_posted_square_fields.
  destruct (relative_one_posted_reflexivity_fields W X B p a b h e0 r0) as [e r].
  destruct seed as [first second].
  cbn [fst snd].
  assert (e' : derivable Sigma (j_tm Gamma e (C[^ eq_point_data 1 L h]))).
  { unfold eq_point_data. rewrite moved_at. exact first. }
  assert (r' : derivable Sigma (j_tm Gamma r (Q[^ e :: eq_point_data 1 L h]))).
  { unfold eq_point_data. rewrite moved_over_at. exact second. }
  pose proof (equality_point_pair_typed true 1 L h C e Q r Sigma Gamma k m 1
    checked L_type h_type gap k_type m_type C_type C_cells Q_type
    ltac:(discriminate) e' r' gap0 shape) as result.
  destruct (equality_point_pair true 1 L h C e Q r 1 k m) as [f s].
  now rewrite moved_at, moved_over_at in result.
Qed.

Theorem relative_one_posted_square_inhabited Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) ->
  derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma B star) ->
  derivable Sigma (j_tm Gamma p (mapT X B)) ->
  derivable Sigma (j_tm Gamma a (mapT W X)) ->
  derivable Sigma (j_tm Gamma b (mapT W X)) ->
  derivable Sigma (j_tm Gamma h L) ->
  derivable Sigma (j_tm Gamma k L) ->
  derivable Sigma (j_tm Gamma m (eqT L h k)) ->
  derivable Sigma (j_tm Gamma e0 (relative_zero_field_type W X B p a a (open_center W X B p a))) ->
  derivable Sigma (j_tm Gamma r0 (relative_zero_over_type W X B p a a (open_center W X B p a) e0)) ->
  exists e r, derivable Sigma (j_tm Gamma e (ty_of (moved_hom k m))) /\
    derivable Sigma (j_tm Gamma r (moved_over k m e)).
Proof.
  intros checked W_type X_type B_type p_type a_type b_type h_type k_type m_type e0_type r0_type.
  pose proof (relative_one_posted_square_fields_typed Sigma Gamma
    checked W_type X_type B_type p_type a_type b_type h_type k_type m_type e0_type r0_type) as result.
  cbn zeta in result. destruct relative_one_posted_square_fields as [e r].
  now exists e, r.
Qed.
End PostedSquare.
